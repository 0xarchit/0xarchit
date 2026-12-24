#!/usr/bin/env python3
"""Generate one adaptive, animated SVG notebook using GitHub API data."""
import argparse
import collections
import concurrent.futures
import html
from html.parser import HTMLParser
import textwrap
import re
import datetime as dt
import json
import math
import os
from pathlib import Path
import sys
import urllib.error
import urllib.parse
import urllib.request
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
PALETTES = {
    'light': dict(bg='#f8f3e8', ink='#282820', muted='#6b6256', rule='#d8cbb7', accent='#985b37', faint='#eee6d7', white='#fffaf0', levels=['#eee6d7','#e4cbb1','#ca9c76','#ad744d','#985b37']),
    'dark': dict(bg='#242421', ink='#f1e8d6', muted='#b6ad9d', rule='#514d45', accent='#d5ab78', faint='#34332e', white='#302e29', levels=['#34332e','#594837','#846246','#b08760','#d5ab78']),
}
API = 'https://api.github.com'
# Match Platane/snk@v3: named user and GitHub's default last-year window.
QUERY = """query($login: String!) {
  user(login: $login) { login contributionsCollection {
    contributionCalendar { totalContributions weeks { contributionDays { date contributionCount contributionLevel weekday } } }
  } }
}"""
LEVELS = {'NONE':0, 'FIRST_QUARTILE':1, 'SECOND_QUARTILE':2, 'THIRD_QUARTILE':3, 'FOURTH_QUARTILE':4}
CALENDAR_DAYS = 365
MAX_SOURCE_DAYS = 373  # A leap-year range including both endpoints, plus up to six leading days.


class CalendarError(ValueError):
    """Calendar failure with a diagnostic safe to print in workflow logs."""


def request(path, token, data=None):
    headers = {'Accept':'application/vnd.github+json','User-Agent':'paper-notebook-stats','X-GitHub-Api-Version':'2022-11-28'}
    if token:
        headers['Authorization'] = 'Bearer ' + token
    if data is not None:
        headers['Content-Type'] = 'application/json'
    req = urllib.request.Request(API+path, headers=headers, data=None if data is None else json.dumps(data).encode())
    with urllib.request.urlopen(req, timeout=35) as res:
        return json.load(res), res.headers


def fetch_repos(login, token):
    login = urllib.parse.quote(login, safe='')
    user, _ = request('/users/'+login, token)
    repos = []
    page = 1
    while True:
        result, headers = request(f'/users/{login}/repos?type=owner&per_page=100&page={page}', token)
        if not isinstance(result, list):
            raise ValueError('Expected a list of public repositories')
        repos.extend(r for r in result if is_public_repo(r) and r['owner']['login'].casefold() == urllib.parse.unquote(login).casefold())
        if 'rel="next"' not in headers.get('Link',''):
            break
        page += 1
    return user, repos


def is_public_repo(repo):
    return repo.get('private') is False and repo.get('visibility', 'public') == 'public'


def active_projects(repos, login):
    if repos is None:
        return None
    return [r for r in repos if not r['fork'] and not r['archived'] and is_public_repo(r) and r['name'].casefold() != login.casefold()]


def checked_count(n):
    if type(n) is not int or n < 0:
        raise CalendarError('Invalid contribution count')
    return n


def normalize_calendar(days, total=None):
    """Only allow dates, numeric counts and levels through to the renderer."""
    by_date = {}
    for d in days:
        date = dt.date.fromisoformat(d['date'])
        n = checked_count(d['contributionCount'])
        level = d.get('level')
        if level is not None and (type(level) is not int or not 0 <= level <= 4):
            raise CalendarError('Invalid contribution level')
        if date in by_date:
            raise CalendarError('Duplicate calendar date')
        by_date[date] = dict(date=date.isoformat(), contributionCount=n,
                            weekday=(date.weekday()+1)%7, level=level)
    dates = sorted(by_date)
    today = dt.datetime.now(dt.timezone.utc).date()
    if not CALENDAR_DAYS <= len(dates) <= MAX_SOURCE_DAYS:
        raise CalendarError(f'Unexpected calendar length: {len(dates)} days')
    if abs((dates[-1]-today).days) > 1:
        raise CalendarError(f'Calendar ends on {dates[-1]}, outside the freshness window for {today} UTC')
    if (dates[-1]-dates[0]).days+1 != len(dates):
        raise CalendarError('Calendar contains missing days')
    summed = sum(d['contributionCount'] for d in by_date.values())
    if total is not None and checked_count(total) != summed:
        raise CalendarError('Calendar total does not match its daily counts')

    # The public grid can start on a Sunday before the rolling window.
    # Compare and render the same 365-day window across sources.
    dates = dates[-CALENDAR_DAYS:]
    weeks = []
    for date in dates:
        day = by_date[date]
        if not weeks or day['weekday'] == 0:
            weeks.append(dict(contributionDays=[]))
        weeks[-1]['contributionDays'].append(day)
    return dict(totalContributions=sum(by_date[date]['contributionCount'] for date in dates), weeks=weeks)


def fetch_graphql_calendar(login, token, require_owner=False):
    if not token:
        raise CalendarError('Missing calendar token')
    query = QUERY
    if require_owner:
        query = query.replace('user(login: $login)', 'viewer { login } user(login: $login)', 1)
    data, _ = request('/graphql', token, {'query':query, 'variables':{'login':login}})
    if data.get('errors'):
        raise CalendarError('GraphQL returned errors for the calendar query')
    payload = data['data']
    if require_owner and payload['viewer']['login'].casefold() != login.casefold():
        raise CalendarError('Calendar PAT does not belong to the profile owner')
    user = payload['user']
    if user['login'].casefold() != login.casefold():
        raise CalendarError('Unexpected calendar user')
    raw = user['contributionsCollection']['contributionCalendar']
    days = [dict(date=d['date'], contributionCount=d['contributionCount'],
                 level=LEVELS[d['contributionLevel']])
            for w in raw['weeks'] for d in w['contributionDays']]
    return normalize_calendar(days, raw['totalContributions'])


class ContributionHTML(HTMLParser):
    """Read public contribution cells and tooltips only; never parse repository details."""
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.cells = []
        self.tips = {}
        self.tip_id = None
        self.tip_text = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ('td','rect') and a.get('data-date') and a.get('data-level') is not None:
            self.cells.append({k:a.get(k) for k in ('data-date','data-level','data-count','id','aria-label','title')})
        if tag == 'tool-tip' and a.get('for'):
            self.tip_id = a['for']; self.tip_text = []

    def handle_data(self, data):
        if self.tip_id is not None:
            self.tip_text.append(data)

    def handle_endtag(self, tag):
        if tag == 'tool-tip' and self.tip_id is not None:
            self.tips[self.tip_id] = ' '.join(self.tip_text)
            self.tip_id = None; self.tip_text = []


def parse_public_calendar(document):
    parser = ContributionHTML(); parser.feed(document); parser.close()
    days = []
    for a in parser.cells:
        n = a['data-count']
        if n is not None and re.fullmatch(r'\d+', n):
            count = int(n)
        else:
            label = ' '.join(filter(None, (a['aria-label'], a['title'], parser.tips.get(a['id']))))
            m = re.search(r'(?<![\w,])([0-9][0-9,]*|No)\s+contributions?\b', label, re.I)
            if not m:
                raise CalendarError('Public calendar missing exact daily count')
            count = 0 if m[1].lower() == 'no' else int(m[1].replace(',',''))
        days.append(dict(date=a['data-date'], contributionCount=count, level=int(a['data-level'])))
    return normalize_calendar(days)


def fetch_public_calendar(login):
    # No Authorization or cookies: only the same anonymized data a visitor sees.
    url = 'https://github.com/users/'+urllib.parse.quote(login,safe='')+'/contributions'
    req = urllib.request.Request(url, headers={'User-Agent':'paper-notebook-stats','Accept':'text/html','Accept-Language':'en-US,en;q=0.9'})
    with urllib.request.urlopen(req, timeout=35) as response:
        document = response.read(4_000_001)
    if len(document)>4_000_000:
        raise CalendarError('Unexpected calendar response size')
    return parse_public_calendar(document.decode('utf-8'))


def calendar_dates(cal):
    return tuple(d['date'] for w in cal['weeks'] for d in w['contributionDays'])


def fetch_calendar(login, token, action_token=None):
    """Compare complete snapshots. Never add private totals or merge daily maxima."""
    sources = [('public profile', lambda: fetch_public_calendar(login))]
    if action_token:
        sources.append(('GH_TOKEN GraphQL (snake query)', lambda: fetch_graphql_calendar(login, action_token)))
    if token and token != action_token:
        sources.append(('personal GraphQL (snake query)', lambda: fetch_graphql_calendar(login, token, require_owner=True)))
    valid = []
    for name, fetch in sources:
        try:
            cal = fetch()
            valid.append((name, cal))
            print(f'Calendar [{name}]: {cal["totalContributions"]:,} contributions', file=sys.stderr)
        except (urllib.error.URLError, ValueError, KeyError, TypeError, AttributeError, OSError) as exc:
            reason = str(exc) if isinstance(exc, CalendarError) else error_label(exc)
            print(f'Calendar [{name}] unavailable ({reason})', file=sys.stderr)
    if not valid:
        raise ValueError('No complete contribution calendar available')
    # Anchor to the public calendar when available; otherwise use the newest complete window.
    baseline = next((item for item in valid if item[0]=='public profile'), None)
    if baseline is None:
        baseline = max(valid, key=lambda item: calendar_dates(item[1])[-1])
    comparable = [item for item in valid if calendar_dates(item[1]) == calendar_dates(baseline[1])]
    if len(comparable) != len(valid):
        print('Calendar windows differ; comparing identical dates only.', file=sys.stderr)
    name, selected = max(comparable, key=lambda item: item[1]['totalContributions'])
    print(f'Calendar selected: {name} ({selected["totalContributions"]:,})', file=sys.stderr)
    return selected


def fmt(n):
    return f'{n:,}' if n < 100000 else f'{n/1000:.1f}k'


def short(s,n=22):
    s = ' '.join(str(s or '').split())
    return s if len(s)<=n else s[:n-1]+'…'


def text(x,y,s,cls='mono muted',size=12,anchor='start',extra=''):
    s = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ud800-\udfff\ufffe\uffff]", "", str(s))
    return f'<text x="{x}" y="{y}" class="{cls}" font-size="{size}" text-anchor="{anchor}" {extra}>{escape(str(s))}</text>'


def shell(c, height, number, title, subtitle, content, desc):
    """Return an unframed figure for the single continuous notebook."""
    return dict(height=height, number=number, title=title, subtitle=subtitle, body=content, desc=desc)


def wire(d):
    return f'<path class="wire" d="{d}"/><path class="flow" d="{d}"/>'


def dot(c,x,y,delay=0):
    return f'<circle cx="{x}" cy="{y}" r="4" class="pulse" style="animation-delay:{delay}s" fill="{c["accent"]}"/>'


def node(c,x,y,label,value,w=204,h=66):
    return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="4" fill="{c["white"]}" stroke="{c["rule"]}"/>'+text(x+13,y+20,label,'mono muted',10)+text(x+13,y+52,value,'serif ink',28)+dot(c,x+w-15,y+15,-(x+y)%4)


def overview(c,user,repos,login="0xarchit"):
    known=user is not None
    vals=[len(repos),sum(r['stargazers_count'] for r in repos),sum(r['forks_count'] for r in repos),user['followers']] if known else ['—']*4
    vals=[fmt(v) if isinstance(v,int) else v for v in vals]
    b=f'<rect x="33" y="124" width="814" height="200" rx="4" fill="url(#grid)" stroke="{c["rule"]}"/>'
    for d in ['M238 175H300V224H341','M238 275H300V224','M539 224H580V175H642','M580 224V275H642']:
        b+=wire(d)
    b+=f'<rect x="341" y="185" width="198" height="78" rx="5" fill="{c["bg"]}" stroke="{c["accent"]}"/>'+text(440,210,'PUBLIC PROFILE','mono muted',11,'middle')+text(440,240,login,'serif ink',27,'middle')+dot(c,341,224)+dot(c,539,224,-1)
    for x,y,label,v in [(46,142,'PUBLIC REPOS',vals[0]),(46,242,'STARS RECEIVED',vals[1]),(642,142,'FORKS RECEIVED',vals[2]),(642,242,'FOLLOWERS',vals[3])]:
        b+=node(c,x,y,label,v,w=192)
    b+=text(34,346,'All owned public repositories, including forks, archives and the profile repository.' if known else 'Awaiting the first successful workflow run; no sample values shown.','mono muted',10)
    return shell(c,394,'02','The workbench','A live inventory of open-source work.',b,'All owned public repositories, stars, forks and profile followers: '+', '.join(map(str,vals)))


def activity(c,cal):
    b=f'<rect x="33" y="126" width="814" height="170" rx="4" fill="{c["white"]}" stroke="{c["rule"]}"/>'
    if not cal:
        b+=text(440,192,'Awaiting contribution data','serif ink',25,'middle')+text(440,219,'The workflow will populate this calendar.','mono muted',11,'middle')
        return shell(c,365,'07','Activity ledger','Rolling 365 days / public + accessible private contributions.',b,'Contribution calendar pending its first successful API refresh.')
    weeks=cal['weeks']; days=[d for w in weeks for d in w['contributionDays']]
    maxcount=max((d['contributionCount'] for d in days),default=0)
    x0=76; y0=166; step=14; lastmonth=None; lastlabel=-10
    for i,week in enumerate(weeks):
        for d in week['contributionDays']:
            date=dt.date.fromisoformat(d['date']); n=d['contributionCount']; level=d.get('level')
            if level is None: level=0 if n==0 else min(4,1+int(3*math.sqrt(n/max(1,maxcount))))
            x=x0+i*step;y=y0+d['weekday']*step
            b+=f'<rect x="{x}" y="{y}" width="11" height="11" rx="2" fill="{c["levels"][level]}"><title>{date.isoformat()}: {n} contributions</title></rect>'
            month=(date.year,date.month)
            if month!=lastmonth:
                if i-lastlabel>=3:
                    b+=text(x,155,date.strftime('%b'),'mono muted',9);lastlabel=i
                lastmonth=month
    for day,label in [(1,'M'),(3,'W'),(5,'F')]: b+=text(60,y0+day*step+9,label,'mono muted',9,'end')
    b+=f'<path d="M76 272H819" stroke="{c["rule"]}"/><path class="sweep" d="M76 272h78" stroke="{c["accent"]}" stroke-width="2" stroke-linecap="round"/>'
    b+=text(34,318,f'{fmt(cal["totalContributions"])} contributions','serif ink',20)+text(588,316,'LESS','mono muted',9)
    for i,color in enumerate(c['levels']): b+=f'<rect x="{626+i*18}" y="305" width="13" height="13" rx="2" fill="{color}"/>'
    b+=text(722,316,'MORE','mono muted',9)
    return shell(c,365,'07','Activity ledger','Rolling 365 days / public + accessible private contributions.',b,f'{cal["totalContributions"]} contributions in the rolling 365-day calendar, including accessible private activity; squares show daily counts only.')


def repo_map(c,repos,login="0xarchit"):
    ranked=starred(repos or [])
    langs=collections.Counter(r['language'] for r in (repos or []) if r.get('language'))
    top=sorted(langs.items(),key=lambda p:(-p[1],p[0]))[:5]; total=sum(langs.values())
    b=f'<rect x="33" y="126" width="814" height="253" rx="4" fill="url(#grid)" stroke="{c["rule"]}"/><path d="M470 140V365" stroke="{c["rule"]}"/>'
    b+=text(50,151,'REPOSITORIES / BY STARS','mono muted',10)+text(490,151,'PRIMARY LANGUAGES / BY REPO COUNT','mono muted',10)
    b+=f'<rect x="50" y="224" width="80" height="44" rx="3" fill="{c["bg"]}" stroke="{c["accent"]}"/>'+text(90,250,short(login,13),'mono ink',10,'middle')
    if not ranked: b+=text(270,249,'No repository data yet' if repos is None else 'No starred repositories','mono muted',11,'middle')
    for i,r in enumerate(ranked):
        y=166+i*39; b+=wire(f'M130 246H157V{y+14}H178'); b+=f'<rect x="178" y="{y}" width="272" height="28" rx="3" fill="{c["white"]}" stroke="{c["rule"]}"/>'+text(190,y+18,short(r['name'],25),'mono ink',11)+text(437,y+18,fmt(r['stargazers_count'])+' ★','mono accent',11,'end')+dot(c,165,y+14,-i*.6)
    if not top: b+=text(660,249,'No language data yet' if repos is None else 'No primary languages','mono muted',11,'middle')
    for i,(lang,count) in enumerate(top):
        y=178+i*38; width=round(235*count/max(1,total),1)
        b+=text(490,y,short(lang,27),'mono ink',11)+text(826,y,f'{100*count/total:.1f}%','mono muted',11,'end')
        b+=f'<rect x="490" y="{y+8}" width="235" height="7" rx="3" fill="{c["faint"]}"/><rect x="490" y="{y+8}" width="{max(1,width)}" height="7" rx="3" fill="{c["accent"]}"/><path class="barflow" d="M490 {y+11.5}h{max(1,width)}"/>'
    b+=text(34,401,'Language share is repository count, not lines of code. Top five shown.','mono muted',10)
    return shell(c,448,'03','Repository atlas','Connections, community interest and languages.',b,'Top active public repositories by stars and primary language distribution by repository count.')


def write(out,name,svg):
    path=out/name; path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists() or path.read_text()!=svg:
        temp=path.with_suffix('.tmp'); temp.write_text(svg,encoding='utf-8'); temp.replace(path)



def starred(repos):
    return sorted((r for r in repos if r['stargazers_count'] > 0), key=lambda r: (-r['stargazers_count'], -r['forks_count'], r['name'].casefold()))[:5]


def timestamp(s):
    return dt.datetime.fromisoformat(s.replace('Z', '+00:00'))


def commit_history(login, repos, token, now=None):
    """Search indexed public default-branch commits across all owners.

    Only the linked author is accepted; never render private repository data.
    The repository argument is retained for compatibility with earlier callers.
    """
    now = now or dt.datetime.now(dt.timezone.utc)
    since = now - dt.timedelta(days=90)
    qualifier = f'author:{login} is:public author-date:>={since.date().isoformat()}'
    found = []
    seen = set()
    for page in range(1, 11):
        query = urllib.parse.urlencode(dict(q=qualifier, sort='author-date', order='desc', per_page=100, page=page))
        raw, headers = request('/search/commits?'+query, token)
        if not isinstance(raw, dict) or not isinstance(raw.get('items'), list):
            raise ValueError('Expected GitHub commit search results')
        if raw.get('incomplete_results'):
            raise ValueError('GitHub commit search returned incomplete results')
        for item in raw['items']:
            if (item.get('author') or {}).get('login', '').casefold() != login.casefold():
                continue
            repo = item.get('repository') or {}
            full = repo.get('full_name', '')
            if not is_public_repo(repo) or not full or '/' not in full:
                continue
            if full.casefold() == f'{login}/{login}'.casefold():
                continue
            date = item['commit']['author']['date']
            if not since <= timestamp(date) <= now:
                continue
            key = (full.casefold(), item['sha'])
            if key in seen:
                continue
            seen.add(key)
            found.append(dict(repo=full, sha=item['sha'], date=date, message=item['commit']['message'], language=repo.get('language')))
        # Results are ordered by author date; only the newest 5 distinct projects
        # and 7 unique commits are needed for the notebook.
        if len({c['repo'].casefold() for c in found}) >= 5 and len({c['sha'] for c in found}) >= 7:
            break
        if 'rel="next"' not in headers.get('Link', ''):
            break
        if page == 10:
            print('::warning::Commit search reached GitHub’s 1,000-result cap.', file=sys.stderr)
    return sorted(found, key=lambda c:(timestamp(c['date']),c['repo'],c['sha']), reverse=True)


def recent_projects(commits):
    seen=set(); rows=[]
    for c in sorted(commits, key=lambda c:(timestamp(c['date']),c['repo'],c['sha']), reverse=True):
        if c['repo'].casefold() not in seen:
            seen.add(c['repo'].casefold()); rows.append(c)
    return rows[:5]


def recent_commits(commits):
    seen=set(); rows=[]
    for c in sorted(commits, key=lambda c:(timestamp(c['date']),c['repo'],c['sha']), reverse=True):
        if c['sha'] not in seen:
            seen.add(c['sha']); rows.append(c)
    return rows[:7]


def fresh_projects(repos):
    return sorted((r for r in repos if r.get('created_at')),key=lambda r:(timestamp(r['created_at']),r['name']),reverse=True)[:3]


def summary(message, limit=65):
    return short(' '.join((message or '').splitlines()[0].split()) if message and message.splitlines() else 'Untitled commit', limit)


def stamp(date):
    return timestamp(date).astimezone(dt.timezone.utc).strftime('%d %b %H:%M UTC')

def day(date):
    return timestamp(date).astimezone(dt.timezone.utc).strftime('%d %b %Y')


def work_radar(c, commits,login="0xarchit"):
    rows=recent_projects(commits or [])
    b=f'<rect x="33" y="126" width="814" height="300" rx="4" fill="url(#grid)" stroke="{c["rule"]}"/>'
    if not rows:
        b+=text(440,262,'Awaiting commit data' if commits is None else 'No matching commits in the last 90 days','serif ink',23,'middle')
    else:
        b+=f'<rect x="52" y="238" width="133" height="66" rx="4" fill="{c["bg"]}" stroke="{c["accent"]}"/>'+text(118,262,'WORK IN MOTION','mono muted',9,'middle')+text(118,285,short(login,13),'serif ink',21,'middle')
        for i,r in enumerate(rows):
            y=142+i*54
            b+=wire(f'M185 271H219V{y+22}H264')+dot(c,240,y+22,-i*.7)
            b+=f'<rect x="264" y="{y}" width="565" height="44" rx="3" fill="{c["white"]}" stroke="{c["rule"]}"/>'
            b+=text(277,y+16,short(r['repo'],48),'mono ink',12)+text(815,y+16,stamp(r['date']),'mono accent',11,'end')
            b+=text(277,y+34,summary(r['message'],63),'mono muted',10)
    b+=text(34,449,'Public repos across owners / indexed default-branch commits / 90 days / UTC.','mono muted',10)
    return shell(c,497,'04','Work in motion','Projects ranked by latest authored commit.',b,'Five projects ranked by the latest commit authored by the profile owner.')


def commit_journal(c, commits):
    rows=recent_commits(commits or [])
    b=f'<rect x="33" y="126" width="814" height="330" rx="4" fill="{c["white"]}" stroke="{c["rule"]}"/>'
    if not rows:
        b+=text(440,282,'Awaiting commit data' if commits is None else 'No matching commits in the last 90 days','serif ink',23,'middle')
    else:
        b+=wire(f'M64 153V{153+(len(rows)-1)*43}')
        for i,r in enumerate(rows):
            y=153+i*43
            b+=dot(c,64,y,-i*.45)+text(85,y-1,short(r['repo'],58),'mono accent',11)+text(831,y-1,stamp(r['date'])+' / '+r['sha'][:7],'mono muted',10,'end')
            b+=text(85,y+15,summary(r['message'],90),'mono ink',12)
            if i<len(rows)-1: b+=f'<path d="M85 {y+23}H831" stroke="{c["rule"]}" stroke-dasharray="2 5"/>'
    b+=text(34,479,'Public projects across owners / author timestamps / unique SHAs / UTC.','mono muted',10)
    return shell(c,527,'05','Commit journal','The latest entries from the engineering workbench.',b,'Up to seven recent public commits authored by the profile owner.')


def fresh_radar(c,repos):
    rows=fresh_projects(repos or [])
    b=f'<rect x="33" y="126" width="814" height="142" rx="4" fill="url(#grid)" stroke="{c["rule"]}"/>'
    if not rows:
        b+=text(440,200,'Awaiting repository data' if repos is None else 'No matching repositories','serif ink',23,'middle')
    else:
        b+=wire('M54 239H824')
        for i,r in enumerate(rows):
            x=48+i*265
            b+=wire(f'M{x+123} 218V239')+dot(c,x+123,239,-i*.6)
            b+=f'<rect x="{x}" y="145" width="250" height="73" rx="3" fill="{c["white"]}" stroke="{c["rule"]}"/>'
            b+=text(x+12,166,short(r['name'],26),'mono ink',12)+text(x+12,186,day(r['created_at']),'mono muted',11)+text(x+12,204,short(r.get('language') or 'Language not set',27),'mono accent',10)
    b+=text(34,291,'Ranked by repository creation date, not last update.','mono muted',10)
    return shell(c,339,'06','Fresh pages','Most recently created public projects.',b,'Three newest public owned active repositories by creation date.')


def profile_cover(c, user, login):
    user = user or {}
    name = short(user.get('name') or login, 30)
    bio = ' '.join((user.get('bio') or '').split())
    lines = textwrap.wrap(bio, width=53, max_lines=3, placeholder='…') if bio else ['Profile bio not set.' if user else 'Profile data pending first refresh.']
    location = short(user.get('location') or 'GitHub / open source', 45)
    body = f'<rect x="33" y="126" width="814" height="230" rx="4" fill="url(#grid)" stroke="{c["rule"]}"/>'
    body += text(51,153,'@'+login,'mono accent',13)
    size=min(68, int(440/max(1,len(name)) * 1.55))
    body += text(48,220,name,'serif ink',size)
    body += f'<path d="M51 234Q210 228 445 234" stroke="{c["accent"]}" stroke-width="2" fill="none"/><path class="flow" d="M51 234Q210 228 445 234"/>'
    for i,line in enumerate(lines): body+=text(51,257+i*21,line,'mono ink',12)
    body+=text(51,340,location,'mono muted',11)
    for x,y,label,w in [(552,151,'IDEA',90),(703,151,'BUILD',111),(625,270,'REFINE',113)]:
        body+=f'<rect x="{x}" y="{y}" width="{w}" height="44" rx="4" fill="{c["white"]}" stroke="{c["rule"]}"/>'+text(x+w/2,y+27,label,'mono ink',12,'middle')
    body+=wire('M642 173H703')+wire('M758 195V246H682V270')+wire('M625 292H597V195')+dot(c,671,173)+dot(c,758,230,-1)+dot(c,597,250,-2)
    return shell(c,404,'01','Field notes','A developer’s notebook / public GitHub profile.',body,'Public GitHub profile for '+login)


def adaptive_colors(body):
    # Convert SVG presentation attributes into CSS declarations for browser theme selection.
    # One copy of the geometry, one SVG file, no separate theme-specific images.
    p=PALETTES['light']
    mapping={p[k]:k for k in ('bg','ink','muted','rule','accent','faint','white')}
    for i,color in enumerate(p['levels']): mapping[color]=f'level{i}'
    # Only replace literal presentation attributes, never user-supplied text.
    return re.sub(r"<[^>]+>", lambda tag: re.sub(r'\b(fill|stroke)="(#[0-9a-fA-F]{6})"',lambda m: f'{m[1]}="var(--{mapping[m[2]]})"' if m[2] in mapping else m[0],tag[0]),body)


def theme_vars(theme):
    p=PALETTES[theme]
    pairs={k:v for k,v in p.items() if k!='levels'}
    pairs.update({f'level{i}':v for i,v in enumerate(p['levels'])})
    return ';'.join(f'--{k}:{v}' for k,v in pairs.items())


def old_body(previous, number):
    pattern=rf'<!-- FIG:{number}:BODY -->\n(.*?)\n<!-- FIG:{number}:END -->'
    match=re.search(pattern,previous,re.S)
    return match.group(1) if match else None


def notebook(figures,login):
    pos=58; groups=[]
    for f in figures:
        number=f['number']; y=pos-50
        body=adaptive_colors(f['body'])
        groups.append(f'''<g id="figure-{number}" transform="translate(0 {y})" role="group" aria-label="{html.escape(f['title'],quote=True)}">
<desc>{escape(f['desc'])}</desc>
<circle cx="18" cy="77" r="3" fill="var(--accent)"/>
{text(34,60,'FIG. '+number,'mono accent',10)}
{text(34,87,f['title'],'serif ink',32)}{text(34,108,f['subtitle'],'mono muted',11)}
<!-- FIG:{number}:BODY -->
{body}
<!-- FIG:{number}:END -->
</g>''')
        pos+=f['height']-54
        groups.append(f'<path d="M34 {pos-12}H846" stroke="var(--rule)" stroke-dasharray="2 5"/>')
    height=pos+112
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{height}" viewBox="0 0 880 {height}" role="img" aria-labelledby="notebook-title notebook-desc">
<title id="notebook-title">{escape(login)} / Developer notebook</title>
<desc id="notebook-desc">A continuous animated notebook with public profile identity, repository metrics, top starred projects, primary languages, recent authored commits, newest repositories and contribution history.</desc>
<style>
:root{{{theme_vars('light')};color-scheme:light dark}}
@media(prefers-color-scheme:dark){{:root{{{theme_vars('dark')}}}}}
.ink{{fill:var(--ink)}}.muted{{fill:var(--muted)}}.accent{{fill:var(--accent)}}
.mono{{font-family:ui-monospace,SFMono-Regular,Consolas,monospace;letter-spacing:.65px}}.serif{{font-family:Georgia,'Times New Roman',serif}}
.wire{{fill:none;stroke:var(--rule);stroke-width:1.4}}.flow{{fill:none;stroke:var(--accent);stroke-width:1.5;stroke-dasharray:5 8;animation:flow 4s linear infinite;opacity:.85}}
.pulse{{transform-box:fill-box;transform-origin:center;animation:pulse 3.8s ease-in-out infinite}}.sweep{{animation:sweep 9s ease-in-out infinite}}.barflow{{fill:none;stroke:var(--white);stroke-width:1;stroke-dasharray:3 12;animation:flow 5s linear infinite;opacity:.8}}
@keyframes flow{{to{{stroke-dashoffset:-52}}}}@keyframes pulse{{0%,100%{{opacity:.5;transform:scale(.8)}}50%{{opacity:1;transform:scale(1.25)}}}}@keyframes sweep{{0%,100%{{transform:translateX(0);opacity:.4}}50%{{transform:translateX(650px);opacity:.9}}}}
.footer-signal{{animation:travel 6s ease-in-out infinite}}@keyframes travel{{0%,100%{{transform:translateX(0)}}50%{{transform:translateX(270px)}}}}
@media(prefers-reduced-motion:reduce){{.flow,.pulse,.sweep,.barflow,.footer-signal{{animation:none}}}}
</style>
<defs><pattern id="paper" width="13" height="13" patternUnits="userSpaceOnUse"><circle cx="2" cy="3" r=".55" fill="var(--rule)" opacity=".43"/><circle cx="9" cy="10" r=".42" fill="var(--rule)" opacity=".27"/></pattern><pattern id="grid" width="18" height="18" patternUnits="userSpaceOnUse"><path d="M18 0H0V18" fill="none" stroke="var(--rule)" stroke-width=".6" opacity=".6"/></pattern></defs>
<rect x="1" y="1" width="878" height="{height-2}" rx="9" fill="var(--bg)" stroke="var(--rule)"/>
<rect x="2" y="2" width="876" height="{height-4}" rx="8" fill="url(#paper)"/>
<path d="M18 44V{pos-13}" stroke="var(--rule)" stroke-dasharray="2 6"/>
<path d="M32 43H848" stroke="var(--rule)"/>
{text(34,28,'FIELD NOTES / '+login.upper(),'mono muted',12)}{text(846,28,'OPEN SOURCE / LIVE NOTEBOOK','mono muted',12,'end')}
{''.join(groups)}
<g transform="translate(0 {pos})">
{text(34,18,'END OF PAGE / NOT END OF WORK','mono muted',10)}
{text(34,49,'Always a work in progress.','serif ink',26,extra='font-style="italic"')}
<path d="M552 41H822" stroke="var(--rule)"/><path class="flow" d="M552 41H822"/>
<g fill="var(--bg)" stroke="var(--muted)"><circle cx="552" cy="41" r="5"/><circle cx="687" cy="41" r="5"/><circle cx="822" cy="41" r="5"/></g><circle class="footer-signal" cx="552" cy="41" r="5" fill="var(--accent)"/>
{text(552,62,'learn','mono muted',10,'middle')}{text(687,62,'build','mono muted',10,'middle')}{text(822,62,'refine','mono muted',10,'middle')}
<path d="M32 75H848" stroke="var(--rule)"/>
{text(34,94,'DATA REFRESH / EVERY 6 HOURS','mono muted',10)}{text(846,94,'PUBLIC DATA + AGGREGATE ACTIVITY / UTC','mono muted',10,'end')}
</g></svg>'''


def error_label(exc):
    # Log status only, never a token, response body or sensitive commit message.
    return f'HTTP {exc.code}' if isinstance(exc, urllib.error.HTTPError) else type(exc).__name__


def main():
    p=argparse.ArgumentParser();p.add_argument('--login',default=os.getenv('PROFILE_LOGIN','0xarchit'));p.add_argument('--output',type=Path,default=ROOT/'assets/notebook');p.add_argument('--readme',type=Path);p.add_argument('--initial',action='store_true');p.add_argument('--fixture',type=Path);a=p.parse_args()
    readme=a.readme or (ROOT/'README.md' if a.output.resolve()==(ROOT/'assets/notebook').resolve() else None)
    path=a.output/'profile.svg';previous=path.read_text(encoding='utf-8') if path.exists() else ''
    cal=None;commits=None;calendar_ok=True;commits_ok=True
    if a.initial: user=repos=None
    elif a.fixture:
        data=json.loads(a.fixture.read_text());user,repos,cal=data['user'],data['repos'],data['calendar'];commits=data.get('commits',[])
    else:
        # Private-access PAT is used exclusively for aggregate calendar reads.
        public_token=os.getenv('PROFILE_PUBLIC_TOKEN') or os.getenv('GH_TOKEN')
        calendar_token=os.getenv('PROFILE_STATS_TOKEN')
        user,repos=fetch_repos(a.login,public_token)
        try: cal=fetch_calendar(a.login,calendar_token,os.getenv('GH_TOKEN'))
        except (urllib.error.URLError,ValueError,KeyError,TypeError) as exc:
            print(f'::warning::Contribution calendar refresh failed ({error_label(exc)}); retaining previous section.',file=sys.stderr);calendar_ok=False
        try: commits=commit_history(a.login,repos,public_token)
        except (urllib.error.URLError,ValueError,KeyError,TypeError) as exc:
            print(f'::warning::Commit refresh failed ({error_label(exc)}); hiding commit sections until the next successful refresh.',file=sys.stderr);commits_ok=False
    c=PALETTES['light']
    if repos is not None:
        repos=[r for r in repos if is_public_repo(r)]
    projects=active_projects(repos,a.login)
    figures=[profile_cover(c,user,a.login),overview(c,user,repos,a.login),repo_map(c,projects,a.login),work_radar(c,commits,a.login),commit_journal(c,commits),fresh_radar(c,projects),activity(c,cal)]
    for f in figures:
        if f['number']=='07' and not calendar_ok:
            prior=old_body(previous,f['number'])
            if prior:
                f['body']=prior
                f['subtitle']='Last successful snapshot / current API refresh unavailable.'
                f['desc']='Last successful snapshot retained after an API failure.'
    if not commits_ok:
        for f in figures:
            if f['number'] in ('04','05'):
                f['subtitle']='Public commit refresh unavailable / details hidden.'
    write(a.output,'profile.svg',notebook(figures,a.login))
    if readme:
        readme.parent.mkdir(parents=True,exist_ok=True)
        base='https://github.com/'+urllib.parse.quote(a.login,safe='')
        result=f'<!-- Generated by scripts/render_stats.py -->\n<a href="{base}?tab=repositories"><img src="https://raw.githubusercontent.com/{urllib.parse.quote(a.login,safe="")}/{urllib.parse.quote(a.login,safe="")}/notebook-output/assets/notebook/profile.svg" width="100%" alt="{html.escape(a.login,quote=True)} — animated developer notebook with GitHub project and activity statistics"></a>\n'
        if not readme.exists() or readme.read_text(encoding='utf-8')!=result:
            tmp=readme.with_suffix('.tmp');tmp.write_text(result,encoding='utf-8');tmp.replace(readme)
    # Remove only the known generated v1-v3 files; never unrelated assets.
    for old in a.output.glob('*.svg'):
        if re.fullmatch(r'(?:cover|metrics|atlas|work|journal|fresh|activity|footer|link-(?:stars|work|journal|fresh)-\d{2})-(?:light|dark)\.svg',old.name): old.unlink()

if __name__=='__main__': main()
