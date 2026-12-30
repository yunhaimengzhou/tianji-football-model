#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
竞彩足球推荐面板（独立部署版）
零依赖：仅用 Python 3 标准库（Ubuntu 22.04 自带 python3 即可运行）。

数据源：
  1. 500彩票网竞彩页（体彩盘口镜像）：胜平负/让球/比分/总进球 SP、编号、停售、单关标识
  2. ESPN 足球接口（DraftKings 参考盘）：第二源交叉验证、近况、战绩、实时比分

刷新策略：每 10 分钟自动刷新并采集 SP 快照；打开页面时数据超过 10 分钟自动触发更新；
抓取失败保留上一份缓存并显示更新时间，不白屏。

环境变量：
  PORT                  监听端口（默认 8080）
  HOST                  监听地址（默认 127.0.0.1）
  DATA_DIR              缓存目录（默认脚本同目录下 data/）
  ADMIN_TOKEN           可选；设置后 POST /api/refresh 需携带 X-Admin-Token 请求头
  REFRESH_COOLDOWN_SEC  手动刷新最小冷却秒数（默认 60）
"""
import json
import math
import os
import re
import threading
import time
import urllib.request
import urllib.error
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BJ = timezone(timedelta(hours=8))          # 北京时间
PORT = int(os.environ.get("PORT", "8080"))
HOST = os.environ.get("HOST", "127.0.0.1")
ADMIN_TOKEN = os.environ.get("ADMIN_TOKEN", "")
REFRESH_COOLDOWN_SEC = max(10, int(os.environ.get("REFRESH_COOLDOWN_SEC", "60")))
FEEDBACK_MAX_BYTES = 10 * 1024 * 1024      # feedback.jsonl 上限 10MB
_FB_LOCK = threading.Lock()
_FB_RATE = {}                              # {ip_hash: [timestamps]}
_REFRESH_LOCK = threading.Lock()
_LAST_MANUAL_REFRESH = 0.0
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.environ.get("DATA_DIR", os.path.join(BASE_DIR, "data"))
CACHE_FILE = os.path.join(DATA_DIR, "cache.json")
COLLECT_STATS_FILE = os.path.join(DATA_DIR, "collect_stats.jsonl")
PANEL_VERSION = "2026-12-30-oss14"
DISPLAY_MODEL_VERSION = "additive-devig@" + PANEL_VERSION  # 展示基准标识（账本锁定记录用）
SNAPSHOT_FILE = os.path.join(DATA_DIR, "snapshots.jsonl")
SIGNAL_FILE = os.path.join(DATA_DIR, "signals.jsonl")  # 公开信号影子记录
LEDGER_FILE = os.path.join(DATA_DIR, "ledger.json")      # 战绩账本（自动结算）
SNAPSHOT_MAX_BYTES = 500 * 1024 * 1024     # 500MB才轮转，按日期归档不覆写，保3个月数据

AUTO_REFRESH_SEC = 10 * 60                 # 每 10 分钟自动刷新并采集快照
STALE_SEC = 10 * 60                        # 打开时超过 10 分钟自动更新
FETCH_TIMEOUT = 15

UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")

URL_500_MAIN = "https://trade.500.com/jczq/"
URL_500_BF = "https://trade.500.com/jczq/?playid=271&g=2"    # 比分
URL_500_JQS = "https://trade.500.com/jczq/?playid=270&g=2"   # 总进球数
URL_500_BQC = "https://trade.500.com/jczq/?playid=272&g=2"   # 半全场
URL_ESPN = ("https://site.api.espn.com/apis/site/v2/sports/soccer/all/"
            "scoreboard?dates={d}&limit=300")
URL_ESPN_LEAGUE = ("https://site.api.espn.com/apis/site/v2/sports/soccer/{lg}/"
                   "scoreboard?dates={d}&limit=100")
# 竞彩涉及联赛在现有 ESPN 数据源内按联赛代码补齐（2026-12-16 实测可用），
# 不单独接新信号源；ESPN 无此联赛代码的（韩职/日乙/葡乙/波兰/乌克兰/卡塔尔等）
# 如实暂无，不编造。all 总表有时漏场次，按联赛抓可补直播/沙盘/首发伤停。
ESPN_LEAGUES = [
    "jpn.1", "aus.1", "ned.2", "fra.2", "por.1", "eng.league_cup",
    "fifa.intercontinental_cup", "fifa.cwc", "eng.1", "esp.1", "ita.1",
    "ger.1", "fra.1", "ned.1", "uefa.champions", "uefa.europa",
    "uefa.europa.conf", "esp.copa_del_rey", "ita.coppa_italia",
    "ger.dfb_pokal", "fra.coupe_de_france", "eng.fa", "eng.2", "esp.2",
    "ita.2", "ger.2", "sco.1", "bel.1", "tur.1", "mex.1", "usa.1",
    "bra.1", "arg.1", "chn.1", "aut.1", "sui.1", "den.1", "nor.1",
    "swe.1", "cze.1", "gre.1", "rus.1", "ksa.1", "tha.1", "idn.1",
    "mys.1", "sgp.1", "chi.1", "col.1", "per.1", "uru.1", "rsa.1",
    "concacaf.champions", "caf.champions", "afc.champions",
]

# 中文队名 -> ESPN 英文名关键词（用于双源匹配；只作辅助，匹配不到不硬凑）
CN2EN = {
    "福伦丹": "volendam", "埃因": "eindhoven", "埃门": "emmen",
    "赫尔城": "hull", "热刺": "tottenham", "西班牙人": "espanyol",
    "塞尔塔": "celta", "本菲卡": "benfica", "布拉加": "braga",
    "索肖": "sochaux", "蒙彼利埃": "montpellier", "阿德莱德": "adelaide",
    "布里斯班": "brisbane", "尤文图斯": "juventus", "蒙扎": "monza",
    "曼城": "manchester city", "曼联": "manchester united",
    "利物浦": "liverpool", "阿森纳": "arsenal", "切尔西": "chelsea",
    "纽卡斯尔": "newcastle", "阿斯顿维拉": "aston villa",
    "西汉姆联": "west ham", "布莱顿": "brighton", "埃弗顿": "everton",
    "莱斯特城": "leicester", "狼队": "wolves", "富勒姆": "fulham",
    "伯恩茅斯": "bournemouth", "水晶宫": "crystal palace",
    "诺丁汉森林": "nottingham", "布伦特福德": "brentford",
    "皇家马德里": "real madrid", "皇马": "real madrid",
    "巴塞罗那": "barcelona", "巴萨": "barcelona",
    "马德里竞技": "atletico", "马竞": "atletico",
    "塞维利亚": "sevilla", "皇家贝蒂斯": "betis", "贝蒂斯": "betis",
    "比利亚雷亚尔": "villarreal", "皇家社会": "real sociedad",
    "毕尔巴鄂": "athletic", "瓦伦西亚": "valencia",
    "赫罗纳": "girona", "奥萨苏纳": "osasuna", "马洛卡": "mallorca",
    "国际米兰": "inter", "国米": "inter", "米兰": "ac milan",
    "那不勒斯": "napoli", "罗马": "roma", "拉齐奥": "lazio",
    "亚特兰大": "atalanta", "佛罗伦萨": "fiorentina",
    "博洛尼亚": "bologna", "都灵": "torino", "乌迪内斯": "udinese",
    "热那亚": "genoa", "拜仁慕尼黑": "bayern", "拜仁": "bayern",
    "多特蒙德": "dortmund", "莱比锡": "leipzig",
    "勒沃库森": "leverkusen", "斯图加特": "stuttgart",
    "法兰克福": "frankfurt", "沃尔夫斯堡": "wolfsburg",
    "巴黎圣日耳曼": "paris saint-germain", "巴黎": "paris saint-germain",
    "马赛": "marseille", "摩纳哥": "monaco", "里尔": "lille",
    "里昂": "lyon", "尼斯": "nice", "朗斯": "lens", "雷恩": "rennes",
    "波尔图": "porto", "葡萄牙体育": "sporting", "里斯本竞技": "sporting",
    "阿贾克斯": "ajax", "埃因霍温": "psv", "费耶诺德": "feyenoord",
    "阿尔克马尔": "az alkmaar", "特温特": "twente",
    "凯尔特人": "celtic", "流浪者": "rangers",
    "加拉塔萨雷": "galatasaray", "费内巴切": "fenerbahce",
    "贝西克塔斯": "besiktas", "布鲁日": "brugge", "安德莱赫特": "anderlecht",
    "巴黎圣曼": "paris saint-germain", "马姆洛迪": "mamelodi",
    "大阪钢巴": "gamba", "柏太阳神": "kashiwa", "鹿岛鹿角": "kashima",
    "町田泽维": "machida", "桑德兰": "sunderland", "维迪斯": "vitesse",
    "川崎前锋": "kawasaki", "横滨水手": "yokohama", "浦和红钻": "urawa",
    "名古屋鲸八": "nagoya", "广岛三箭": "hiroshima", "神户胜利船": "vissel",
    "东京FC": "tokyo", "大阪樱花": "cerezo", "京都不死鸟": "kyoto",
    "福冈黄蜂": "avispa", "札幌冈萨多": "sapporo", "鸟栖沙岩": "tosu",
    "墨尔本胜利": "melbourne victory", "墨尔本城": "melbourne city",
    "悉尼": "sydney", "西悉尼流浪者": "western sydney",
    "珀斯光荣": "perth", "惠灵顿凤凰": "wellington",
    "中央海岸水手": "central coast", "纽卡斯尔喷气机": "newcastle jets",
    "布里斯班狮吼": "brisbane", "阿德莱德联": "adelaide",
    "西部联": "western united", "麦克阿瑟FC": "macarthur",
    "中日德兰": "midtjylland", "斯海杜克": "hajduk", "贝红星": "red star",
    "特拉布宗": "trabzonspor", "根特": "gent", "布兰": "brann",
    "赫塔费": "getafe", "弗洛西诺": "frosinone", "图卢兹": "toulouse",
    "纽伦堡": "nurnberg", "奥斯纳": "osnabruck", "格拉夫": "graafschap",
    "赫拉克勒": "heracles", "不来梅": "werder", "西布罗姆": "west bromwich",
    "谢菲联": "sheffield united", "温哥华": "vancouver", "新英格兰": "new england",
    "珀斯": "perth", "悉尼FC": "sydney",
    # 2026-12-20 维护补：无 espnId 条目结算兜底映射（周六009/010/014/015 漏结算根因）
    "美因茨": "mainz", "科隆": "cologne", "埃沃斯堡": "elversberg",
    "汉堡": "hamburg", "SBV精英": "excelsior", "阿尔克马": "az alkmaar",
    "AC米兰": "ac milan", "科莫": "como", "奈梅亨": "nijmegen",
    "海牙": "den haag", "巴列卡诺": "rayo vallecano", "马拉加": "málaga",
    "柏林联合": "union berlin", "霍芬海姆": "hoffenheim",
    "诺丁汉": "nottingham", "威尼斯": "venezia", "卡利亚里": "cagliari",
    "弗赖堡": "freiburg", "沙尔克04": "schalke", "门兴": "mönchengladbach",
    "南锡": "nancy", "水晶宫": "crystal palace",
    # 2026-12-25 维护补：竞彩简称漏映射致周六002/007 无 espnId/近况/参考盘
    "维拉": "aston villa", "利兹联": "leeds united",
    "伊普斯": "ipswich town", "布伦特": "brentford",
    # 2026-12-26 维护补：竞彩简称漏映射致周六001/周日001-004 无 espnId/近况/参考盘
    "西悉尼": "western sydney", "纽喷气机": "newcastle jets",
    "奥克兰FC": "auckland", "中央海岸": "central coast",
    "考文垂": "coventry", "圣克拉拉": "santa clara",
    "阿马多拉": "estrela",
    # 2026-12-26 cnmap3：英冠10场+周一葡超3场简称漏映射（espnUnmatched=13）
    "米堡": "middlesbrough", "博尔顿": "bolton", "伯恩利": "burnley",
    "普雷斯顿": "preston", "德比郡": "derby county",
    "斯托克城": "stoke city", "雷克斯": "wrexham",
    "诺维奇": "norwich city", "伍尔弗汉普顿": "wolverhampton",
    "斯旺西": "swansea city", "加的夫城": "cardiff city",
    "米尔沃尔": "millwall", "布莱克本": "blackburn rovers",
    "伯明翰": "birmingham city", "林肯城": "lincoln city",
    "查尔顿": "charlton athletic", "南安普敦": "southampton",
    "马里迪莫": "maritimo", "吉维森特": "gil vicente",
    "阿罗卡": "arouca", "葡国民": "nacional",
    # 2026-12-30 cnmap4：周二7场已完场挂待结算，根因每场至少一队竞彩简称漏映射
    "墨胜利": "melbourne victory", "惠灵顿": "wellington",
    "卡萨皮亚": "casa pia", "法马利康": "famalicao",
    "女王巡游": "queens park rangers", "女王巡游者": "queens park rangers",
    "布城": "bristol city", "布里斯托城": "bristol city",
    "朴次茅斯": "portsmouth", "沃特福德": "watford",
    "里斯本": "sporting cp",
}


def _fold_name(s):
    """队名匹配折叠重音/大小写（Marítimo≈maritimo、Málaga≈malaga）。"""
    import unicodedata
    return "".join(c for c in unicodedata.normalize("NFKD", str(s or ""))
                   if not unicodedata.combining(c)).lower()


def now_bj():
    return datetime.now(BJ)


def fetch_bytes(url, timeout=FETCH_TIMEOUT):
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        "Accept": "text/html,application/json,*/*",
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def fetch_text_gbk(url):
    raw = fetch_bytes(url)
    for enc in ("gbk", "gb2312", "utf-8"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            continue
    return raw.decode("gbk", "ignore")


def fnum(x):
    try:
        v = float(x)
        return v if v > 1.0 else None
    except (TypeError, ValueError):
        return None


# ---------------------------------------------------------------- 500 解析
def _attrs(chunk):
    return dict(re.findall(r'data-([a-zA-Z]+)="([^"]*)"', chunk[:1500]))


def _odds_by_type(chunk, types):
    """返回 {type: {value: sp}}"""
    out = {t: {} for t in types}
    for m in re.finditer(
            r'data-type="([a-z]+)"\s+data-value="([^"]*)"\s+data-sp="([0-9.]+)"',
            chunk):
        t, v, sp = m.group(1), m.group(2), fnum(m.group(3))
        if t in out and sp:
            out[t][v] = sp
    return out


def parse_500(html):
    """把 500 竞彩页解析成 {fixtureid: match_dict}（只取页面自带字段）。"""
    matches = {}
    if not html:
        return matches
    chunks = html.split('<tr class="bet-tb-tr"')[1:]
    for chunk in chunks:
        a = _attrs(chunk)
        fid = a.get("fixtureid") or a.get("id")
        if not fid or not a.get("matchnum"):
            continue
        sub = {}
        for kv in (a.get("subactive") or "").split(","):
            if ":" in kv:
                k, v = kv.split(":", 1)
                sub[k] = v.strip() == "1"
        ranks = re.findall(r'title="排名第(\d+)"', chunk[:3000])
        odds = _odds_by_type(chunk, ("nspf", "spf", "bf", "jqs", "bqc"))
        m = matches.get(fid)
        if m is None:
            m = {
                "id": "jc-" + fid,
                "isJc": True,
                "jcCode": a.get("matchnum"),
                "league": a.get("simpleleague") or "",
                "home": a.get("homesxname") or "",
                "away": a.get("awaysxname") or "",
                "homeRank": int(ranks[0]) if len(ranks) > 0 else None,
                "awayRank": int(ranks[1]) if len(ranks) > 1 else None,
                "processDate": a.get("processdate") or "",
                "matchDate": a.get("matchdate") or "",
                "matchTime": a.get("matchtime") or "",
                "buyEndTime": a.get("buyendtime") or "",
                "handicap": _to_int(a.get("rangqiu")),
                "isActive": a.get("isactive") == "1",
                "isEnd": a.get("isend") == "1",
                "singleSpf": bool(sub.get("nspfdg")),
                "singleBf": bool(sub.get("bfdg")),
                "odds": {}, "handicapOdds": {}, "scoreOdds": {}, "goalOdds": {},
                "halfOdds": {},
            }
            matches[fid] = m
        if odds["nspf"]:
            m["odds"] = {"home": odds["nspf"].get("3"),
                         "draw": odds["nspf"].get("1"),
                         "away": odds["nspf"].get("0")}
        if odds["spf"]:
            m["handicapOdds"] = {"home": odds["spf"].get("3"),
                                 "draw": odds["spf"].get("1"),
                                 "away": odds["spf"].get("0")}
        if odds["bf"]:
            m["scoreOdds"] = odds["bf"]
        if odds["jqs"]:
            m["goalOdds"] = odds["jqs"]
        if odds["bqc"]:
            m["halfOdds"] = odds["bqc"]
    return matches


def _to_int(x):
    try:
        return int(float(x))
    except (TypeError, ValueError):
        return 0


# ---------------------------------------------------------------- ESPN 解析
def american_to_decimal(v):
    try:
        n = float(str(v).replace("+", ""))
    except (TypeError, ValueError):
        return None
    if n == 0:
        return None
    return round(1 + (n / 100 if n > 0 else 100 / abs(n)), 3)


def parse_espn(payload):
    events = []
    for e in (payload or {}).get("events", []) or []:
        try:
            comp = (e.get("competitions") or [{}])[0]
            home = away = None
            for c in comp.get("competitors", []):
                team = c.get("team", {})
                info = {
                    "id": str(team.get("id") or ""),
                    "name": team.get("displayName") or "", "loc": team.get("location") or "",
                    "form": c.get("form") or "",
                    "record": ((c.get("records") or [{}])[0].get("summary")
                               or ""),
                    "score": c.get("score"),
                    "stats": {st.get("name"): st.get("displayValue")
                              for st in c.get("statistics", []) or []
                              if st.get("name")},
                }
                if c.get("homeAway") == "home":
                    home = info
                else:
                    away = info
            if not home or not away:
                continue
            kickoff_utc = datetime.strptime(
                e["date"], "%Y-%m-%dT%H:%MZ").replace(tzinfo=timezone.utc)
            status = e.get("status", {}).get("type", {})
            odds = (comp.get("odds") or [{}])[0] or {}
            ml = odds.get("moneyline") or {}

            def ml_odds(side):
                node = (ml.get(side) or {})
                for phase in ("close", "open"):
                    v = american_to_decimal((node.get(phase) or {}).get("odds"))
                    if v:
                        return v
                return None

            total = odds.get("total") or {}

            def total_odds(side):
                node = (total.get(side) or {})
                for phase in ("close", "open"):
                    v = american_to_decimal((node.get(phase) or {}).get("odds"))
                    if v:
                        return v
                return None

            live_events = []
            for d in comp.get("details", []) or []:
                try:
                    tid = str((d.get("team") or {}).get("id") or "")
                    live_events.append({
                        "type": (d.get("type") or {}).get("text") or "",
                        "clock": (d.get("clock") or {}).get(
                            "displayValue") or "",
                        "side": ("home" if tid == home["id"] else
                                 "away" if tid == away["id"] else ""),
                        "scoring": bool(d.get("scoringPlay")),
                        "yellow": bool(d.get("yellowCard")),
                        "red": bool(d.get("redCard")),
                        "penalty": bool(d.get("penaltyKick")),
                        "ownGoal": bool(d.get("ownGoal")),
                        "players": [a.get("displayName") or ""
                                    for a in d.get("athletesInvolved",
                                                   []) or []],
                    })
                except Exception:
                    continue
            events.append({
                "espnId": e.get("id"),
                "kickoffBj": kickoff_utc.astimezone(BJ),
                "homeEn": home["name"], "awayEn": away["name"],
                "venueCity": ((comp.get("venue") or {}).get("address") or {}).get("city") or "",
                "venueCountry": ((comp.get("venue") or {}).get("address") or {}).get("country") or "",
                "homeLoc": home.get("loc") or "", "awayLoc": away.get("loc") or "",
                "homeForm": home["form"], "awayForm": away["form"],
                "homeRecord": home["record"], "awayRecord": away["record"],
                "homeScore": home["score"], "awayScore": away["score"],
                "state": status.get("state") or "pre",
                "statusDetail": (status.get("shortDetail")
                                 or status.get("detail")
                                 or status.get("description") or ""),
                "statusName": status.get("name") or "",
                "clock": e.get("status", {}).get("displayClock") or "",
                "liveEvents": live_events,
                "liveStats": {"home": home["stats"],
                              "away": away["stats"]},
                "note": comp.get("altGameNote") or "",
                "refOdds": {"home": ml_odds("home"), "draw": ml_odds("draw"),
                            "away": ml_odds("away")},
                "overUnder": odds.get("overUnder"),
                "overOdds": total_odds("over"),
                "underOdds": total_odds("under"),
                "provider": (odds.get("provider") or {}).get("name")
                            or "DraftKings",
            })
        except Exception:
            continue
    return events


def _espn_urls(deltas, leagues=False):
    today = now_bj().date()
    urls = [URL_ESPN.format(d=(today + timedelta(days=x)).strftime("%Y%m%d"))
            for x in deltas]
    if leagues:
        for lg in ESPN_LEAGUES:
            for x in deltas:
                urls.append(URL_ESPN_LEAGUE.format(
                    lg=lg, d=(today + timedelta(days=x)).strftime("%Y%m%d")))
    return urls


def _live_league_deltas(at=None):
    """直播联赛补抓的 ESPN dates 偏移（以北京时间日期为基准）：
    ESPN dates 按美东日期，北京时间凌晨/上午的直播场落在前一日
    日期，只抓当日会漏凌晨场次的联赛补抓；14点后美东已入当日，
    只抓当日即可，避免全天双倍请求。"""
    hour = (at or now_bj()).hour
    return (-1, 0) if hour < 14 else (0,)


def _fetch_espn_events(urls):
    """并发抓 ESPN 总表+按联赛比分牌，合并去重；单源失败不拖垮整体。"""
    from concurrent.futures import ThreadPoolExecutor
    seen, events, errors = set(), [], []

    def one(url):
        payload = json.loads(fetch_bytes(url).decode("utf-8", "ignore"))
        return parse_espn(payload)

    with ThreadPoolExecutor(max_workers=10) as pool:
        for fut in [pool.submit(one, u) for u in urls]:
            try:
                for ev in fut.result():
                    if ev["espnId"] not in seen:
                        seen.add(ev["espnId"])
                        events.append(ev)
            except Exception as exc:
                errors.append("ESPN: %s" % exc)
    return events, errors


_ESPN_FETCH_STATS = {"attempts": 0, "successes": 0}


def fetch_espn():
    """总表抓昨天至+3天；竞彩联赛按代码补抓昨天至明天，合并去重。"""
    _urls1 = _espn_urls((-3, -2, -1, 0, 1, 2, 3))
    events, errors = _fetch_espn_events(_urls1)
    _urls2 = [u for u in _espn_urls((-1, 0, 1), leagues=True) if "/all/" not in u]
    extra, extra_errors = _fetch_espn_events(_urls2)
    _att = len(_urls1) + len(_urls2)
    _ESPN_FETCH_STATS.update(
        {"attempts": _att,
         "successes": _att - len(errors) - len(extra_errors)})
    seen = {e["espnId"] for e in events}
    for ev in extra:
        if ev["espnId"] not in seen:
            seen.add(ev["espnId"])
            events.append(ev)
    return events, errors + extra_errors


# ---------------------------------------------------------------- 模型计算
def devig(odds):
    """赔率去水：返回 (概率dict, 返还率)。odds 为 {key: decimal}。"""
    inv = {k: 1.0 / v for k, v in odds.items() if v and v > 1}
    if len(inv) < 2:
        return {}, None
    s = sum(inv.values())
    # 加法去水（等额扣水）：千问独立实验验证优于乘法归一，修热门低估/冷门高估。
    if len(inv) <= 3:
        adj = (s - 1.0) / len(inv)
        probs = {k: max(0.005, v - adj) for k, v in inv.items()}
    else:
        probs = {k: v / s for k, v in inv.items()}  # 多项盘用乘法，避免地板抬高冷门
    tot = sum(probs.values())
    return {k: v / tot for k, v in probs.items()}, round(1.0 / s, 4)


def rating_of(prob, disagree=False):
    if prob >= 0.60:
        r = "推荐"
    elif prob >= 0.48:
        r = "谨慎"
    else:
        r = "观望"
    if disagree:
        r = {"推荐": "谨慎", "谨慎": "观望", "观望": "观望"}[r]
    return r


def stars_of(prob, disagree=False):
    s = 5 if prob >= 0.70 else 4 if prob >= 0.60 else 3 if prob >= 0.52 \
        else 2 if prob >= 0.45 else 1
    return max(1, s - (1 if disagree else 0))


PICK_LABEL = {"home": "主胜", "draw": "平局", "away": "客胜"}


def score_group(label):
    if "胜" in label:
        return "home"
    if "平" in label:
        return "draw"
    if "负" in label:
        return "away"
    try:
        h, a = (int(x) for x in label.split(":"))
    except Exception:
        return "other"
    return "home" if h > a else "draw" if h == a else "away"


# ---------------------------------------------------------------- 天机模型
# club_model_v3 系数（football-model-v1.zip / model_coefficients.json）。
# 诚实标注：这是影子校准模型，仅小幅校准去水概率，回测未打穿水位；
# 不影响现有推荐评级/信心星/主推逻辑。面板实时可得特征用真实值
# （pH/pD/pA/p_diff/payout/联赛分组/赔率变化 move），实时不可得特征
# （elo/form/rest/xG代理/战意等）用 feature_mean 填充（标准化后为 0）。
# 集成：0.8*模型 + 0.2*去水概率（poisson 权重为 0）。
SHADOW_MODEL = {'features': ['pH',
              'pD',
              'pA',
              'p_diff',
              'payout',
              'elo_diff',
              'form_pts_diff',
              'form_gf_diff',
              'form_ga_diff',
              'venue_form_diff',
              'rest_diff',
              'grp_eu_second',
              'grp_eu_other',
              'grp_americas',
              'grp_asia',
              'sot_diff',
              'sot_against_diff',
              'has_shots',
              'ppg_diff',
              'gap_releg_diff',
              'gap_top4_diff',
              'games_diff',
              'consec_away',
              'moveH',
              'moveD',
              'moveA',
              'has_move'],
 'coef': {'pH': [0.158, -0.0067, -0.1513],
          'pD': [-0.078, 0.1122, -0.0341],
          'pA': [-0.151, -0.0273, 0.1782],
          'p_diff': [0.1561, 0.0095, -0.1657],
          'payout': [0.0049, -0.0075, 0.0026],
          'elo_diff': [0.0119, -0.0019, -0.01],
          'form_pts_diff': [0.001, -0.0074, 0.0064],
          'form_gf_diff': [-0.0107, -0.0043, 0.015],
          'form_ga_diff': [-0.0061, 0.0002, 0.0059],
          'venue_form_diff': [-0.0081, 0.006, 0.002],
          'rest_diff': [-0.0011, 0.0033, -0.0023],
          'grp_eu_second': [0.0145, -0.0153, 0.0008],
          'grp_eu_other': [0.0086, -0.0062, -0.0023],
          'grp_americas': [0.0098, -0.0031, -0.0067],
          'grp_asia': [0.0118, -0.0087, -0.0031],
          'sot_diff': [0.0086, -0.0093, 0.0006],
          'sot_against_diff': [0.0098, -0.0057, -0.0041],
          'has_shots': [0.005, 0.0045, -0.0094],
          'ppg_diff': [-0.0058, 0.0071, -0.0014],
          'gap_releg_diff': [-0.012, -0.0003, 0.0123],
          'gap_top4_diff': [-0.012, -0.0003, 0.0123],
          'games_diff': [0.003, -0.0026, -0.0004],
          'consec_away': [-0.0069, -0.0013, 0.0083],
          'moveH': [0.032, -0.0003, -0.0316],
          'moveD': [-0.0108, 0.0169, -0.0062],
          'moveA': [-0.0307, -0.0068, 0.0375],
          'has_move': [-0.0062, 0.0015, 0.0047]},
 'intercept': [0.2937, -0.1635, -0.1302],
 'feature_mean': {'pH': 0.433238,
                  'pD': 0.262316,
                  'pA': 0.304446,
                  'p_diff': 0.128791,
                  'payout': 0.940806,
                  'elo_diff': 0.60381,
                  'form_pts_diff': -0.040207,
                  'form_gf_diff': -0.027263,
                  'form_ga_diff': -0.028542,
                  'venue_form_diff': 0.41346,
                  'rest_diff': -0.00035,
                  'grp_eu_second': 0.364804,
                  'grp_eu_other': 0.307533,
                  'grp_americas': 0.133589,
                  'grp_asia': 0.045801,
                  'sot_diff': -0.042386,
                  'sot_against_diff': -0.042343,
                  'has_shots': 0.558162,
                  'ppg_diff': -0.024603,
                  'gap_releg_diff': -0.018217,
                  'gap_top4_diff': -0.018217,
                  'games_diff': 0.000168,
                  'consec_away': 0.198734,
                  'moveH': -0.000325,
                  'moveD': 0.000556,
                  'moveA': -0.000231,
                  'has_move': 0.430805},
 'feature_std': {'pH': 0.150733,
                 'pD': 0.042023,
                 'pA': 0.136029,
                 'p_diff': 0.284047,
                 'payout': 0.012412,
                 'elo_diff': 1.036945,
                 'form_pts_diff': 0.922983,
                 'form_gf_diff': 0.84844,
                 'form_ga_diff': 0.814909,
                 'venue_form_diff': 0.929447,
                 'rest_diff': 0.336598,
                 'grp_eu_second': 0.481375,
                 'grp_eu_other': 0.461472,
                 'grp_americas': 0.340211,
                 'grp_asia': 0.209054,
                 'sot_diff': 1.334747,
                 'sot_against_diff': 1.282454,
                 'has_shots': 0.496606,
                 'ppg_diff': 0.769684,
                 'gap_releg_diff': 1.228105,
                 'gap_top4_diff': 1.228105,
                 'games_diff': 0.140328,
                 'consec_away': 0.399048,
                 'moveH': 0.019824,
                 'moveD': 0.007657,
                 'moveA': 0.017979,
                 'has_move': 0.495189},
 'ensemble_weights_model_poisson_base': [0.8, 0.0, 0.2]}

_LEAGUE_GROUPS = {
    "eu_second": {"英冠", "英甲", "英乙", "英格兰全国联赛", "苏超", "苏冠",
                  "苏甲", "苏乙", "德乙", "意乙", "西乙", "法乙"},
    "eu_other": {"荷甲", "荷乙", "葡超", "比甲", "土超", "希超", "奥甲",
                 "丹超", "芬超", "爱尔兰超", "挪超", "波兰超", "罗甲",
                 "俄超", "瑞典超", "瑞士超", "克罗地亚甲", "捷克甲",
                 "乌克兰超", "匈牙利甲", "塞尔维亚超"},
    "americas": {"阿甲", "巴甲", "墨超", "美职联", "智利甲", "哥伦比亚甲"},
    "asia": {"中超", "日职", "日乙", "韩职", "澳超", "沙特联"},
}
# top5（英超/西甲/意甲/德甲/法甲）为基准组，四组哑变量均为 0；
# 国家队/杯赛/未知联赛同样为基准组，影子概率仅作参考。

# 每场首次快照的去水概率 {match_id: {home,draw,away}}，用于赔率变化 move。
FIRST_PROBS = {}


def _load_first_probs():
    """启动时从快照文件恢复各场首次去水概率（只读首现行）。"""
    try:
        with open(SNAPSHOT_FILE, "r", encoding="utf-8") as f:
            for line in f:
                try:
                    row = json.loads(line)
                except Exception:
                    continue
                mid = row.get("id")
                probs, _ = devig(row.get("odds") or {})  # 用当前口径现算，避免旧快照口径混用假异动
                if mid and mid not in FIRST_PROBS and len(probs) == 3:
                    FIRST_PROBS[mid] = probs
    except Exception:
        pass


def shadow_probs(m):
    """展示概率与价值差（2026-12-22评审：v3训练乘法去水/在线加法输入
    口径不一致，退出正式展示冻结存档；展示改纯加法去水基准，
    v3概率只写 m['modelProbsV3'] 进快照/信号后台对照，v4b继续影子）。"""
    probs, odds = m.get("probs") or {}, m.get("odds") or {}
    if len(probs) < 3 or not all(odds.get(k) for k in ("home", "draw", "away")):
        m["modelProbs"] = None
        m["modelProbsV3"] = None
        m["modelEdge"] = None
        m["modelBestEdge"] = None
        m["valueTip"] = None
        m["modelProbsV4"] = None
        m["modelProbsV4Version"] = None
        return
    first = FIRST_PROBS.get(m.get("id"))
    has_move = 1.0 if first else 0.0
    league = m.get("league") or ""
    feats = {
        "pH": probs["home"], "pD": probs["draw"], "pA": probs["away"],
        "p_diff": probs["home"] - probs["away"],
        "payout": max(0.90, min(0.96, m.get("payoutRate") or SHADOW_MODEL["feature_mean"]["payout"])),  # 线上SP返还率约0.88为分布外，截断对齐训练分布
        "moveH": (probs["home"] - first["home"]) if first else 0.0,
        "moveD": (probs["draw"] - first["draw"]) if first else 0.0,
        "moveA": (probs["away"] - first["away"]) if first else 0.0,
        "has_move": has_move,
    }
    for g, names in _LEAGUE_GROUPS.items():
        feats["grp_" + g] = 1.0 if league in names else 0.0
    mean, std = SHADOW_MODEL["feature_mean"], SHADOW_MODEL["feature_std"]
    logits = list(SHADOW_MODEL["intercept"])
    for name in SHADOW_MODEL["features"]:
        x = feats.get(name, mean[name])          # 不可得特征用均值填充
        z = (x - mean[name]) / (std[name] or 1.0)
        coef = SHADOW_MODEL["coef"][name]
        for i in range(3):
            logits[i] += coef[i] * z
    mx = max(logits)
    exps = [math.exp(v - mx) for v in logits]
    tot = sum(exps)
    keys = ("home", "draw", "away")
    # 线上特征缺失填均值导致协变量漂移，模型权重0.8收缩到0.5向去水靠拢（2026-12-18 外部建议纯化后批准）。
    w_model, _w_poi, w_base = 0.5, 0.0, 0.5
    v3 = {k: round((w_model * (exps[i] / tot) + w_base * probs[k])
                    / (w_model + w_base), 4)
          for i, k in enumerate(keys)}
    m["modelProbsV3"] = v3            # 冻结存档，后台对照，不进展示
    model = {k: round(probs[k], 4) for k in keys}   # 纯加法去水基准
    m["modelProbs"] = model
    m["modelEdge"] = {k: round(model[k] * odds[k] - 1, 4) for k in keys}
    best = max(keys, key=lambda k: m["modelEdge"][k])
    m["modelBestEdge"] = {"key": best, "label": PICK_LABEL[best],
                          "edge": m["modelEdge"][best]}
    # 价值推荐层：只做提示，不改主推/评级/账本锁定口径。
    best_edge = m["modelEdge"][best]
    pick = m.get("pick")
    pick_odds = odds.get(pick) if pick else None
    pick_edge = m["modelEdge"].get(pick) if pick else None
    hot_low = bool(pick_odds and pick_odds < 1.50
                   and pick_edge is not None and pick_edge < 0)
    if best_edge > 0:
        kind = "candidate"
        text = "价值候选：%s 赔率%.2f 价值差%+.1f%%" % (
            PICK_LABEL[best], odds[best], best_edge * 100)
        if hot_low and best != pick:
            text += " · 热门低赔·不适合串关"
    elif best_edge < -0.08:
        kind, text = "none", "无价值·观望（最高价值差%+.1f%%）" % (best_edge * 100)
    elif hot_low:
        kind, text = "hot", "热门低赔·不适合串关（主推价值差%+.1f%%）" % (pick_edge * 100)
    else:
        # edge<=0 期望为负/零，不标绿（candidate 绿）：-2%~0 只是接近合理
        kind = "weak"
        text = ("接近合理·价值差非正（最高价值差%+.1f%%）" % (best_edge * 100)
                if best_edge > -0.02 else
                "价值不足·谨慎（最高价值差%+.1f%%）" % (best_edge * 100))
    m["valueTip"] = {"kind": kind, "key": best, "label": PICK_LABEL[best],
                     "odds": odds[best], "edge": best_edge, "text": text}
    v4_close_probs(m)  # 影子并行记录，失败不影响现模型



# 天机 v4b 临场版影子（2026-12-21重训：真实收盘赔率加法去水为基准，修复旧v4乘法训练/
# 加法推理双重锐化；不展示、不改主推/星级/价值差/账本）。重训结论：相对纯加法去水
# 无已证明增量（CI含零），影子以 v4b-additive-20261221 标记重新起算，旧影子记录不混池。
V4_SHADOW_VERSION = "v4b-additive-20261221"
V4_CLOSE_MODEL = {'base': 'log(真实收盘赔率加法去水概率)',
 'coef': {'grp_americas': [0.0, 0.0, 0.0],
          'grp_asia': [0.0, 0.0, 0.0],
          'grp_eu_other': [-0.00203158, 0.00193438, 9.72e-05],
          'grp_eu_second': [0.00367836, -0.00219523, -0.00148313],
          'has_move': [0.0, 0.0, 0.0],
          'moveA': [-0.00092923, -0.00124202, 0.00217125],
          'moveD': [0.00015013, 0.00014823, -0.00029836],
          'moveH': [0.0007852, 0.0010695, -0.0018547],
          'pA': [-0.00265657, -0.0005394, 0.00319597],
          'pD': [-0.00261938, 0.00324792, -0.00062854],
          'pH': [0.00316966, -0.00044231, -0.00272735],
          'p_diff': [0.00295552, 2.564e-05, -0.00298117],
          'payout_clip': [-0.00060844, -0.00011878, 0.00072722]},
 'feature_formulas': {'grp_*': '按 league_group_mapping one-hot；top5 与未映射联赛四组全 0',
                      'has_move': '有开盘快照=1，否则 move 置 0 且 has_move=0（系数为 0，不影响输出）',
                      'moveH/moveD/moveA': '当前加法去水概率 - 开盘(首个快照)加法去水概率',
                      'pH/pD/pA': '当前赔率加法去水: inv=1/odds; s=sum(inv); p_i=max(0.005, inv_i-(s-1)/3) '
                                  '后归一',
                      'p_diff': 'pH-pA',
                      'payout_clip': 'clip(1/s, 0.90, 0.96)，s 为当前赔率倒数和'},
 'feature_mean': {'grp_americas': 0.0,
                  'grp_asia': 0.0,
                  'grp_eu_other': 0.19501118,
                  'grp_eu_second': 0.57233084,
                  'has_move': 1.0,
                  'moveA': -0.00057234,
                  'moveD': 0.00135014,
                  'moveH': -0.0007778,
                  'pA': 0.3097158,
                  'pD': 0.25660515,
                  'pH': 0.43367905,
                  'p_diff': 0.12396325,
                  'payout_clip': 0.93959181},
 'feature_std': {'grp_americas': 1.0,
                 'grp_asia': 1.0,
                 'grp_eu_other': 0.39620931,
                 'grp_eu_second': 0.49474059,
                 'has_move': 1.0,
                 'moveA': 0.02900354,
                 'moveD': 0.01220222,
                 'moveH': 0.0319908,
                 'pA': 0.14953687,
                 'pD': 0.04721613,
                 'pH': 0.16434985,
                 'p_diff': 0.31066852,
                 'payout_clip': 0.01260714},
 'features': ['pH',
              'pD',
              'pA',
              'p_diff',
              'payout_clip',
              'grp_eu_second',
              'grp_eu_other',
              'grp_americas',
              'grp_asia',
              'moveH',
              'moveD',
              'moveA',
              'has_move'],
 'intercept': [-0.00972076, 0.01822827, -0.00850751],
 'lambda': 1.0,
 'league_group_mapping': {'grp_americas': ['ARG', 'BRA', 'MEX', 'USA'],
                          'grp_asia': ['CHN', 'JPN'],
                          'grp_eu_other': ['N1',
                                           'B1',
                                           'P1',
                                           'T1',
                                           'G1',
                                           'AUT',
                                           'BEL',
                                           'DNK',
                                           'FIN',
                                           'GRC',
                                           'IRL',
                                           'NOR',
                                           'POL',
                                           'ROU',
                                           'RUS',
                                           'SWE',
                                           'SWZ',
                                           'TUR'],
                          'grp_eu_second': ['E1',
                                            'E2',
                                            'E3',
                                            'EC',
                                            'SC0',
                                            'SC1',
                                            'SC2',
                                            'SC3',
                                            'D2',
                                            'I2',
                                            'SP2',
                                            'F2'],
                          'top5(基线,四组全0)': ['E0', 'SP1', 'D1', 'I1', 'F1']},
 'notes': 'grp_americas/grp_asia 在训练子集恒为 0、系数恒为 0，这类联赛等同 top5 基线组；has_move 训练子集恒为 1、系数恒为 0。',
 'payout_clip': [0.9, 0.96],
 'predict_formula': 'z_i=(x_i-feature_mean_i)/feature_std_i; logits=log(p)+intercept+sum_i '
                    'z_i*coef_i; p_out=softmax(logits)',
 'train_n': 56366}

def v4_close_probs(m):
    """v4临场版三向概率，只写 m['modelProbsV4'] 供快照/信号日志影子对比。"""
    probs, odds = m.get("probs") or {}, m.get("odds") or {}
    if len(probs) < 3 or not all(odds.get(k) for k in ("home", "draw", "away")):
        m["modelProbsV4"] = None
        m["modelProbsV4Version"] = None
        return
    first = FIRST_PROBS.get(m.get("id"))
    league = m.get("league") or ""
    feats = {
        "pH": probs["home"], "pD": probs["draw"], "pA": probs["away"],
        "p_diff": probs["home"] - probs["away"],
        "payout_clip": max(0.90, min(0.96, m.get("payoutRate") or 0.938268)),
        "moveH": (probs["home"] - first["home"]) if first else 0.0,
        "moveD": (probs["draw"] - first["draw"]) if first else 0.0,
        "moveA": (probs["away"] - first["away"]) if first else 0.0,
        "has_move": 1.0 if first else 0.0,
    }
    for g, names in _LEAGUE_GROUPS.items():
        feats["grp_" + g] = 1.0 if league in names else 0.0
    mean, std = V4_CLOSE_MODEL["feature_mean"], V4_CLOSE_MODEL["feature_std"]
    keys = ("home", "draw", "away")
    logits = [math.log(max(probs[k], 1e-6)) + V4_CLOSE_MODEL["intercept"][i]
              for i, k in enumerate(keys)]
    for name in V4_CLOSE_MODEL["features"]:
        x = feats.get(name, mean[name])
        z = (x - mean[name]) / (std[name] or 1.0)
        c = V4_CLOSE_MODEL["coef"][name]
        for i in range(3):
            logits[i] += c[i] * z
    mx = max(logits)
    exps = [math.exp(v - mx) for v in logits]
    tot = sum(exps)
    m["modelProbsV4"] = {k: round(exps[i] / tot, 4) for i, k in enumerate(keys)}
    m["modelProbsV4Version"] = V4_SHADOW_VERSION


DRAW_GUARD_THRESHOLD = 0.28  # 防平提示阈值：模型平局概率>=28%才标（2026-12-20批准）

def _draw_guard(m):
    """防平影子标记：双记模型/去水平局概率、平SP/是否触发。不改主推/星级/账本。
    展示口径暂不变（仍按 modelProbs 触发），双记供攒样本后比较哪种触发更准。"""
    mp = m.get("modelProbs") or {}
    dp = mp.get("draw")
    devig_dp = (m.get("probs") or {}).get("draw")
    dsp = (m.get("odds") or {}).get("draw")
    if dp is None and devig_dp is None:
        return None
    return {"drawProb": dp, "drawProbModel": dp, "drawProbDevig": devig_dp,
            "drawSp": dsp, "threshold": DRAW_GUARD_THRESHOLD,
            "triggered": bool(dp is not None and dp >= DRAW_GUARD_THRESHOLD and dsp),
            "triggeredDevig": bool(devig_dp is not None and devig_dp >= DRAW_GUARD_THRESHOLD and dsp)}

def _event_time_fields(data, m):
    """快照截点字段（影子落盘专用，不进 payload/展示）。

    observed_at=数据采集时间，as_of=预测截点（本批刷新时点）。
    校验 observed_at<=as_of<kickoff，不满足只标记不静默丢弃：
    赛中/赛后行会带 as_of_not_before_kickoff，离线赛前分析按
    eventTimeOk 过滤即可。时间均为北京时间字符串。"""
    observed = data.get("fetchedAt") or None
    as_of = observed
    flags = []
    def _parse(s):
        for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
            try:
                return datetime.strptime(str(s)[:19], fmt)
            except Exception:
                continue
        return None
    t_obs, t_asof, t_kick = _parse(observed), _parse(as_of), _parse(m.get("kickoff"))
    if t_obs is None:
        flags.append("missing_observed_at")
    if t_asof is None:
        flags.append("missing_as_of")
    if t_kick is None:
        flags.append("missing_kickoff")
    if t_obs is not None and t_asof is not None and t_obs > t_asof:
        flags.append("observed_after_as_of")
    if t_asof is not None and t_kick is not None and not t_asof < t_kick:
        flags.append("as_of_not_before_kickoff")
    t_buy = _parse(m.get("buyEndTime"))
    mins = (round((t_buy - t_asof).total_seconds() / 60.0, 1)
            if t_buy is not None and t_asof is not None else None)
    return {"observed_at": observed, "as_of": as_of,
            "eventTimeOk": not flags, "eventTimeFlags": flags,
            "minsToBuyEnd": mins,
            "isPreCutoff": (mins > 0) if mins is not None else None}

def append_snapshots(data):
    """把竞彩在售场次快照追加到 snapshots.jsonl。失败不拖垮面板。"""
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        if (os.path.exists(SNAPSHOT_FILE)
                and os.path.getsize(SNAPSHOT_FILE) > SNAPSHOT_MAX_BYTES):
            os.replace(SNAPSHOT_FILE, SNAPSHOT_FILE + "." + now_bj().strftime("%Y%m%d%H%M%S"))
        rows = []
        for m in data.get("matches", []):
            if not m.get("isJc"):
                continue
            rows.append({
                "fetchedAt": data.get("fetchedAt"),
                "fetchedTs": data.get("fetchedTs"),
                "id": m.get("id"), "jcCode": m.get("jcCode"),
                "league": m.get("league"), "home": m.get("home"),
                "away": m.get("away"), "kickoff": m.get("kickoff"),
                "buyEndTime": m.get("buyEndTime"),
                "handicap": m.get("handicap"),
                "odds": m.get("odds"), "handicapOdds": m.get("handicapOdds"),
                "scoreOdds": m.get("scoreOdds"), "goalOdds": m.get("goalOdds"),
                "halfOdds": m.get("halfOdds"),
                "refOdds": m.get("refOdds"),
                "sourceAgree": m.get("sourceAgree"),
                "probs": m.get("probs"), "refProbs": m.get("refProbs"),
                "payoutRate": m.get("payoutRate"),
                "rating": m.get("rating"), "confidence": m.get("confidence"),
                "pick": m.get("pick"),
                "modelProbs": m.get("modelProbs"), "modelProbsRaw": m.get("modelProbsRaw"),
                "modelProbsV3": m.get("modelProbsV3"),
                "modelEdge": m.get("modelEdge"), "drawGuard": _draw_guard(m),
                "gapPp": m.get("gapPp"), "uncertainty": m.get("uncertainty"),
                "drawRank": m.get("drawRank"), "modelVersion": m.get("modelVersion"),
                "modelProbsV4": m.get("modelProbsV4"), "modelProbsV4Version": m.get("modelProbsV4Version"),
                "state": m.get("state"),
                "homeScore": m.get("homeScore"), "awayScore": m.get("awayScore"),
                **_event_time_fields(data, m),
            })
        if rows:
            with open(SNAPSHOT_FILE, "a", encoding="utf-8") as f:
                for row in rows:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
            for row in rows:      # 首次快照概率供后续 move 计算
                if row["id"] not in FIRST_PROBS and len(row["probs"] or {}) == 3:
                    FIRST_PROBS[row["id"]] = row["probs"]
        return len(rows)
    except Exception:
        return 0


# ---------------------------------------------------------------- 公开信号（影子）
# SP 为主信号；以下公开信号只作辅助特征影子记录/回测验证，
# 不改推荐评级与账本。抓不到如实记 None/暂无，绝不编造。
_GEO_CACHE, _WX_CACHE, _SUM_CACHE, _STAND_CACHE = {}, {}, {}, {}
_NEWS_CACHE = {"ts": 0, "articles": []}
_DENSITY_CACHE = {"day": "", "counts": {}}
_SIGNAL_FIRST = {}
_GEO_BUDGET = {"n": 0}

def _get_json(url, timeout=8):
    return json.loads(fetch_bytes(url, timeout=timeout).decode("utf-8", "ignore"))

def _geocode(place):
    place = (place or "").strip()
    if not place:
        return None
    if place in _GEO_CACHE:
        return _GEO_CACHE[place]
    if _GEO_BUDGET["n"] >= 40:
        return None
    _GEO_BUDGET["n"] += 1
    try:
        import urllib.parse as _up
        d = _get_json("https://geocoding-api.open-meteo.com/v1/search?count=1&language=en&name=" + _up.quote(place))
        r = (d.get("results") or [None])[0]
        v = (r["latitude"], r["longitude"]) if r else None
    except Exception:
        v = None
    _GEO_CACHE[place] = v
    return v

def _weather(city, country, kickoff):
    key = (city or "") + "|" + (country or "")
    if not city:
        return None
    hit = _WX_CACHE.get(key)
    if hit and time.time() - hit[0] < 3600:
        hourly = hit[1]
    else:
        geo = _geocode(city + (", " + country if country else ""))
        if not geo:
            return None
        try:
            d = _get_json("https://api.open-meteo.com/v1/forecast?latitude=%s&longitude=%s"
                          "&hourly=temperature_2m,precipitation_probability,wind_speed_10m"
                          "&timezone=Asia%%2FShanghai&forecast_days=6" % geo)
            hourly = d.get("hourly") or {}
        except Exception:
            return None
        _WX_CACHE[key] = (time.time(), hourly)
    times = hourly.get("time") or []
    if not times:
        return None
    target = (kickoff or "")[:13].replace(" ", "T") + ":00"
    idx = min(range(len(times)), key=lambda i: abs(
        (datetime.fromisoformat(times[i]) - datetime.fromisoformat(target)).total_seconds())
        ) if target else 0
    def at(k):
        arr = hourly.get(k) or []
        return arr[idx] if idx < len(arr) else None
    return {"city": city, "tempC": at("temperature_2m"),
            "precipProb": at("precipitation_probability"),
            "windKmh": at("wind_speed_10m"), "source": "Open-Meteo公开天气"}

def _distance_km(m):
    a = _geocode((m.get("venueCity") or "") + (", " + m["venueCountry"] if m.get("venueCountry") else ""))
    b = _geocode(m.get("awayLoc") or "")
    if not a or not b:
        return None
    r = 6371.0
    p1, p2 = math.radians(a[0]), math.radians(b[0])
    dp, dl = math.radians(b[0]-a[0]), math.radians(b[1]-a[1])
    h = math.sin(dp/2)**2 + math.cos(p1)*math.cos(p2)*math.sin(dl/2)**2
    return round(2 * r * math.asin(math.sqrt(h)))

def _density_counts():
    today = now_bj().date().isoformat()
    if _DENSITY_CACHE["day"] == today and _DENSITY_CACHE["counts"]:
        return _DENSITY_CACHE["counts"]
    counts = {}
    def one(delta):
        d = (now_bj().date() + timedelta(days=delta)).strftime("%Y%m%d")
        try:
            return parse_espn(_get_json(URL_ESPN.format(d=d), timeout=10))
        except Exception:
            return []
    try:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=7) as ex:
            for evs in ex.map(one, range(-14, 0)):
                for ev in evs:
                    for nm in (ev.get("homeEn"), ev.get("awayEn")):
                        if nm:
                            counts[nm] = counts.get(nm, 0) + 1
    except Exception:
        pass
    if counts:
        _DENSITY_CACHE.update(day=today, counts=counts)
    return counts

_POS = ("win", "victory", "boost", "return", "fit", "sign", "deal", "star", "hero", "triumph", "thrash")
_NEG = ("injur", "out", "miss", "doubt", "suspend", "ban", "loss", "defeat", "crisis", "sack", "blow", "ruled")
def _sentiment(text):
    t = (text or "").lower()
    return sum(w in t for w in _POS) - sum(w in t for w in _NEG)

def _news_articles():
    if time.time() - _NEWS_CACHE["ts"] < 1800 and _NEWS_CACHE["articles"]:
        return _NEWS_CACHE["articles"]
    try:
        d = _get_json("https://site.api.espn.com/apis/site/v2/sports/soccer/all/news?limit=50")
        arts = [{"headline": a.get("headline") or "", "desc": a.get("description") or ""}
                for a in d.get("articles", []) or []]
    except Exception:
        arts = []
    if arts:
        _NEWS_CACHE.update(ts=time.time(), articles=arts)
    return _NEWS_CACHE["articles"]

def _summary_signal(espn_id):
    hit = _SUM_CACHE.get(str(espn_id))
    if hit and time.time() - hit[0] < 600:
        return hit[1]
    out = {"lineupHome": None, "lineupAway": None, "injHome": None,
           "injAway": None, "referee": None, "injNamesHome": [],
           "injNamesAway": [], "formationHome": None, "formationAway": None, "starterNamesHome": [], "starterNamesAway": [], "venue": None, "attendance": None, "teamStats": None}
    try:
        d = _get_json("https://site.api.espn.com/apis/site/v2/sports/soccer/all/summary?event=%s" % espn_id)
        for r in d.get("rosters", []) or []:
            roster = r.get("roster") or []
            starters = sum(1 for x in roster if x.get("starter"))
            key = "lineupHome" if r.get("homeAway") == "home" else "lineupAway"
            out[key] = starters or (len(roster) or None)
            out["formationHome" if r.get("homeAway") == "home" else "formationAway"] = r.get("formation")
            snames = []
            for x in roster:
                if x.get("starter"):
                    ath = x.get("athlete") or {}
                    nm = ath.get("displayName") or ath.get("shortName")
                    pos = (x.get("position") or {}).get("abbreviation") or (ath.get("position") or {}).get("abbreviation")
                    if nm:
                        snames.append(str(nm) + ("/" + str(pos) if pos else ""))
            out["starterNamesHome" if r.get("homeAway") == "home" else "starterNamesAway"] = snames[:11]
        inj = d.get("injuries")
        if isinstance(inj, list) and inj:
            for side in inj:
                items = side.get("injuries") or []
                out["injHome" if side.get("homeAway") == "home" else "injAway"] = len(items)
                names = []
                for it in items[:6]:
                    ath = it.get("athlete") or {}
                    nm = ath.get("displayName") or ath.get("shortName")
                    st = (it.get("status") or {}).get("type") or it.get("status")
                    if nm:
                        names.append(str(nm) + ("/" + str(st) if st else ""))
                out["injNamesHome" if side.get("homeAway") == "home" else "injNamesAway"] = names
        officials = ((d.get("gameInfo") or {}).get("officials") or [])
        names = [o.get("displayName") or (o.get("official") or {}).get("displayName")
                 for o in officials if isinstance(o, dict)]
        names = [n for n in names if n]
        out["referee"] = names[0] if names else None
        gi = d.get("gameInfo") or {}
        ven = gi.get("venue") or {}
        out["venue"] = ven.get("fullName") or ven.get("shortName")
        out["attendance"] = gi.get("attendance")
        bs = (d.get("boxscore") or {}).get("teams") or []
        stats = {}
        for t in bs:
            side = t.get("homeAway") or "?"
            stats[side] = {x.get("name"): x.get("displayValue") for x in (t.get("statistics") or []) if x.get("name")}
        out["teamStats"] = stats or None  # 射门/射正/控球等，预期进球代理
    except Exception:
        pass
    _SUM_CACHE[str(espn_id)] = (time.time(), out)
    return out

_CUP_LEAGUE = {"法国杯": "fra.1", "国王杯": "esp.1", "意大利杯": "ita.1",
               "德国杯": "ger.1", "英联杯": "eng.1", "足总杯": "eng.1",
               "荷兰杯": "ned.1", "葡萄牙杯": "por.1", "苏格兰杯": "sco.1",
               "德乙": "ger.2", "荷乙": "ned.2", "英冠": "eng.2",
               "美职足": "usa.1", "美职联": "usa.1", "法乙": "fra.2",
               "西乙": "esp.2", "意乙": "ita.2", "澳超": "aus.1",
               "日职": "jpn.1", "韩职": "kor.1", "葡超": "por.1",
               "比甲": "bel.1", "土超": "tur.1", "苏超": "sco.1"}

def _standings(code):
    hit = _STAND_CACHE.get(code)
    if hit and time.time() - hit[0] < 3600:
        return hit[1]
    out = {}
    try:
        d = _get_json("https://site.api.espn.com/apis/v2/sports/soccer/%s/standings" % code)
        for child in d.get("children") or []:
            for e in ((child.get("standings") or {}).get("entries") or []):
                team = e.get("team") or {}
                stats = {x.get("name"): x.get("value") for x in e.get("stats") or []}
                rec = None
                if stats.get("wins") is not None:
                    rec = "%d-%d-%d" % (stats.get("wins") or 0, stats.get("ties") or 0, stats.get("losses") or 0)
                rank = stats.get("rank")
                for nm in (team.get("displayName"), team.get("name"), team.get("location")):
                    if nm:
                        out[str(nm).lower()] = (int(rank) if rank else None, rec)
    except Exception:
        pass
    _STAND_CACHE[code] = (time.time(), out)
    return out

def fill_cup_standings(matches):
    """杯赛无联赛排名时，按所属联赛积分榜补排名/赛季战绩（后台+面板近况）。"""
    for m in matches:
        code = _CUP_LEAGUE.get(m.get("league") or "")
        if not code:
            continue
        table = _standings(code)
        if not table:
            continue
        for side in ("home", "away"):
            if m.get(side + "Rank") and m.get(side + "Record"):
                continue
            _zh2en = {"纽伦堡": "nurnberg", "奥斯纳": "osnabruck", "格拉夫": "de graafschap",
                      "赫拉克勒": "heracles almelo", "西布罗姆": "west bromwich albion",
                      "谢菲联": "sheffield united", "温哥华": "vancouver whitecaps",
                      "新英格兰": "new england revolution"}
            nm = str(m.get(side + "En") or _zh2en.get(m.get(side) or "") or "").lower()
            hit = table.get(nm)
            if not hit:
                for k, v in table.items():
                    if nm and (nm in k or k in nm):
                        hit = v
                        break
            if hit:
                if not m.get(side + "Rank"):
                    m[side + "Rank"] = hit[0]
                if not m.get(side + "Record"):
                    m[side + "Record"] = hit[1]


_COMBO_STATS = None
def _tongjiang_combo(m):
    """同奖派影子特征：让球赔率组合在3898场历史中的赛果分布，后台记录不展示。"""
    global _COMBO_STATS
    if _COMBO_STATS is None:
        try:
            with open(os.path.join(DATA_DIR, "combo_stats.json"), encoding="utf-8") as f:
                _COMBO_STATS = json.load(f)
        except Exception:
            _COMBO_STATS = {}
    ho = m.get("handicapOdds") or {}
    try:
        key = "%d+%d" % (round(float(ho["home"]) * 100), round(float(ho["away"]) * 100))
    except Exception:
        return None
    st = _COMBO_STATS.get(key)
    return {"combo": key, "history": st, "note": "同奖组合历史分布，影子验证中"} if st else {"combo": key, "history": None}



# --- 外盘错位硬源（2026-12-19 新接）：football-data.co.uk fixtures.csv ---
# 免费公开、无需注册：未来赛程的 Bet365/市场平均/最高赔率、亚盘线与大小球。
# 只进后台影子记录（signals.extOdds），不改主推/星级/账本、不在面板展示；
# 用来影子验证“竞彩SP vs 外盘共识错位”是否有增量。抓不到如实记 None。
_FD_CACHE = {"ts": 0, "rows": []}
_FD_ALIAS = {
    "man city": "manchester city", "man united": "manchester united",
    "nottm forest": "nottingham forest", "ath madrid": "atletico madrid",
    "ath bilbao": "athletic club", "mgladbach": "borussia monchengladbach",
    "ein frankfurt": "eintracht frankfurt", "fc koln": "cologne", "koln": "cologne",
    "vallecano": "rayo vallecano", "milan": "ac milan", "inter": "inter milan",
    "psv eindhoven": "psv", "for sittard": "fortuna sittard",
    "az alkmaar": "az", "excelsior": "excelsior rotterdam",
    "nijmegen": "nec nijmegen", "den haag": "ado den haag",
    "west ham": "west ham united", "newcastle": "newcastle united",
    "leeds": "leeds united", "birmingham": "birmingham city",
    "tottenham": "tottenham hotspur", "wolves": "wolverhampton wanderers",
    "sheffield weds": "sheffield wednesday", "west brom": "west bromwich albion",
    "qpr": "queens park rangers", "dortmund": "borussia dortmund",
    "leverkusen": "bayer leverkusen", "bayern munich": "bayern munchen",
    "hamburg": "hamburger sv", "porto": "fc porto", "sporting": "sporting cp",
    "santander": "racing santander", "betis": "real betis",
    "sociedad": "real sociedad", "espanol": "espanyol",
    "la coruna": "deportivo la coruna", "sp gijon": "sporting gijon",
    "athletic club": "athletic club", "atletico madrid": "atletico madrid",
    # 2026-12-30 Gemini复核补高频联赛ESPN队名（值须为归一后club名）
    "celta vigo": "celta", "deportivo": "coruna",
    "pec zwolle": "zwolle", "vitoria guimaraes": "guimaraes",
    "celta fortuna": "celta b", "real oviedo": "oviedo",
    "real sociedad ii": "sociedad b", "1 nurnberg": "nurnberg",
    "dynamo dresden": "dresden", "karlsruher": "karlsruhe",
    "tsv eintracht braunschweig": "braunschweig",
}
_FD_ZH = {  # ESPN 英文名缺失的竞彩场次，用中文队名兜底匹配
    "美因茨": "mainz", "科隆": "cologne", "埃沃斯堡": "elversberg",
    "汉堡": "hamburger sv", "SBV精英": "excelsior rotterdam",
    "阿尔克马": "az", "AC米兰": "ac milan", "科莫": "como",
    "奈梅亨": "nec nijmegen", "海牙": "ado den haag",
    "巴列卡诺": "rayo vallecano", "马拉加": "malaga",
    "柏林联合": "union berlin", "霍芬海姆": "hoffenheim",
    "纽伦堡": "nurnberg", "奥斯纳": "osnabruck",
    "格拉夫": "de graafschap", "赫拉克勒": "heracles",
    "西布罗姆": "west bromwich albion", "谢菲联": "sheffield united",
    "里斯本": "sporting cp", "埃斯托里": "estoril", "布拉加": "braga",
    "维塞乌": "academico viseu", "国际米兰": "inter milan", "拉齐奥": "lazio",
}

def _fd_norm(name):
    import unicodedata as _ud
    t = _ud.normalize("NFKD", str(name or "")).encode("ascii", "ignore").decode().lower()
    t = t.replace("'", "").replace(".", " ").replace("-", " ")
    t = re.sub(r"\b(fc|afc|cf|sc|as|ac|rc|cd|ud|sd|ss|us|vfb|vfl|tsg|bsc|sv|fk|sk|de|la|el)\b", " ", t)
    t = re.sub(r"\s+", " ", t).strip()
    return _FD_ALIAS.get(t, t)

# Football-Data 公平使用：自动下载全站合计滚动7天最多2次（2026-12-23整改）。
# 预算持久化到 data/，重启/并发/失败重试都计数；xG 16联赛自动批量下载已关闭。
_FD_BUDGET_FILE = os.path.join(DATA_DIR, "fd_download_budget.json")
_FD_FIXTURES_CACHE = os.path.join(DATA_DIR, "fd_fixtures_cache.json")
_FD_LOCK = threading.Lock()
_FD_MAX_PER_7D = 2

def _fd_reserve_download():
    """预留一次下载额度（失败也计数）。返回 True 才允许发起请求。

    fail-closed（2026-12-23-fdlimit2）：只有预算文件不存在（首次初始化）
    才从零计数；文件存在但损坏/不可读/字段或时间戳非法时暂停下载并告警，
    绝不把次数重置为零（旧版 except 后 attempts=[] 会在文件损坏时放行超限下载）。
    调用方据此走旧缓存。损坏文件不覆写，保留现场待人工核查。

    并发结论：线上为 systemd 单实例，线程锁 + 原子替换本已足够；另加
    标准库 fcntl 文件锁防手动双开/第二实例跨进程竞态，无新依赖，
    拿不到锁同样 fail-closed 暂停下载。
    """
    with _FD_LOCK:
        now = time.time()
        lock_f = None
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            lock_f = open(_FD_BUDGET_FILE + ".lock", "a+")
            import fcntl as _fcntl
            _fcntl.flock(lock_f.fileno(), _fcntl.LOCK_EX)
        except Exception as e:
            print("[天机] Football-Data 下载预算锁获取失败，已暂停自动下载（保留旧缓存）: %r" % (e,), flush=True)
            if lock_f is not None:
                try:
                    lock_f.close()
                except Exception:
                    pass
            return False
        try:
            try:
                with open(_FD_BUDGET_FILE, encoding="utf-8") as f:
                    saved = json.load(f)
            except FileNotFoundError:
                attempts = []  # 首次初始化：无历史记录，允许从零计数
            except Exception as e:
                print("[天机] Football-Data 下载预算文件损坏或不可读，已暂停自动下载（保留旧缓存）: %r" % (e,), flush=True)
                return False
            else:
                raw = saved.get("attempts") if isinstance(saved, dict) else None
                # 字段缺失/类型错误/元素非有限数值/时间戳非法（含明显未来）一律视为损坏
                if (not isinstance(raw, list)
                        or any(isinstance(t, bool) or not isinstance(t, (int, float))
                               or not math.isfinite(t) or t <= 0 or t > now + 300
                               for t in raw)):
                    print("[天机] Football-Data 下载预算记录字段非法，已暂停自动下载（保留旧缓存）", flush=True)
                    return False
                attempts = [float(t) for t in raw]
            attempts = [t for t in attempts if now - t < 7 * 86400]
            if len(attempts) >= _FD_MAX_PER_7D:
                return False
            attempts.append(now)
            try:
                tmp = _FD_BUDGET_FILE + ".new"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump({"attempts": attempts}, f)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp, _FD_BUDGET_FILE)
            except Exception as e:
                print("[天机] Football-Data 下载预算落盘失败，已暂停自动下载（保留旧缓存）: %r" % (e,), flush=True)
                return False  # 预算落盘失败就不下载，宁可缺数据不超限
            return True
        finally:
            try:
                import fcntl as _fcntl
                _fcntl.flock(lock_f.fileno(), _fcntl.LOCK_UN)
            except Exception:
                pass
            lock_f.close()

def _fd_rows():
    # 内存缓存3天内直接用；过期先读持久缓存，再看预算决定是否下载
    if time.time() - _FD_CACHE["ts"] < 3 * 86400 and _FD_CACHE["rows"]:
        return _FD_CACHE["rows"]
    if not _FD_CACHE["rows"]:
        try:
            with open(_FD_FIXTURES_CACHE, encoding="utf-8") as f:
                saved = json.load(f)
            if saved.get("rows"):
                _FD_CACHE.update(ts=float(saved.get("ts") or 0), rows=saved["rows"])
                if time.time() - _FD_CACHE["ts"] < 3 * 86400:
                    return _FD_CACHE["rows"]
        except Exception:
            pass
    if not _fd_reserve_download():
        return _FD_CACHE["rows"]  # 预算用完：用旧缓存并在 extOdds 标 dataAsOf，不冒充实时
    rows = []
    try:
        import csv as _csv, io as _io
        text = fetch_bytes("https://www.football-data.co.uk/fixtures.csv", timeout=15).decode("utf-8-sig", "ignore")
        for r in _csv.DictReader(_io.StringIO(text)):
            if r.get("HomeTeam") and r.get("AwayTeam"):
                rows.append(r)
    except Exception:
        rows = []
    if rows:
        _FD_CACHE.update(ts=time.time(), rows=rows)
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            tmp = _FD_FIXTURES_CACHE + ".new"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"ts": _FD_CACHE["ts"], "rows": rows}, f)
            os.replace(tmp, _FD_FIXTURES_CACHE)
        except Exception:
            pass
    return _FD_CACHE["rows"]

def _fd_odds(m):
    rows = _fd_rows()
    if not rows:
        return None
    home = _fd_norm(m.get("homeEn") or _FD_ZH.get(m.get("home") or "") or CN2EN.get(m.get("home") or ""))
    away = _fd_norm(m.get("awayEn") or _FD_ZH.get(m.get("away") or "") or CN2EN.get(m.get("away") or ""))
    if not home or not away:
        return None
    def _match(a, b):
        return a and b and (a == b or a in b or b in a)
    kick = str(m.get("kickoff") or "")[:10]
    best = None
    for r in rows:
        if _match(_fd_norm(r["HomeTeam"]), home) and _match(_fd_norm(r["AwayTeam"]), away):
            try:
                dd, mm, yy = str(r.get("Date") or "").split("/")
                if len(yy) == 2:
                    yy = "20" + yy  # football-data 日期常为 DD/MM/YY 两位年份
                rdate = "%s-%s-%s" % (yy, mm, dd)
            except Exception:
                rdate = ""
            # 欧洲日期与北京时间开赛可差1天，容忍±2天；超出视为别的轮次不猜
            try:
                gap = abs((datetime.fromisoformat(rdate) - datetime.fromisoformat(kick)).days) if kick and rdate else 9
            except Exception:
                gap = 9
            if gap <= 2 and (best is None or gap < best[0]):
                best = (gap, r)
    if not best:
        return None
    r = best[1]
    def _o(*keys):
        out = {}
        for k, key in zip(("home", "draw", "away"), keys):
            try:
                v = float(r[key])
            except Exception:
                return None
            if not v > 1.0:
                return None
            out[k] = v
        return out
    avg = _o("AvgH", "AvgD", "AvgA")
    ext_probs = None
    if avg:
        _ep, _ = devig(avg)  # 复用统一去水（截断+归一化），避免极端冷门负概率
        ext_probs = {k: round(v, 4) for k, v in _ep.items()} or None
    probs = m.get("probs") or {}
    diff = None
    if ext_probs and len(probs) == 3:
        diff = {k: round((probs[k] - ext_probs[k]) * 100, 2) for k in ext_probs}
    def _f(key):
        try:
            return float(r[key])
        except Exception:
            return None
    return {"div": r.get("Div"), "date": r.get("Date"),
            "homeTeam": r.get("HomeTeam"), "awayTeam": r.get("AwayTeam"),
            "bet365": _o("B365H", "B365D", "B365A"), "avg": avg,
            "max": _o("MaxH", "MaxD", "MaxA"),
            "extProbs": ext_probs, "jcMinusExtPp": diff,
            "ahLine": _f("AHh"), "ahAvgHome": _f("AvgAHH"), "ahAvgAway": _f("AvgAHA"),
            "ou25AvgOver": _f("Avg>2.5"), "ou25AvgUnder": _f("Avg<2.5"),
            "referee": (r.get("Referee") or None),
            "dataAsOf": (datetime.fromtimestamp(_FD_CACHE["ts"], BJ).isoformat() if _FD_CACHE.get("ts") else None),
            "source": "football-data.co.uk fixtures.csv 外盘共识（影子，每周至多下载2次）"}

# --- 滚动xG硬源（2026-12-20 新接）：football-data.co.uk 本赛季逐场CSV ---
# 免费公开、无需注册：16个联赛逐场 HxG/AxG 真预期进球、射门/射正、裁判与牌。
# 只进后台影子记录（signals.xgForm），不改主推/星级/账本、不在面板展示；
# 用来影子验证“近5场/赛季滚动xG攻防”对胜负判断是否有增量。抓不到如实记 None。
_XG_CACHE = {"ts": 0, "teams": {}, "referees": {}}
_XG_DIVS = ("E0", "E1", "SP1", "SP2", "I1", "I2", "D1", "D2",
            "F1", "F2", "N1", "P1", "B1", "T1", "G1", "SC0")

def _xg_season_code():
    d = now_bj().date()
    y = d.year if d.month >= 8 else d.year - 1
    return "%02d%02d" % (y % 100, (y + 1) % 100)

def _xg_tables():
    # 2026-12-23 整改：16联赛CSV自动批量下载暂停（Football-Data 每周两次上限）。
    # 恢复须改人工导入或获准数据源；在此之前 xgForm 如实记 None，不编造。
    return {}, {}

def _xg_team(teams, en_name, zh_name):
    key = _fd_norm(en_name or _FD_ZH.get(zh_name or ""))
    if not key:
        return None
    hit = teams.get(key)
    if hit is None:
        cand = [k for k in teams if key in k or k in key]
        hit = teams[cand[0]] if len(cand) == 1 else None
    if not hit or len(hit) < 3:
        return None
    def _avg(seq, field):
        vals = [x[field] for x in seq if x.get(field) is not None]
        return round(sum(vals) / len(vals), 3) if vals else None
    last5 = hit[-5:]
    return {"name": hit[-1]["name"], "div": hit[-1]["div"], "games": len(hit),
            "lastDate": hit[-1]["date"],
            "xgfSeason": _avg(hit, "xgf"), "xgaSeason": _avg(hit, "xga"),
            "xgfLast5": _avg(last5, "xgf"), "xgaLast5": _avg(last5, "xga"),
            "gfLast5": _avg(last5, "gf"), "gaLast5": _avg(last5, "ga"),
            "shotsLast5": _avg(last5, "shots"), "sotLast5": _avg(last5, "sot")}

def _xg_form(m, referee_name=None):
    teams, referees = _xg_tables()
    if not teams:
        return None
    home = _xg_team(teams, m.get("homeEn"), m.get("home"))
    away = _xg_team(teams, m.get("awayEn"), m.get("away"))
    if not home and not away:
        return None
    ref_stats = None
    if referee_name:
        seq = referees.get(str(referee_name).strip().lower())
        if seq:
            ref_stats = {"name": referee_name, "games": len(seq),
                         "yellowPerMatch": round(sum(x["yellow"] for x in seq) / len(seq), 2),
                         "redPerMatch": round(sum(x["red"] for x in seq) / len(seq), 3),
                         "foulsPerMatch": round(sum(x["fouls"] for x in seq) / len(seq), 1)}
    edge = exp_home = exp_away = None
    if home and away and None not in (home.get("xgfLast5"), away.get("xgaLast5"),
                                      away.get("xgfLast5"), home.get("xgaLast5")):
        # 预期进球：主队进攻xG与客队防守xGA取平均，反之亦然（影子特征，缺xG时为None）
        exp_home = round((home["xgfLast5"] + away["xgaLast5"]) / 2, 3)
        exp_away = round((away["xgfLast5"] + home["xgaLast5"]) / 2, 3)
        edge = round(exp_home - exp_away, 3)
    return {"home": home, "away": away, "xgEdgeLast5": edge,
            "expHomeXgLast5": exp_home, "expAwayXgLast5": exp_away,
            "refereeStats": ref_stats,
            "source": "football-data.co.uk 本赛季逐场xG/射门/裁判CSV 滚动（影子）"}

# --- 交易所盘口硬源（2026-12-21 新接）：Smarkets 公开 API ---
# 免费公开、无需注册/绑卡：全场胜平负交易所最优买/卖价、中间价与挂单量。
# 与博彩公司平均赔率（extOdds）不同源，影子验证“竞彩SP vs 交易所中间价错位”
# 及盘口流动性/价差是否有增量；只进后台 signals.exchangeOdds，不改主推/星级/账本、
# 不在面板展示。抓不到/匹配不上如实记 None，不猜。
_SM_CACHE = {"ts": 0, "events": [], "markets": {}}
_SM_ALIAS = {"athletic bilbao": "athletic club", "central coast": "central coast mariners",
             "sporting": "sporting cp", "porto": "fc porto"}

def _sm_norm(name):
    t = _fd_norm(name)
    return _SM_ALIAS.get(t, t)

def _sm_get(path):
    return json.loads(fetch_bytes("https://api.smarkets.com/v3" + path, timeout=12).decode("utf-8", "ignore"))

def _sm_events():
    if time.time() - _SM_CACHE["ts"] < 3 * 3600 and _SM_CACHE["events"]:
        return _SM_CACHE["events"]
    start = (datetime.now(timezone.utc) - timedelta(hours=12)).strftime("%Y-%m-%dT%H:%M:%SZ")
    end = (datetime.now(timezone.utc) + timedelta(days=5)).strftime("%Y-%m-%dT%H:%M:%SZ")
    path = ("/events/?state=upcoming&type=football_match"
            "&start_datetime_min=%s&start_datetime_max=%s&limit=50" % (start, end))
    events = []
    try:
        for _ in range(16):  # 每页50场，封顶800场防失控
            data = _sm_get(path)
            for e in data.get("events") or []:
                name = str(e.get("name") or "")
                if " vs " not in name:
                    continue
                home, away = name.split(" vs ", 1)
                try:
                    kick_bj = (datetime.strptime(str(e.get("start_datetime"))[:19], "%Y-%m-%dT%H:%M:%S")
                               + timedelta(hours=8))
                except Exception:
                    continue
                events.append({"id": str(e.get("id")), "name": name,
                               "home": _sm_norm(home), "away": _sm_norm(away),
                               "kickBj": kick_bj, "startUtc": e.get("start_datetime")})
            nxt = (data.get("pagination") or {}).get("next_page")
            if not nxt:
                break
            path = "/events/" + nxt
    except Exception:
        events = []
    if events:
        if len(_SM_CACHE["markets"]) > 2000:  # 长跑清理完场事件缓存防内存膨胀
            _SM_CACHE["markets"] = {}
        _SM_CACHE.update(ts=time.time(), events=events)
    return _SM_CACHE["events"]

def _sm_prefetch(matches):
    """批量匹配交易所盘口，返回 {matches下标: exchangeOdds}；失败返回空。"""
    try:
        events = _sm_events()
        if not events:
            return {}
        # 竞彩全覆盖优先，参考盘按开赛先后补到80场封顶（防首刷请求过重）
        order = sorted(range(len(matches)),
                       key=lambda i: (0 if matches[i].get("isJc") else 1,
                                      matches[i].get("kickoff") or ""))
        picked = {}
        for i in order:
            if len(picked) >= 80 and not matches[i].get("isJc"):
                continue
            m = matches[i]
            if m.get("state") not in (None, "pre"):
                continue
            home = _sm_norm(m.get("homeEn") or _FD_ZH.get(m.get("home") or "") or CN2EN.get(m.get("home") or ""))
            away = _sm_norm(m.get("awayEn") or _FD_ZH.get(m.get("away") or "") or CN2EN.get(m.get("away") or ""))
            if not home or not away:
                continue
            try:
                kick = datetime.strptime(str(m.get("kickoff"))[:16], "%Y-%m-%d %H:%M")
            except Exception:
                continue
            best = None
            for e in events:
                def _match(a, b):
                    return a and b and (a == b or a in b or b in a)
                if not (_match(e["home"], home) and _match(e["away"], away)):
                    continue
                gap_h = abs((e["kickBj"] - kick).total_seconds()) / 3600.0
                if gap_h <= 3 and (best is None or gap_h < best[0]):
                    best = (gap_h, e)
            if best:
                picked[i] = best[1]
        if not picked:
            return {}
        # 市场/合约映射进程内缓存，只为新事件批量抓（markets响应大，每批10个事件）
        missing = [e["id"] for e in picked.values() if e["id"] not in _SM_CACHE["markets"]]
        for s in range(0, len(missing), 10):
            chunk = missing[s:s + 10]
            data = _sm_get("/events/%s/markets/" % ",".join(chunk))
            for mk in data.get("markets") or []:
                if mk.get("slug") == "winner":
                    _SM_CACHE["markets"][str(mk.get("event_id"))] = {"marketId": str(mk.get("id"))}
        need_contracts = [v["marketId"] for v in _SM_CACHE["markets"].values()
                          if "contracts" not in v]
        market_to_event = {v["marketId"]: k for k, v in _SM_CACHE["markets"].items()}
        for s in range(0, len(need_contracts), 50):
            chunk = need_contracts[s:s + 50]
            data = _sm_get("/markets/%s/contracts/" % ",".join(chunk))
            for c in data.get("contracts") or []:
                ev = market_to_event.get(str(c.get("market_id")))
                if ev and c.get("slug") in ("home", "draw", "away"):
                    _SM_CACHE["markets"][ev].setdefault("contracts", {})[c["slug"]] = str(c.get("id"))
        market_ids = []
        for e in picked.values():
            mk = _SM_CACHE["markets"].get(e["id"]) or {}
            if len(mk.get("contracts") or {}) == 3:
                market_ids.append(mk["marketId"])
        quotes = {}
        for s in range(0, len(set(market_ids)), 50):
            chunk = list(dict.fromkeys(market_ids))[s:s + 50]
            quotes.update(_sm_get("/markets/%s/quotes/" % ",".join(chunk)) or {})
        out = {}
        for i, e in picked.items():
            mk = _SM_CACHE["markets"].get(e["id"]) or {}
            contracts = mk.get("contracts") or {}
            if len(contracts) != 3:
                continue
            bid, offer, qty = {}, {}, {}
            ok = True
            for k in ("home", "draw", "away"):
                q = quotes.get(contracts[k]) or {}
                bids, offers = q.get("bids") or [], q.get("offers") or []
                if not bids or not offers:
                    ok = False
                    break
                # price 单位为百分之一百分点：4630 = 46.30% 隐含概率
                bid[k] = round(bids[0]["price"] / 10000.0, 4)
                offer[k] = round(offers[0]["price"] / 10000.0, 4)
                qty[k] = {"bidQty": bids[0].get("quantity"), "offerQty": offers[0].get("quantity")}
            if not ok:
                continue
            mid_raw = {k: (bid[k] + offer[k]) / 2.0 for k in bid}
            total = sum(mid_raw.values())
            if not total:
                continue
            mid = {k: round(v / total, 4) for k, v in mid_raw.items()}
            probs = matches[i].get("probs") or {}
            diff = ({k: round((probs[k] - mid[k]) * 100, 2) for k in mid}
                    if matches[i].get("isJc") and len(probs) == 3 else None)
            out[i] = {"eventId": e["id"], "eventName": e["name"], "startUtc": e["startUtc"],
                      "marketId": mk.get("marketId"), "midProbs": mid,
                      "bidProbs": bid, "offerProbs": offer,
                      "spreadPp": {k: round((offer[k] - bid[k]) * 100, 2) for k in bid},
                      "bestQty": qty, "jcMinusExchPp": diff,
                      "source": "Smarkets交易所全场胜平负中间价（影子）"}
        return out
    except Exception:
        return {}

# --- 尖锐盘硬源（2026-12-22 新接）：Pinnacle 公开 guest API ---
# 免费公开、无需注册/绑卡：尖锐庄胜平负/亚盘/大小球主线与最高限额（限额越高盘越尖）。
# 与外盘平均（extOdds）、交易所中间价（exchangeOdds）不同源，影子验证
# “竞彩SP vs 尖锐盘去水概率错位”是否有增量；只进后台 signals.pinOdds，
# 不改主推/星级/账本、不在面板展示。抓不到/匹配不上如实记 None，不猜。
_PIN_CACHE = {"ts": 0, "events": []}
_PIN_ALIAS = {"internazionale": "inter milan", "sporting lisbon": "sporting cp",
              "wolverhampton": "wolverhampton wanderers",
              "brighton": "brighton hove albion",
              "athletic bilbao": "athletic club", "central coast": "central coast mariners"}

def _pin_norm(name):
    t = _sm_norm(name)
    return _PIN_ALIAS.get(t, t)

def _pin_events():
    if time.time() - _PIN_CACHE["ts"] < 3 * 3600 and _PIN_CACHE["events"]:
        return _PIN_CACHE["events"]
    events = []
    try:
        data = json.loads(fetch_bytes(
            "https://guest.api.arcadia.pinnacle.com/0.1/sports/29/matchups?withSpecials=false",
            timeout=20).decode("utf-8", "ignore"))
        for e in data or []:
            if e.get("parentId") or e.get("isLive"):
                continue
            parts = {x.get("alignment"): x.get("name") for x in e.get("participants") or []}
            home, away = parts.get("home"), parts.get("away")
            if not home or not away:
                continue
            low = (home + " " + away).lower()
            if any(k in low for k in ("(corners)", " u23", " ii", " women", "(women)")):
                continue
            try:
                kick_bj = (datetime.strptime(str(e.get("startTime"))[:19], "%Y-%m-%dT%H:%M:%S")
                           + timedelta(hours=8))
            except Exception:
                continue
            events.append({"id": e.get("id"), "home": _pin_norm(home), "away": _pin_norm(away),
                           "homeName": home, "awayName": away, "kickBj": kick_bj,
                           "startUtc": e.get("startTime"),
                           "league": (e.get("league") or {}).get("name")})
    except Exception:
        events = []
    if events:
        _PIN_CACHE.update(ts=time.time(), events=events)
    return _PIN_CACHE["events"]

def _pin_decimal(price):
    try:
        price = float(price)
    except Exception:
        return None
    if price == 0:
        return None
    return round(1 + (price / 100.0 if price > 0 else 100.0 / abs(price)), 4)

def _pin_one(mid):
    """抓单场相关盘口，只取本场全场主线（胜平负/亚盘/大小球）。"""
    try:
        data = json.loads(fetch_bytes(
            "https://guest.api.arcadia.pinnacle.com/0.1/matchups/%s/markets/related/straight" % mid,
            timeout=15).decode("utf-8", "ignore"))
    except Exception:
        return None
    out = {}
    for mk in data or []:
        if mk.get("matchupId") != mid or mk.get("period") != 0 or mk.get("isAlternate"):
            continue
        if mk.get("status") not in (None, "open"):  # 关盘/已结算旧赔率不覆盖开盘主线
            continue
        prices = {x.get("designation"): x for x in mk.get("prices") or [] if x.get("designation")}
        limit = None
        for lim in mk.get("limits") or []:
            if lim.get("type") == "maxRiskStake":
                limit = lim.get("amount")
        if mk.get("type") == "moneyline" and len(prices) == 3:
            odds = {k: _pin_decimal(prices[k].get("price")) for k in ("home", "draw", "away")
                    if k in prices}
            if len(odds) == 3 and all(odds.values()):
                probs, payout = devig(odds)
                out["odds"] = odds
                out["probs"] = {k: round(v, 4) for k, v in probs.items()}
                out["payout"] = payout
                out["limitUsd"] = limit
        elif mk.get("type") == "spread" and "home" in prices and "away" in prices:
            out["ahLine"] = prices["home"].get("points")
            out["ahHomeOdds"] = _pin_decimal(prices["home"].get("price"))
            out["ahAwayOdds"] = _pin_decimal(prices["away"].get("price"))
            out["ahLimitUsd"] = limit
        elif mk.get("type") == "total" and "over" in prices and "under" in prices:
            out["ouLine"] = prices["over"].get("points")
            out["ouOverOdds"] = _pin_decimal(prices["over"].get("price"))
            out["ouUnderOdds"] = _pin_decimal(prices["under"].get("price"))
            out["ouLimitUsd"] = limit
    return out if out.get("probs") else None

def _pin_prefetch(matches):
    """批量匹配尖锐盘，返回 {matches下标: pinOdds}；失败返回空。"""
    try:
        events = _pin_events()
        if not events:
            return {}
        order = sorted(range(len(matches)),
                       key=lambda i: (0 if matches[i].get("isJc") else 1,
                                      matches[i].get("kickoff") or ""))
        picked = {}
        for i in order:
            if len(picked) >= 40 and not matches[i].get("isJc"):
                continue
            m = matches[i]
            if m.get("state") not in (None, "pre"):
                continue
            home = _pin_norm(m.get("homeEn") or _FD_ZH.get(m.get("home") or "") or CN2EN.get(m.get("home") or ""))
            away = _pin_norm(m.get("awayEn") or _FD_ZH.get(m.get("away") or "") or CN2EN.get(m.get("away") or ""))
            if not home or not away:
                continue
            try:
                kick = datetime.strptime(str(m.get("kickoff"))[:16], "%Y-%m-%d %H:%M")
            except Exception:
                continue
            best = None
            for e in events:
                def _match(a, b):
                    return a and b and (a == b or a in b or b in a)
                if not (_match(e["home"], home) and _match(e["away"], away)):
                    continue
                gap_h = abs((e["kickBj"] - kick).total_seconds()) / 3600.0
                if gap_h <= 3 and (best is None or gap_h < best[0]):
                    best = (gap_h, e)
            if best:
                picked[i] = best[1]
        if not picked:
            return {}
        from concurrent.futures import ThreadPoolExecutor
        ids = list(dict.fromkeys(e["id"] for e in picked.values()))
        with ThreadPoolExecutor(max_workers=8) as ex:
            fetched = dict(zip(ids, ex.map(_pin_one, ids)))
        out = {}
        for i, e in picked.items():
            pin = fetched.get(e["id"])
            if not pin:
                continue
            probs = matches[i].get("probs") or {}
            diff = ({k: round((probs[k] - pin["probs"][k]) * 100, 2) for k in pin["probs"]}
                    if matches[i].get("isJc") and len(probs) == 3 else None)
            out[i] = dict(pin, matchupId=e["id"], league=e["league"],
                          homeName=e["homeName"], awayName=e["awayName"],
                          startUtc=e["startUtc"], jcMinusPinPp=diff,
                          source="Pinnacle尖锐盘胜平负/亚盘/大小球主线（影子）")
        return out
    except Exception:
        return {}


def attach_signals(matches):
    """给每场附加公开信号（影子特征）与中文简述；失败不拖垮面板。"""
    _GEO_BUDGET["n"] = 0
    try:
        density = _density_counts()
    except Exception:
        density = {}
    try:
        articles = _news_articles()
    except Exception:
        articles = []
    # 详细摘要（首发/伤停/裁判）：竞彩全抓 + 参考盘最近8场，缓存30分钟
    detail_ids = set()
    pre = sorted([m for m in matches if m.get("espnId") and m.get("state") == "pre"],
                 key=lambda m: m.get("kickoff") or "")
    for m in pre:
        if m.get("isJc") or len(detail_ids) < 8:
            detail_ids.add(str(m["espnId"]))
    cov = {"oddsMove": 0, "density": 0, "weather": 0, "distance": 0, "extOdds": 0,
           "xgForm": 0, "exchangeOdds": 0, "pinOdds": 0,
           "lineup": 0, "injury": 0, "referee": 0, "news": 0, "total": len(matches)}
    try:
        exchange_by_idx = _sm_prefetch(matches)
    except Exception:
        exchange_by_idx = {}
    try:
        pin_by_idx = _pin_prefetch(matches)
    except Exception:
        pin_by_idx = {}
    for idx, m in enumerate(matches):
        try:
            probs = m.get("probs") or {}
            first = FIRST_PROBS.get(m.get("id")) or _SIGNAL_FIRST.get(m.get("id"))
            if m.get("id") and len(probs) == 3 and m["id"] not in _SIGNAL_FIRST:
                _SIGNAL_FIRST[m["id"]] = probs
            move = None
            if first and len(probs) == 3 and len(first) == 3:
                move = {k: round((probs[k] - first[k]) * 100, 2)
                        for k in ("home", "draw", "away")}
                if any(abs(v) >= 0.05 for v in move.values()):
                    cov["oddsMove"] += 1
            dens = None
            if density and (m.get("homeEn") in density or m.get("awayEn") in density):
                dens = {"home14d": density.get(m.get("homeEn"), 0),
                        "away14d": density.get(m.get("awayEn"), 0),
                        "source": "ESPN近14天赛程"}
                cov["density"] += 1
            wx = _weather(m.get("venueCity"), m.get("venueCountry"), m.get("kickoff"))
            if wx:
                cov["weather"] += 1
            dist = _distance_km(m) if m.get("venueCity") and m.get("awayLoc") else None
            if dist is not None:
                cov["distance"] += 1
            summ = _summary_signal(m["espnId"]) if str(m.get("espnId")) in detail_ids else {}
            if summ.get("lineupHome") or summ.get("lineupAway"):
                cov["lineup"] += 1
            if summ.get("injHome") is not None or summ.get("injAway") is not None:
                cov["injury"] += 1
            if summ.get("referee"):
                cov["referee"] += 1
            news = None
            keys = [x for x in (m.get("homeEn"), m.get("awayEn")) if x]
            hits = [a for a in articles if any(k.lower() in (a["headline"] + a["desc"]).lower() for k in keys)]
            if hits:
                score = sum(_sentiment(a["headline"] + " " + a["desc"]) for a in hits)
                news = {"count": len(hits), "sentiment": score,
                        "headlines": [a["headline"] for a in hits[:3]],
                        "source": "ESPN公开新闻标题粗分"}
                cov["news"] += 1
            sig = {"oddsMovePp": move, "density": dens, "weather": wx,
                   "awayDistanceKmEst": dist,
                   "lineupHome": summ.get("lineupHome"), "lineupAway": summ.get("lineupAway"),
                   "injHome": summ.get("injHome"), "injAway": summ.get("injAway"),
                   "injNamesHome": summ.get("injNamesHome"), "injNamesAway": summ.get("injNamesAway"),
                   "formationHome": summ.get("formationHome"), "formationAway": summ.get("formationAway"),
                   "starterNamesHome": summ.get("starterNamesHome"), "starterNamesAway": summ.get("starterNamesAway"),
                   "playerMobility": {"homeStarters": len(summ.get("starterNamesHome") or []),
                                      "awayStarters": len(summ.get("starterNamesAway") or []),
                                      "homeInjured": summ.get("injHome"), "awayInjured": summ.get("injAway"),
                                      "note": "球员流动后台特征：首发名单/伤停/阵型，不在面板展示"},
                   "tongjiangCombo": _tongjiang_combo(m),
                   "teamStats": summ.get("teamStats"),
                   "venue": summ.get("venue"), "attendance": summ.get("attendance"),
                   "referee": summ.get("referee"), "news": news}
            try:
                sig["extOdds"] = _fd_odds(m)
            except Exception:
                sig["extOdds"] = None
            if sig.get("extOdds"):
                cov["extOdds"] += 1
            try:
                _ref_name = (sig.get("extOdds") or {}).get("referee") or summ.get("referee")
                sig["xgForm"] = _xg_form(m, _ref_name)
            except Exception:
                sig["xgForm"] = None
            if sig.get("xgForm"):
                cov["xgForm"] += 1
            sig["exchangeOdds"] = exchange_by_idx.get(idx)
            if sig.get("exchangeOdds"):
                cov["exchangeOdds"] += 1
            sig["pinOdds"] = pin_by_idx.get(idx)
            if sig.get("pinOdds"):
                cov["pinOdds"] += 1
            m["signals"] = sig
            parts = []
            if move and any(abs(v) >= 0.5 for v in move.values()):
                k = max(move, key=lambda x: abs(move[x]))
                parts.append("赔率异动%s%+.1f个百分点" % (PICK_LABEL[k], move[k]))
            if dens:
                parts.append("近14天主%d场客%d场" % (dens["home14d"], dens["away14d"]))
            if wx and wx.get("tempC") is not None:
                parts.append("天气约%.0f℃降水%s%%" % (wx["tempC"], wx.get("precipProb") if wx.get("precipProb") is not None else "暂无"))
            if dist is not None and dist >= 300:
                parts.append("客场距离约%d公里（估算）" % dist)
            if summ.get("lineupHome") or summ.get("lineupAway"):
                parts.append("首发已公布")
            if summ.get("injHome") is not None or summ.get("injAway") is not None:
                parts.append("伤停主%s客%s" % (summ.get("injHome"), summ.get("injAway")))
            if news:
                parts.append("公开新闻舆情%s" % ("偏正面" if news["sentiment"] > 0 else "偏负面" if news["sentiment"] < 0 else "中性"))
            # 可验证动机信号：基于排名/战绩形势判断，不采纳不可验证传闻
            def _mot(rank, record):
                try:
                    w, d_, l = [int(x) for x in str(record).split("-")[:3]]
                    games = w + d_ + l
                    ppg = (3 * w + d_) / games if games else 0
                except Exception:
                    games, ppg = 0, 0
                # 因果层：排名本身就是可验证形势，战绩缺失时不丢弃。
                # 赛季越深，保级/争冠的因果权重越大；早期只给小权重防过拟合。
                phase = 1.0 if games >= 24 else 0.75 if games >= 12 else 0.45
                if rank and rank <= 2:
                    return "争冠形势", 0.65 * phase, games
                if rank and rank >= 16:
                    return "保级压力（不赢可能降级）", 0.7 * phase, games
                if rank and rank <= 6:
                    return "欧战/升级资格竞争", 0.45 * phase, games
                if games < 8:
                    return None, 0.0, games
                if rank and 8 <= rank <= 14 and games >= 28:
                    return "中游无欲无求倾向", -0.6, games
                if ppg >= 2.0 and games >= 12:
                    return "争冠/欧战强势（战绩估算）", 0.4, games
                if ppg <= 0.8 and games >= 12:
                    return "保级压力（战绩估算）", 0.5, games
                if 1.1 <= ppg <= 1.5 and games >= 28:
                    return "中游无欲无求倾向（战绩估算）", -0.5, games
                return None, 0.0, games
            mot_h, score_h, games_h = _mot(m.get("homeRank"), m.get("homeRecord"))
            mot_a, score_a, games_a = _mot(m.get("awayRank"), m.get("awayRecord"))
            draw_adj = 0.0
            both_low = mot_h and mot_a and "保级" in mot_h and "保级" in mot_a
            both_high = mot_h and mot_a and ("争冠" in mot_h or "欧战" in mot_h) and ("争冠" in mot_a or "欧战" in mot_a)
            if (both_low or both_high) and min(games_h, games_a) >= 18:
                draw_adj = 2.2  # 打平都受益形势（权重上调，原1.5），平局概率上调展示
            sig["motivation"] = {"home": mot_h, "away": mot_a,
                                 "drawAdjPp": draw_adj,
                                 "basis": "积分榜排名/赛季战绩可验证形势"}
            if mot_h or mot_a:
                cov["motivation"] = cov.get("motivation", 0) + 1
                parts.append("动机：主%s/客%s" % (mot_h or "中性", mot_a or "中性"))
            if draw_adj:
                parts.insert(0, "平局信号修正+%.1f个百分点（打平都受益形势）" % draw_adj)
            # 信号辅助修正（仅展示，不改评级/账本）：正=利好主队
            # 2026-12-16 用户要求公开信号权重适度上调：整体约1.5倍分层放大，
            # 动机/赔率异动/首发伤停为重点（约1.8-2倍），赛程密度/距离中等，
            # 新闻舆情轻（约1.2倍），天气只展示不计分；单场总修正上限4.5个百分点防过拟合。
            adj = (score_h - score_a) * 1.8
            causal = []
            if mot_h or mot_a:
                causal.append("战意主%s/客%s" % (mot_h or "中性", mot_a or "中性"))
            # 近5场状态：实力因果的一部分，但赔率已部分定价，只给小权重。
            def _form_pts(form):
                return sum({"W": 3, "D": 1}.get(c, 0) for c in str(form or "")[:5])
            fh, fa = _form_pts(m.get("homeForm")), _form_pts(m.get("awayForm"))
            if m.get("homeForm") and m.get("awayForm") and fh != fa:
                adj += max(-1.2, min(1.2, (fh - fa) * 0.15))
                causal.append("近5场积分主%d客%d" % (fh, fa))
            # 杯赛单场淘汰：强队轮换、弱队死守反击，爆冷与平局因果权重上调；
            # 只压热门方向，不凭传闻断言演戏/假赛。
            league_name = str(m.get("league") or "")
            cup_risk = 0.0
            if "杯" in league_name and len(probs) == 3:
                fav = max(probs, key=probs.get)
                if probs[fav] >= 0.55:
                    cup_risk = min(1.6, (probs[fav] - 0.5) * 4)
                    adj += -cup_risk if fav == "home" else cup_risk if fav == "away" else 0
                    draw_adj += 0.8
                    causal.append("杯赛爆冷风险")
            sig["causalFactors"] = causal
            sig["cupRiskPp"] = round(cup_risk, 2)
            if dens:
                adj += max(-2.2, min(2.2, (dens["away14d"] - dens["home14d"]) * 0.6))
            if news:
                adj += max(-1.2, min(1.2, news["sentiment"] * 0.36))
            if dist is not None and dist >= 1000:
                adj += 0.75
            if summ.get("injHome") is not None and summ.get("injAway") is not None:
                adj += max(-1.8, min(1.8, (summ["injAway"] - summ["injHome"]) * 0.55))
            # 球员流动：首发完整度差小幅修正（名单已公布一方信息更确定）。
            _hs = len(summ.get("starterNamesHome") or [])
            _as = len(summ.get("starterNamesAway") or [])
            if _hs or _as:
                causal.append("球员流动首发主%d客%d（仅记录不修正）" % (_hs, _as))
            # 赔率异动已在天机模型move特征里计入，信号修正不再重复加码（2026-12-18校准过冲修复）。
            if move:
                causal.append("赔率异动已计入模型不重复修正")
            adj = round(max(-4.5, min(4.5, adj)), 2)
            draw_adj = round(max(0.0, min(draw_adj, 4.5 - abs(adj))), 2)  # 平局修正纳入同一4.5pp预算
            m["signalAdjPp"] = adj
            sig["signalAdjPp"] = adj
            sig["motivation"]["drawAdjPp"] = round(draw_adj, 2)
            # 因果修正只作后台记录（signalAdjPp/causalText），不再改写
            # 展示的纯加法去水基准概率与价值差（2026-12-22 v3退出展示）。
            if m.get("modelProbs"):
                m["modelProbsRaw"] = dict(m["modelProbs"])  # 基准概率留档
            # 让球价值：比分盘去水概率推导让球结果，叠加因果修正一半权重。
            try:
                hc = m.get("handicap") or 0
                hodd = m.get("handicapOdds") or {}
                sopts = m.get("scoreOptions") or []
                if hc and sopts and all(hodd.get(k) for k in ("home", "draw", "away")):
                    hp = {"home": 0.0, "draw": 0.0, "away": 0.0}
                    for o in sopts:
                        try:
                            hg, ag = [int(x) for x in str(o["label"]).split(":")]
                        except Exception:
                            _lab = str(o.get("label") or "")
                            _k = ("away" if hc < 0 else "home") if "平" in _lab else "home" if "胜" in _lab else "away" if "负" in _lab else None
                            if _k:
                                hp[_k] += o.get("prob") or 0
                            continue
                        d = hg + hc - ag
                        hp["home" if d > 0 else "draw" if d == 0 else "away"] += o.get("prob") or 0
                    hp["home"] = max(0.01, hp["home"] + adj / 200)
                    hp["away"] = max(0.01, hp["away"] - adj / 200)
                    tot = sum(hp.values()) or 1
                    hp = {k: v / tot for k, v in hp.items()}
                    hedge = {k: hp[k] * hodd[k] - 1 for k in hp}
                    hbest = max(hp, key=lambda k: hedge[k])
                    m["rqValueTip"] = {"key": hbest, "label": PICK_LABEL[hbest],
                                       "odds": hodd[hbest], "edge": round(hedge[hbest], 4),
                                       "text": "让球价值：%s 赔率%.2f 价值差%+.1f%%" % (PICK_LABEL[hbest], hodd[hbest], hedge[hbest] * 100)}
            except Exception:
                pass
            # 综合推荐：因果修正后的方向；与赔率主推分歧时明确标出。
            if m.get("modelProbs"):
                comp = max(m["modelProbs"], key=m["modelProbs"].get)
                m["compositePick"] = comp
                m["compositeLabel"] = PICK_LABEL[comp]
                m["drawGuard"] = _draw_guard(m)
                against = (adj < -1.5 and m.get("pick") == "home") or \
                          (adj > 1.5 and m.get("pick") == "away") or cup_risk >= 1.0
                m["causalRisk"] = bool(against)
                # 因果层并行记录（四家评审共识）：未回测前不改星级/评级，只记风险标记
                pass
                m["causalText"] = "因果综合：%s%s" % (
                    "、".join(causal) if causal else "实力与赔率为主",
                    "；综合方向%s" % PICK_LABEL[comp] +
                    ("（与主推分歧，仅记录）" if comp != m.get("pick") or against else ""))
            if abs(adj) >= 0.3:
                parts.insert(0, "信号修正%s%+.1f个百分点" % ("主胜" if adj > 0 else "客胜", adj))
            m["signalText"] = " · ".join(parts[:4])
        except Exception:
            m.setdefault("signals", {})
            m.setdefault("signalText", "")
    return cov

def append_signals(data):
    """公开信号影子记录：每场一行，含赛果字段供积累后回测增益。"""
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        if os.path.exists(SIGNAL_FILE) and os.path.getsize(SIGNAL_FILE) > SNAPSHOT_MAX_BYTES:
            os.replace(SIGNAL_FILE, SIGNAL_FILE + "." + now_bj().strftime("%Y%m%d%H%M%S"))
        rows = []
        for m in data.get("matches", []):
            rows.append({
                "fetchedAt": data.get("fetchedAt"), "fetchedTs": data.get("fetchedTs"),
                "id": m.get("id"), "isJc": m.get("isJc"), "jcCode": m.get("jcCode"),
                "league": m.get("league"), "home": m.get("home"), "away": m.get("away"),
                "kickoff": m.get("kickoff"), "probs": m.get("probs"),
                "modelProbs": m.get("modelProbs"), "modelProbsRaw": m.get("modelProbsRaw"), "modelProbsV3": m.get("modelProbsV3"), "pick": m.get("pick"),
                "rating": m.get("rating"), "signals": m.get("signals"), "drawGuard": _draw_guard(m), "gapPp": m.get("gapPp"), "uncertainty": m.get("uncertainty"), "drawRank": m.get("drawRank"), "modelVersion": m.get("modelVersion"), "modelProbsV4": m.get("modelProbsV4"), "modelProbsV4Version": m.get("modelProbsV4Version"),
                "state": m.get("state"), "homeScore": m.get("homeScore"),
                "awayScore": m.get("awayScore"),
                **_event_time_fields(data, m)})
        if rows:
            with open(SIGNAL_FILE, "a", encoding="utf-8") as f:
                for row in rows:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
        return len(rows)
    except Exception:
        return 0


def enrich(m, espn=None):
    """给一场比赛补齐概率/评级/讲解等展示字段。m 就地修改并返回。"""
    odds = {k: v for k, v in (m.get("odds") or {}).items() if v}
    # 三项盘完整性（2026-12-22评审①）：胜平负缺任一项时禁止按两项
    # 重新归一化（会虚高概率与评级），不出概率/主推，标数据不全·观望。
    _three = ("home", "draw", "away")
    # 空赔率同样算数据不全（2026-12-23评审③），评级/置顶口径一致
    m["oddsIncomplete"] = not all(
        (odds.get(k) or 0) > 1 for k in _three)
    probs, payout = ({}, None) if m["oddsIncomplete"] else devig(odds)
    if payout is not None and payout > 1:
        # 脏盘拦截（2026-12-23评审附带）：返还率>1 的 SP 不可信，
        # 标数据不全、不出概率/主推/价值候选，payoutRate 保留供排查
        m["oddsIncomplete"] = True
        probs = {}
    m["probs"] = {k: round(v, 4) for k, v in probs.items()}
    m["payoutRate"] = payout

    _ref = {k: v for k, v in (m.get("refOdds") or {}).items() if v}
    ref_probs, _rp = (devig(_ref) if all((_ref.get(k) or 0) > 1 for k in _three)
                      else ({}, None))
    if _rp is not None and _rp > 1:
        ref_probs = {}
    m["refProbs"] = {k: round(v, 4) for k, v in ref_probs.items()}

    pick = max(probs, key=probs.get) if probs else None
    ref_pick = max(ref_probs, key=ref_probs.get) if ref_probs else None
    m["pick"] = pick
    m["pickLabel"] = PICK_LABEL.get(pick, "")
    m["sourceAgree"] = (None if not (pick and ref_pick)
                        else pick == ref_pick)
    disagree = m["sourceAgree"] is False
    p_pick = probs.get(pick, 0) if pick else 0
    m["rating"] = rating_of(p_pick, disagree) if pick else "观望"
    if m.get("oddsIncomplete"):
        m["rating"] = "数据不全·观望"
    m["confidence"] = stars_of(p_pick, disagree) if pick else 1
    rest = sorted((k for k in probs if k != pick),
                  key=lambda k: -probs[k])
    m["cover"] = rest[0] if rest else None
    m["coverLabel"] = ("防" + PICK_LABEL[rest[0]][0]) if rest else ""

    # 让球概率（供串关理论命中率）
    _hodd = {k: v for k, v in (m.get("handicapOdds") or {}).items() if v}
    h_probs, _hp = (devig(_hodd) if all((_hodd.get(k) or 0) > 1 for k in _three)
                    else ({}, None))
    if _hp is not None and _hp > 1:
        h_probs = {}
    m["handicapProbs"] = {k: round(v, 4) for k, v in h_probs.items()}

    # 总进球：优先竞彩总进球 SP，其次 ESPN 大小盘
    m["expGoals"] = None
    m["goalsLean"] = ""
    goal_odds = m.get("goalOdds") or {}
    if len(goal_odds) >= 4:
        gp, _ = devig({k: v for k, v in goal_odds.items() if v})
        exp = sum((7.5 if k == "7" else int(k)) * p for k, p in gp.items()
                  if k.isdigit())
        over25 = sum(p for k, p in gp.items() if k.isdigit() and int(k) >= 3)
        m["expGoals"] = round(exp, 2)
        side = "大2.5球" if over25 >= 0.5 else "小2.5球"
        m["goalsLean"] = "%s倾向（约%d%%）" % (
            side, round(max(over25, 1 - over25) * 100))
    elif m.get("overUnder") and m.get("overOdds") and m.get("underOdds"):
        op, _ = devig({"over": m["overOdds"], "under": m["underOdds"]})
        if op:
            side = "大" if op["over"] >= 0.5 else "小"
            m["goalsLean"] = "%s%s球倾向（约%d%%）" % (
                side, m["overUnder"],
                round(max(op["over"], op["under"]) * 100))
    if m["expGoals"] and probs:
        share = min(0.75, max(0.25, 0.5 + (probs.get("home", 0)
                                           - probs.get("away", 0)) * 0.35))
        m["expHomeGoals"] = round(m["expGoals"] * share, 2)
        m["expAwayGoals"] = round(m["expGoals"] * (1 - share), 2)
    else:
        m["expHomeGoals"] = m["expAwayGoals"] = None

    # 比分盘
    score_odds = m.get("scoreOdds") or {}
    sp_probs, sp_payout = devig(score_odds)
    opts = [{"label": k, "odds": v, "prob": round(sp_probs.get(k, 0), 4),
             "group": score_group(k)}
            for k, v in score_odds.items() if v]
    opts.sort(key=lambda x: -x["prob"])
    m["scoreOptions"] = opts
    m["scoreTop3"] = opts[:3]
    m["scorePayoutRate"] = sp_payout

    # 参考比分预测（仅参考盘）：泊松模型估算，不可出票
    m["scorePred"] = []
    if not m.get("isJc") and probs:
        total = m["expGoals"] or 2.6
        share = min(0.75, max(0.25, 0.5 + (probs.get("home", 0)
                                           - probs.get("away", 0)) * 0.35))
        lam_h, lam_a = total * share, total * (1 - share)

        def pois(lam, k):
            p = math.exp(-lam)
            for i in range(1, k + 1):
                p *= lam / i
            return p

        cand = [("%d:%d" % (h, a), pois(lam_h, h) * pois(lam_a, a))
                for h in range(6) for a in range(6)]
        cand.sort(key=lambda x: -x[1])
        m["scorePred"] = [{"label": k, "prob": round(p, 4)}
                          for k, p in cand[:5]]

    shadow_probs(m)
    # 平局专项（2026-12-23批准）：差距与不确定性只展示，
    # 不改主推/星级/评级；排名第一不等于概率过半，差距小即高不确定。
    m["modelVersion"] = DISPLAY_MODEL_VERSION
    if len(probs) == 3:
        _sorted = sorted(probs.values(), reverse=True)
        _gap = _sorted[0] - _sorted[1]
        m["gapPp"] = round(_gap * 100, 1)
        m["uncertainty"] = "高" if _gap < 0.05 else "中" if _gap < 0.12 else "低"
        m["drawRank"] = 1 + sum(1 for v in probs.values()
                                if v > probs["draw"])
    else:
        m["gapPp"] = None
        m["uncertainty"] = None
        m["drawRank"] = None
    m["drawGuard"] = _draw_guard(m)
    m["explain"] = build_explain(m, espn)
    return m


def build_explain(m, espn):
    """规则化中文讲解：只依据页面双源数据，不冒充 AI 实时生成。"""
    lines = []
    probs = m.get("probs") or {}
    pick = m.get("pick")
    if pick and probs:
        team = {"home": m["home"], "away": m["away"],
                "draw": "平局"}[pick]
        src = "竞彩赔率" if m.get("isJc") else "参考盘"
        lines.append("%s去水后%s概率约%d%%，是本场最被看好的一方%s。"
                     % (src, team, round(probs[pick] * 100),
                        "（返还率约%d%%）" % round(m["payoutRate"] * 100)
                        if m.get("payoutRate") else ""))
    if m.get("sourceAgree") is True:
        lines.append("双源验证：竞彩赔率与参考盘方向一致，"
                     "都看好%s。" % m["pickLabel"])
    elif m.get("sourceAgree") is False:
        lines.append("注意：竞彩赔率与参考盘方向不一致，存在分歧，"
                     "评级和信心已下调，这场更适合观望或轻仓防范。")
    elif m.get("isJc"):
        lines.append("本场未匹配到参考盘，只有竞彩赔率单一来源，"
                     "判断时留一分余地。")
    for side, name in (("home", m["home"]), ("away", m["away"])):
        form = m.get(side + "Form") or ""
        record = m.get(side + "Record") or ""
        rank = m.get(side + "Rank")
        bits = []
        if rank:
            bits.append("联赛第%d" % rank)
        if form:
            bits.append("近5场%s" % form)
        if record:
            bits.append("赛季%s" % record)
        if bits:
            lines.append("%s：%s。" % (name, "，".join(bits)))
    if m.get("cover"):
        lines.append("防范方向：%s（概率约%d%%），串关时可考虑防一手。"
                     % (PICK_LABEL[m["cover"]],
                        round(probs.get(m["cover"], 0) * 100)))
    if m.get("goalsLean"):
        extra = ("，模型预期总进球约%.1f个" % m["expGoals"]
                 if m.get("expGoals") else "")
        lines.append("进球面：%s%s。" % (m["goalsLean"], extra))
    if m.get("scoreTop3"):
        top = "、".join("%s（SP %.2f，约%d%%）"
                        % (s["label"], s["odds"], round(s["prob"] * 100))
                        for s in m["scoreTop3"])
        lines.append("比分参考前三：%s。比分玩法命中率低，只宜小注娱乐。"
                     % top)
    if m.get("rating") == "观望":
        lines.append("综合评级为观望：把握不大，不建议硬凑串关。")
    elif m.get("rating") == "谨慎":
        lines.append("综合评级为谨慎：方向占优但优势有限，仓位宜轻。")
    return lines


def match_espn(jc, espn_events, used):
    """按开球时间（±5分钟）+队名映射匹配 ESPN。匹配不上返回 None，不硬凑。"""
    try:
        kick = datetime.strptime(jc["matchDate"] + " " + jc["matchTime"],
                                 "%Y-%m-%d %H:%M").replace(tzinfo=BJ)
    except Exception:
        return None
    cands = [e for e in espn_events
             if e["espnId"] not in used
             and abs((e["kickoffBj"] - kick).total_seconds()) <= 300]
    if not cands:
        return None

    def name_score(e):
        s = 0
        hk, ak = CN2EN.get(jc["home"]), CN2EN.get(jc["away"])
        if hk and _fold_name(hk) in _fold_name(e["homeEn"]):
            s += 1
        if ak and _fold_name(ak) in _fold_name(e["awayEn"]):
            s += 1
        return s

    scored = sorted(cands, key=lambda e: -name_score(e))
    best = scored[0]
    if name_score(best) == 2:   # 双队命中才分配 espnId（2026-12-23评审①）
        if len(scored) > 1 and name_score(scored[1]) == name_score(best):
            return None                     # 同分歧义，宁缺毋滥
        return best
    return None   # 队名0命中不猜：禁止跨国盲匹配，挂无参考盘


# ---------------------------------------------------------------- 战绩账本自动结算
# 锁定规则不变：新场次仍由每日12:00任务锁定后写入 ledger.json（含 espnId/kickoff），
# 本模块只负责赛果核对与结算：完场即结算，查不到挂待结算不猜，幂等防重复。
LEDGER_SEED = [
    {"saleDay": "2026-12-14", "code": "周一001", "league": "荷乙",
     "match": "福伦丹 VS 埃因", "home": "福伦丹", "away": "埃因",
     "pick": "主胜", "sp": 1.55, "confidence": 3, "group": "谨慎",
     "score": "4-0", "result": "命中", "return": 155},
    {"saleDay": "2026-12-14", "code": "周一002", "league": "意甲",
     "match": "尤文图斯 VS 蒙扎", "home": "尤文图斯", "away": "蒙扎",
     "pick": "主胜", "sp": 1.21, "confidence": 5, "group": "推荐",
     "score": "1-2", "result": "未中", "return": 0},
    {"saleDay": "2026-12-14", "code": "周一003", "league": "法乙",
     "match": "索肖 VS 蒙彼利埃", "home": "索肖", "away": "蒙彼利埃",
     "pick": "客胜", "sp": 1.67, "confidence": 3, "group": "谨慎",
     "score": "0-0", "result": "未中", "return": 0},
    {"saleDay": "2026-12-14", "code": "周一004", "league": "英超",
     "match": "赫尔城 VS 热刺", "home": "赫尔城", "away": "热刺",
     "pick": "客胜", "sp": 1.70, "confidence": 2, "group": "观望",
     "score": "2-0", "result": "未中", "return": 0},
    {"saleDay": "2026-12-14", "code": "周一005", "league": "西甲",
     "match": "西班牙人 VS 塞尔塔", "home": "西班牙人", "away": "塞尔塔",
     "pick": "主胜", "sp": 2.37, "confidence": 1, "group": "观望",
     "score": "1-1", "result": "未中", "return": 0},
    {"saleDay": "2026-12-14", "code": "周一006", "league": "葡超",
     "match": "本菲卡 VS 布拉加", "home": "本菲卡", "away": "布拉加",
     "pick": "主胜", "sp": 1.28, "confidence": 4, "group": "推荐",
     "score": "3-2", "result": "命中", "return": 128},
]
_LEDGER_LOCK = threading.Lock()


def _save_ledger(entries):
    os.makedirs(DATA_DIR, exist_ok=True)
    # 防覆写底线：空账本绝不覆盖已有真账本
    if not entries and os.path.exists(LEDGER_FILE) \
            and os.path.getsize(LEDGER_FILE) > 2:
        raise ValueError("refuse to overwrite ledger with empty entries")
    tmp = LEDGER_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(entries, fh, ensure_ascii=False, indent=1)
    # 备份轮转：覆盖前留一份时间戳备份，保留最近10份
    if os.path.exists(LEDGER_FILE):
        try:
            import shutil, glob as _glob
            bak = LEDGER_FILE + ".bak-" + now_bj().strftime("%Y%m%d%H%M%S")
            shutil.copyfile(LEDGER_FILE, bak)
            for old in sorted(_glob.glob(LEDGER_FILE + ".bak-*"))[:-10]:
                os.remove(old)
        except Exception:
            pass
    os.replace(tmp, LEDGER_FILE)


def load_ledger():
    # 种子仅文件不存在时用；文件存在但损坏/为空/非列表时绝不覆写，
    # 返回空并保留原文件待人工修复，避免真账本被种子销毁。
    if not os.path.exists(LEDGER_FILE):
        entries = [dict(e) for e in LEDGER_SEED]
        try:
            _save_ledger(entries)
        except Exception:
            pass
        return entries
    try:
        with open(LEDGER_FILE, encoding="utf-8") as fh:
            entries = json.load(fh)
        if isinstance(entries, list):
            return entries
    except Exception:
        pass
    return []


def _draw_stats(entries):
    """平局专项统计（2026-12-23）：错场归因/分组平局率/分箱校准。
    只统计已结算；概率类指标只用有锁定 probs 的条目，旧条目缺失
    如实标样本量，不回填不编造。"""
    def outcome(r):
        try:
            h, a = [int(x) for x in str(r.get("score")).split("-")]
        except Exception:
            return None
        return "主胜" if h > a else "客胜" if h < a else "平局"
    done = [r for r in entries if r.get("result") in ("命中", "未中")
            and outcome(r)]
    misses = [r for r in done if r.get("result") == "未中"]
    miss_draw = [r for r in misses if outcome(r) == "平局"
                 and r.get("pick") != "平局"]
    def prob_draw(r):
        v = (r.get("probs") or {}).get("draw")
        return float(v) if isinstance(v, (int, float)) else None
    groups = {}
    for g in ("推荐", "谨慎", "观望"):
        rows = [r for r in done if r.get("group") == g]
        prows = [r for r in rows if prob_draw(r) is not None]
        groups[g] = {
            "settled": len(rows),
            "draws": sum(1 for r in rows if outcome(r) == "平局"),
            "drawRate": (round(sum(1 for r in rows
                                   if outcome(r) == "平局") / len(rows), 4)
                         if rows else None),
            "probN": len(prows),
            "avgPredDraw": (round(sum(prob_draw(r) for r in prows)
                                  / len(prows), 4) if prows else None),
            "bias": (round(sum(prob_draw(r) for r in prows) / len(prows)
                           - sum(1 for r in prows
                                 if outcome(r) == "平局") / len(prows), 4)
                     if prows else None),
        }
    bins = []
    prows_all = [r for r in done if prob_draw(r) is not None]
    for lo, hi, lab in ((0, .20, "<20%"), (.20, .24, "20-24%"),
                        (.24, .28, "24-28%"), (.28, .30, "28-30%"),
                        (.30, 1.01, "≥30%")):
        rows = [r for r in prows_all if lo <= prob_draw(r) < hi]
        bins.append({
            "label": lab, "n": len(rows),
            "avgPred": (round(sum(prob_draw(r) for r in rows)
                              / len(rows), 4) if rows else None),
            "actualRate": (round(sum(1 for r in rows
                                     if outcome(r) == "平局")
                                 / len(rows), 4) if rows else None),
            "brier": (round(sum((prob_draw(r)
                                 - (1 if outcome(r) == "平局" else 0)) ** 2
                                for r in rows) / len(rows), 4)
                      if rows else None),
            "guardRate": (round(sum(1 for r in rows
                                    if (r.get("drawGuard") or {})
                                    .get("triggered")) / len(rows), 4)
                          if rows else None),
        })
    actual_draws = [r for r in prows_all if outcome(r) == "平局"]
    return {
        "settled": len(done), "misses": len(misses),
        "missDraw": len(miss_draw),
        "missDirection": len(misses) - len(miss_draw),
        "missDrawShare": (round(len(miss_draw) / len(misses), 4)
                          if misses else None),
        "draws": sum(1 for r in done if outcome(r) == "平局"),
        "probN": len(prows_all),
        "guardCoverage": (round(sum(1 for r in actual_draws
                                    if (r.get("drawGuard") or {})
                                    .get("triggered"))
                                / len(actual_draws), 4)
                          if actual_draws else None),
        "groups": groups, "bins": bins,
    }


def _model_compare(entries):
    """模型与市场对照分级门槛（2026-12-30批准）：
    <50只显示进度；50初步/100趋势/300观察/2000+60日正式检查。
    市场指标用账本锁定probs；v4b概率只进快照/信号日志、未采集进账本
    条目时 v4bStatus=未采集，不以 0/50 冒充影子进度，缺失不编造。"""
    import math
    def outcome(r):
        try:
            h,a=[int(x) for x in str(r.get("score")).split("-")]
        except Exception:
            return None
        return "home" if h>a else "away" if h<a else "draw"
    def metrics(rows, key):
        rows=[r for r in rows if isinstance(r.get(key),dict)
              and all(isinstance(r[key].get(k),(int,float)) for k in ("home","draw","away"))]
        if not rows: return None
        hits=draw_hit=draws=0; brier=ll=0.0; pred_draw=0.0
        for r in rows:
            pr=r[key]; o=outcome(r)
            if max(pr,key=pr.get)==o: hits+=1
            if o=="draw":
                draws+=1
                if pr["draw"]>=0.28: draw_hit+=1
            pred_draw+=pr["draw"]
            brier+=sum((pr[k]-(1 if k==o else 0))**2 for k in pr)
            ll+=-math.log(max(min(pr[o],1-1e-12),1e-12))
        n=len(rows)
        return {"n":n,"hitRate":round(hits/n,4),
                "drawRecall":round(draw_hit/draws,4) if draws else None,
                "draws":draws,"brier":round(brier/n,4),
                "logLoss":round(ll/n,4),
                "drawBias":round(pred_draw/n-draws/n,4)}
    done=[r for r in entries if r.get("result") in ("命中","未中") and outcome(r)]
    market=metrics(done,"probs"); v4b=metrics(done,"modelProbsV4")
    n=market["n"] if market else 0
    days=len({r.get("saleDay") for r in done if isinstance(r.get("probs"),dict)})
    stage=("正式检查" if n>=2000 and days>=60 else "观察" if n>=300
           else "趋势" if n>=100 else "初步" if n>=50 else "积累中")
    return {"n":n,"days":days,"stage":stage,
            "thresholds":[50,100,300,2000],
            "market":market if n>=50 else None,
            "v4b":v4b if (v4b and v4b["n"]>=50) else None,
            "v4bN":v4b["n"] if v4b else 0,
            "v4bStatus":"已采集" if v4b else "未采集"}


def ledger_summary(entries):
    def agg(rows):
        done = [r for r in rows if r.get("result") in ("命中", "未中")]
        hits = sum(1 for r in done if r["result"] == "命中")
        stake = 100 * len(done)
        ret = sum(float(r.get("return") or 0) for r in done)
        return {"total": len(rows), "settled": len(done), "hits": hits,
                "hitRate": round(hits / len(done), 4) if done else None,
                "stake": stake, "return": ret,
                "roi": round(ret / stake - 1, 4) if stake else None,
                "void": sum(1 for r in rows if r.get("result") == "作废"),
                "pending": sum(1 for r in rows
                               if r.get("result") not in ("命中", "未中", "作废"))}
    return {"all": agg(entries),
            "groups": {g: agg([r for r in entries if r.get("group") == g])
                       for g in ("推荐", "谨慎", "观望")},
            "draw": _draw_stats(entries),
            "modelCompare": _model_compare(entries)}


def _ledger_event(entry, espn_events):
    """为待结算条目匹配 ESPN 赛果：espnId 优先，其次英文队名，
    再次开球时间±5分钟+中文队名映射；歧义返回 None 不猜。"""
    kick = entry.get("kickoff") or ""
    try:
        kt = datetime.strptime(kick, "%Y-%m-%d %H:%M").replace(tzinfo=BJ)
    except Exception:
        kt = None
    eid = entry.get("espnId")
    if eid:
        for ev in espn_events:
            if str(ev.get("espnId")) == str(eid):
                # ID sanity（2026-12-23评审①）：锁定 ID 若与条目队名/开球
                # 明显冲突，挂待结算人工核，不把错配坐实
                he0, ae0 = entry.get("homeEn"), entry.get("awayEn")
                if he0 and ae0:
                    def _name_ok(want, got):
                        w, g = str(want).lower(), str(got or "").lower()
                        return bool(w and g and (w == g or w in g or g in w))
                    if not (_name_ok(he0, ev.get("homeEn"))
                            and _name_ok(ae0, ev.get("awayEn"))):
                        return None
                if kt is not None and ev.get("kickoffBj") is not None and \
                        abs((ev["kickoffBj"] - kt).total_seconds()) > 86400:
                    return None
                return ev
        return None   # 已有ID不在抓取列表：挂待结算，禁止降级队名匹配错结
    he, ae = entry.get("homeEn"), entry.get("awayEn")
    if he and ae and kt is not None:
        hits = [ev for ev in espn_events
                if ev.get("homeEn") == he and ev.get("awayEn") == ae
                and abs((ev["kickoffBj"] - kt).total_seconds()) <= 86400]
        if len(hits) == 1:
            return hits[0]
    if kt is None:
        return None
    cands = [ev for ev in espn_events
             if abs((ev["kickoffBj"] - kt).total_seconds()) <= 300]

    def name_score(ev):
        s = 0
        hk, ak = CN2EN.get(entry.get("home") or ""), CN2EN.get(entry.get("away") or "")
        if hk and _fold_name(hk) in _fold_name(ev.get("homeEn")):
            s += 1
        if ak and _fold_name(ak) in _fold_name(ev.get("awayEn")):
            s += 1
        return s

    scored = sorted(cands, key=lambda ev: -name_score(ev))
    if scored and name_score(scored[0]) == 2:   # 双队命中才结算
        if len(scored) > 1 and name_score(scored[1]) == name_score(scored[0]):
            return None
        return scored[0]
    return None   # 队名0命中不猜：挂待结算，禁止盲匹配错结


_VOID_STATUS_SUBSTR = ("cancel", "postpon", "abandon", "suspend",
                       "delayed", "reschedul", "延期", "取消", "中断", "腰斩")
_VOID_STATUS_TOKENS = {"ppd", "abd", "susp", "canc", "postp", "delay"}


def _is_void_match_status(detail):
    """延期/取消/中断类状态判定：全称子串 + ESPN 缩写整词（ppd/abd/susp
    等只按整词匹配，避免误伤含相同字母的正常状态）。"""
    d = str(detail or "").lower()
    if any(k in d for k in _VOID_STATUS_SUBSTR):
        return True
    return any(t in _VOID_STATUS_TOKENS for t in re.findall(r"[a-z]+", d))


_EXTRA_STATUS_TOKENS = {"aet", "pen", "pens", "penalty", "penalties"}
_FINAL_STATUS_NAMES = {"STATUS_FULL_TIME", "STATUS_FINAL", "STATUS_FT",
                       "FULL_TIME", "FINAL", "FT"}
_FINAL_STATUS_DETAILS = {"ft", "full time", "full-time", "final"}


def _match_finish_kind(ev):
    """完场类型单一判定（正式/影子共用，Codex oss13）：
    void=延期取消作废；extra=加时/点球（须核90分钟比分）；
    final=常规时间完场；unknown=状态缺失/无法识别（挂待结算不猜）。
    结构化 statusName 优先，描述只作辅助；明确点球状态即使描述
    为空或仅 Pen 也判 extra，未知完场不得仅凭 state=post 结算。"""
    name = str((ev or {}).get("statusName") or "").strip().upper()
    detail = str((ev or {}).get("statusDetail") or "").strip().lower()
    combined = (detail + " " + name.lower()).strip()
    if _is_void_match_status(combined):
        return "void"
    name_tokens = set(re.findall(r"[A-Z]+", name))
    detail_tokens = set(re.findall(r"[a-z]+", detail))
    if (name_tokens & {"PEN", "PENS", "AET", "EXTRA", "PENALTY"}
            or detail_tokens & _EXTRA_STATUS_TOKENS
            or "extra time" in detail or "after extra" in detail
            or "penalt" in detail):
        return "extra"
    if name in _FINAL_STATUS_NAMES or detail in _FINAL_STATUS_DETAILS:
        return "final"
    # 结构化名含 FINAL/FULL 且无加时点球标记：常规完场
    if "FINAL" in name_tokens or {"FULL", "TIME"} <= name_tokens:
        return "final"
    return "unknown"


def settle_ledger(espn_events):
    """刷新时自动结算：只动待结算条目（幂等），完场才结算，
    延期/取消记作废，比分查不到挂待结算。失败不拖垮面板。"""
    with _LEDGER_LOCK:
        entries = load_ledger()
        changed = False
        for entry in entries:
            if entry.get("result") in ("命中", "未中", "作废"):
                continue
            ev = _ledger_event(entry, espn_events or [])
            if not ev or ev.get("state") != "post":
                continue
            kind = _match_finish_kind(ev)
            if kind == "void":
                entry.update({"score": "—", "result": "作废", "return": None,
                              "settledAt": now_bj().strftime("%Y-%m-%d %H:%M:%S")})
                changed = True
                continue
            # 竞彩按90分钟结算：加时/点球场ESPN比分含加时进球，
            # 不自动结；未知完场状态同样挂起，绝不凭 post 猜结。
            if kind in ("extra", "unknown"):
                note = ("加时/点球场，需核90分钟比分后人工结算"
                        if kind == "extra"
                        else "完场状态未知，需核90分钟比分后人工结算")
                if entry.get("settleNote") != note:
                    entry["settleNote"] = note
                    changed = True
                continue
            try:
                hs, as_ = int(ev["homeScore"]), int(ev["awayScore"])
            except Exception:
                continue
            outcome = "主胜" if hs > as_ else "客胜" if hs < as_ else "平局"
            hit = entry.get("pick") == outcome
            if not entry.get("espnId"):
                entry["espnId"] = ev.get("espnId")   # 不覆写已有ID
            entry.update({
                "score": "%d-%d" % (hs, as_),
                "result": "命中" if hit else "未中",
                "return": round(100 * float(entry.get("sp") or 0), 2) if hit else 0,
                "settledAt": now_bj().strftime("%Y-%m-%d %H:%M:%S")})
            changed = True
        if changed:
            try:
                _save_ledger(entries)
            except Exception:
                pass
        return entries



# ---------------------------------------------------------------- V5.1 影子接入（第一阶段仅后台）
# 日更 B1 自主攻防 + A/A1/C 同场同时点记录，截点=开赛前6小时（cutoffAt 独立计算，
# 不复用 isPreCutoff）。截点前预存候选、截点后固定，漏锁不补录。独立记录表
# data/shadow_ledger.json 与原账本分离；对照页面第一阶段不开放（运行两周验收后
# 再议），300场只观察不作转正门槛。A1/C 权重为外盘训练，竞彩属跨市场迁移待
# 重新验证。影子全部异常隔离，绝不影响正式推荐/账本/21点。
SHADOW_COEF_FILE = os.path.join(DATA_DIR, "shadow_v51.json")
SHADOW_LEDGER_FILE = os.path.join(DATA_DIR, "shadow_ledger.json")
SHADOW_CAND_FILE = os.path.join(DATA_DIR, "shadow_candidates.json")
SHADOW_ELIG_FILE = os.path.join(DATA_DIR, "shadow_eligibility.json")
SHADOW_CUTOFF_HOURS = 6
SHADOW_SNAPSHOT_MAX_MIN = 15      # 候选快照距截点最长新鲜度
SHADOW_COEF_MAX_AGE_DAYS = 3      # 系数超过此年龄 B1/C 记缺失
SHADOW_COEF_STALE_HOURS = 48      # 系数生成超过此小时数标 b1Stale
SHADOW_TRAIN_LAG_STALE_DAYS = 7   # 训练数据滞后超过此天数标 b1Stale
_SHADOW_LOCK = threading.Lock()
_SHADOW_COEF = {"mtime": None, "data": None, "error": ""}
_SHADOW_LEAGUE_CODE = {
    "英超": "E0", "英冠": "E1", "英甲": "E2", "英乙": "E3",
    "英格兰全国联赛": "EC", "西甲": "SP1", "西乙": "SP2",
    "意甲": "I1", "意乙": "I2", "德甲": "D1", "德乙": "D2",
    "法甲": "F1", "法乙": "F2", "荷甲": "N1", "葡超": "P1",
    "比甲": "B1", "土超": "T1", "希超": "G1", "苏超": "SC0",
    "苏冠": "SC1", "苏甲": "SC2", "苏乙": "SC3", "奥甲": "AUT",
    "丹超": "DNK", "芬超": "FIN", "爱尔兰超": "IRL", "挪超": "NOR",
    "波兰超": "POL", "罗甲": "ROU", "俄超": "RUS", "瑞典超": "SWE",
    "瑞士超": "SWZ", "阿甲": "ARG", "巴甲": "BRA", "墨超": "MEX",
    "美职联": "USA", "中超": "CHN", "日职": "JPN",
}


def _shadow_load_coef():
    """热加载系数（mtime 变化才重读），sha256 校验失败保留旧版。"""
    try:
        mt = os.path.getmtime(SHADOW_COEF_FILE)
    except Exception:
        return _SHADOW_COEF["data"]
    if mt == _SHADOW_COEF["mtime"]:
        return _SHADOW_COEF["data"]
    try:
        with open(SHADOW_COEF_FILE, encoding="utf-8") as f:
            data = json.load(f)
        sha = data.pop("sha256", None)
        if sha:
            import hashlib as _hl
            canon = json.dumps(data, ensure_ascii=False, sort_keys=True)
            if _hl.sha256(canon.encode("utf-8")).hexdigest() != sha:
                raise ValueError("shadow coef sha256 mismatch")
        if not isinstance(data.get("leagues"), dict) or not data["leagues"]:
            raise ValueError("shadow coef leagues missing")
        _SHADOW_COEF.update(mtime=mt, data=data, error="")
    except Exception as exc:
        _SHADOW_COEF["error"] = str(exc)
        print("[天机] 影子系数加载失败，保留旧版: %r" % (exc,), flush=True)
    return _SHADOW_COEF["data"]


def _shadow_team(coef, league_code, cn_name, en_name):
    """中文/英文名 -> club_id。联赛内精确归一匹配，未映射/歧义返回 None 不猜。"""
    if not coef or not league_code:
        return None
    lg = (coef.get("leagues") or {}).get(league_code)
    if not lg:
        return None
    teams = lg.get("teams") or []
    cn_hit = (coef.get("cnMap") or {}).get(cn_name or "")
    if cn_hit and cn_hit in teams:
        return cn_hit
    cands = set()
    for raw in (en_name, CN2EN.get(cn_name or ""), _FD_ZH.get(cn_name or "")):
        if raw:
            cands.add(_fd_norm(raw))
    hits = [t for t in teams
            if _fd_norm(t.split("::", 1)[-1]) in cands]
    return hits[0] if len(hits) == 1 else None


def _shadow_pois_probs(lam_h, lam_a, maxg=15):
    """与离线 train_v51.pois_probs 同口径：截断矩阵归一后求三向概率。"""
    def pmf(lam):
        lam = max(float(lam), 1e-9)
        ps = [math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))
              for k in range(maxg + 1)]
        tot = sum(ps)
        return [p / tot for p in ps]
    ph, pa = pmf(lam_h), pmf(lam_a)
    p_home = sum(ph[h] * pa[a] for h in range(maxg + 1)
                 for a in range(h))
    p_draw = sum(ph[k] * pa[k] for k in range(maxg + 1))
    p_away = max(0.0, 1.0 - p_home - p_draw)
    tot = p_home + p_draw + p_away
    return {"home": p_home / tot, "draw": p_draw / tot,
            "away": p_away / tot}


def _shadow_softmax(feats, weights):
    """与离线 softmax_pred 同口径：class0 为参照类。"""
    logits = [0.0]
    for row in weights:
        logits.append(sum(float(w) * float(x) for w, x in zip(row, feats)))
    mx = max(logits)
    exps = [math.exp(v - mx) for v in logits]
    tot = sum(exps)
    return {"home": exps[0] / tot, "draw": exps[1] / tot,
            "away": exps[2] / tot}


def _shadow_freshness(coef, at=None, league_code=None):
    """B1 系数新鲜度：生成>48h 或训练数据滞后>7天标 stale（仍记录，
    summary 主对照剔除）；字段缺失无法核实同样标 stale 并注明原因。"""
    at = at or now_bj().replace(tzinfo=None)
    coef = coef or {}
    generated_raw = coef.get("generatedAt")
    generated = None
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            generated = datetime.strptime(str(generated_raw)[:19], fmt)
            break
        except Exception:
            continue
    if generated is None and coef.get("coefDate"):
        try:  # 只有日期时按当日 00:00 保守估龄
            generated = datetime.strptime(str(coef["coefDate"])[:10],
                                          "%Y-%m-%d")
            generated_raw = generated_raw or coef.get("coefDate")
        except Exception:
            generated = None
    coef_age_hours = (round((at - generated).total_seconds() / 3600.0, 2)
                      if generated is not None else None)
    # 逐联赛新鲜度（2026-12-30 Gemini阻断2）：联赛trainThrough优先，
    # 全局仅兜底。滞后>7天且(未采集/有未映射完场/窗口前缺口>7天)
    # 才stale；已采集且完整（冬歇无赛事）不因日期旧误杀。
    gap_present = bool(league_code and isinstance(
        (coef.get("leagueGaps") or {}).get(league_code), dict)
        and (coef.get("leagueGaps") or {}).get(league_code))
    gap = ((coef.get("leagueGaps") or {}).get(league_code) or {}) \
        if league_code else {}
    league_through = gap.get("trainThrough") or \
        ((coef.get("leagues") or {}).get(league_code) or {}).get(
            "trainThrough") if league_code else None
    train_through = league_through or coef.get("trainDataThrough")
    lag_days = None
    try:
        lag_days = (at.date() - datetime.strptime(
            str(train_through)[:10], "%Y-%m-%d").date()).days
    except Exception:
        lag_days = None
    unmapped = gap.get("cumulativeUnmappedMatches")
    if unmapped is None:
        unmapped = gap.get("unmappedMatches")  # 缺失=未知，不按0假装完整
    fetch_errors = gap.get("fetchErrors")
    # 完整性三态（Codex oss13）：complete 须有联赛报告、已采集、
    # 未映射数已知为0、无未解决抓取失败；incomplete=已知缺场；
    # 其余（缺报告/未采集/未映射未知/抓取失败无补查证明）=unknown，
    # unknown 与 incomplete 一样不进健康主对照池。
    if unmapped:
        completeness = "incomplete"
    elif (gap_present and gap.get("espnCollected") is True
            and unmapped == 0 and fetch_errors == []
            and league_through):
        completeness = "complete"
    else:
        completeness = "unknown"
    reasons = []
    if coef_age_hours is None:
        reasons.append("coef_generated_unknown")
    elif coef_age_hours > SHADOW_COEF_STALE_HOURS:
        reasons.append("coef_age_gt_48h")
    if lag_days is None:
        reasons.append("train_data_through_unknown")
    elif lag_days > SHADOW_TRAIN_LAG_STALE_DAYS:
        if not league_code:
            reasons.append("train_lag_gt_7d")
        elif gap.get("espnCollected") is not True:
            reasons.append("league_not_collected_lag_gt_7d")
        elif unmapped:
            reasons.append("league_unmapped_lag_gt_7d")
        elif (gap.get("preWindowGapDays") or 0) > 7:
            reasons.append("league_prewindow_gap_lag_gt_7d")
    completeness_reasons = []
    if league_code and not gap_present:
        completeness_reasons.append("league_gap_report_missing")
    if league_code and gap_present and gap.get("espnCollected") is not True:
        completeness_reasons.append("league_not_collected")
    if league_code and unmapped is None:
        completeness_reasons.append("league_unmapped_unknown")
    if fetch_errors:
        completeness_reasons.append("league_fetch_errors_unresolved")
    if league_code and not league_through:
        completeness_reasons.append("league_train_through_unknown")
    return {"trainDataThrough": train_through,
            "globalTrainDataThrough": coef.get("trainDataThrough"),
            "leagueCodeFreshness": league_code,
            "leagueTrainThrough": league_through,
            "leagueEspnCollected": gap.get("espnCollected"),
            "leagueUnmappedMatches": unmapped,
            "leagueCompleteness": completeness,
            "leagueIncomplete": (True if completeness == "incomplete"
                                 else False if completeness == "complete"
                                 else None),
            "leagueCompletenessReasons": completeness_reasons,
            # 三状态分离：新鲜/完整/可用。只有确认完整且不stale
            # 才进健康主对照池；unknown 不假装完整。
            "leagueHealthyEligible": (not reasons
                                      and completeness == "complete"),
            "coefGeneratedAt": generated_raw,
            "coefAgeHours": coef_age_hours,
            "trainDataLagDays": lag_days,
            "b1Stale": bool(reasons),
            "leagueStale": bool(reasons),
            "b1StaleReasons": reasons}


def shadow_predict(coef, m):
    """四模型同场预测。A=SP加法去水，A1=市场校准，B1=零赔率攻防，
    C=A1形式+B1两logλ。缺 SP 时 A/A1/C 为 None，B1 独立可算；
    队名未映射/联赛不支持/系数过期时 B1/C 为 None 并标原因。"""
    out = {"A": None, "A1": None, "B1": None, "C": None,
           "llh": None, "lla": None, "unmapped": [],
           "leagueCode": _SHADOW_LEAGUE_CODE.get(m.get("league") or ""),
           "coefVersion": (coef or {}).get("version"),
           "coefDate": (coef or {}).get("coefDate")}
    out.update(_shadow_freshness(coef, league_code=out["leagueCode"]))
    odds = m.get("odds") or {}
    a_probs = None
    if all((odds.get(k) or 0) > 1 for k in ("home", "draw", "away")):
        a_probs, payout = devig({k: odds[k] for k in
                                 ("home", "draw", "away")})
        if payout is not None and payout > 1:
            a_probs = None
    if a_probs and len(a_probs) == 3:
        out["A"] = {k: round(a_probs[k], 6)
                    for k in ("home", "draw", "away")}
    # B1：只读球队与赛前参数，不读赔率
    coef_age_ok = False
    if coef and coef.get("coefDate"):
        try:
            age = (now_bj().date() - datetime.strptime(
                coef["coefDate"], "%Y-%m-%d").date()).days
            coef_age_ok = age <= SHADOW_COEF_MAX_AGE_DAYS
            out["coefAgeDays"] = age
        except Exception:
            pass
    home_id = _shadow_team(coef, out["leagueCode"],
                           m.get("home"), m.get("homeEn"))
    away_id = _shadow_team(coef, out["leagueCode"],
                           m.get("away"), m.get("awayEn"))
    out["homeId"], out["awayId"] = home_id, away_id
    if not home_id:
        out["unmapped"].append(m.get("home"))
    if not away_id:
        out["unmapped"].append(m.get("away"))
    if coef and coef_age_ok and home_id and away_id:
        lg = coef["leagues"][out["leagueCode"]]
        teams, beta = lg["teams"], lg["beta"]
        t = len(teams)
        hi, ai = teams.index(home_id), teams.index(away_id)
        llh = beta[0] + beta[1] + beta[2 + hi] - beta[2 + t + ai]
        lla = beta[0] + beta[2 + ai] - beta[2 + t + hi]
        out["llh"], out["lla"] = round(llh, 8), round(lla, 8)
        b1 = _shadow_pois_probs(math.exp(llh), math.exp(lla))
        out["B1"] = {k: round(v, 6) for k, v in b1.items()}
    fusion = (coef or {}).get("fusion") or {}
    if out["A"] and fusion.get("W1"):
        feats = [1.0] + [math.log(max(out["A"][k], 1e-9))
                         for k in ("home", "draw", "away")]
        a1 = _shadow_softmax(feats, fusion["W1"])
        out["A1"] = {k: round(v, 6) for k, v in a1.items()}
        if out["B1"] and fusion.get("WC"):
            c = _shadow_softmax(feats + [out["llh"], out["lla"]],
                                fusion["WC"])
            out["C"] = {k: round(v, 6) for k, v in c.items()}
    return out


def _shadow_load_json(path, default):
    """文件不存在返回 default；存在但损坏返回 None（fail-closed 不覆写）。"""
    if not os.path.exists(path):
        return default
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return None


def _shadow_save_json(path, data):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
    if os.path.exists(path):
        try:
            import shutil, glob as _glob
            bak = path + ".bak-" + now_bj().strftime("%Y%m%d%H%M%S")
            shutil.copyfile(path, bak)
            for old in sorted(_glob.glob(path + ".bak-*"))[:-10]:
                os.remove(old)
        except Exception:
            pass
    os.replace(tmp, path)


def _shadow_settle(entries, espn_events):
    changed = False
    for e in entries:
        if e.get("status") != "pending":
            continue
        ev = _ledger_event(e, espn_events or [])
        if not ev or ev.get("state") != "post":
            continue
        kind = _match_finish_kind(ev)
        if kind == "void":
            e.update({"status": "void", "score": "—", "result": None,
                      "settledAt": now_bj().strftime("%Y-%m-%d %H:%M:%S")})
            changed = True
            continue
        if kind in ("extra", "unknown"):
            note = ("加时/点球场，需核90分钟比分后人工结算"
                    if kind == "extra"
                    else "完场状态未知，需核90分钟比分后人工结算")
            if e.get("settleNote") != note:
                e["settleNote"] = note
                changed = True
            continue
        try:
            hs, as_ = int(ev["homeScore"]), int(ev["awayScore"])
        except Exception:
            continue
        if not e.get("espnId"):
            e["espnId"] = ev.get("espnId")
        e.update({"status": "settled", "score": "%d-%d" % (hs, as_),
                  "result": "home" if hs > as_ else
                  "away" if hs < as_ else "draw",
                  "settledAt": now_bj().strftime("%Y-%m-%d %H:%M:%S")})
        changed = True
    return changed


def _shadow_parse_dt(raw):
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.strptime(str(raw)[:19], fmt)
        except Exception:
            continue
    return None


def shadow_tick(matches, espn_events):
    """每轮刷新调用（异常由调用方隔离）：截点前预存候选，截点后固定
    最后一条合格候选进独立记录表；漏锁登记原因不补录；自动结算。
    合格条件（逐场停售检查）：cutoff<buyEndTime 且候选快照距截点
    <=15分钟。概率候选与资格记录分离（Codex oss13）：截点前每轮
    更新 shadow_eligibility.json（最新停售/在售状态，即使停售下架
    不再生成预测也更新）；finalize 用截点前已收到的资格判定，
    提前停售的旧候选不得锁定。停售时间缺失单列 buy_end_unknown，
    与 cutoff_after_buy_end 分开统计。"""
    with _SHADOW_LOCK:
        coef = _shadow_load_coef()
        ledger = _shadow_load_json(SHADOW_LEDGER_FILE,
                                   {"entries": [], "missed": []})
        cands = _shadow_load_json(SHADOW_CAND_FILE, {})
        elig = _shadow_load_json(SHADOW_ELIG_FILE, {})
        if ledger is None or cands is None or elig is None or \
                not isinstance(ledger, dict) or \
                not isinstance(cands, dict) or \
                not isinstance(elig, dict):
            print("[天机] 影子记录文件损坏，影子暂停（不覆写）", flush=True)
            return {"paused": True}
        entries = ledger.setdefault("entries", [])
        missed = ledger.setdefault("missed", [])
        known = {e.get("key") for e in entries} | \
            {e.get("key") for e in missed}
        now = now_bj().replace(tzinfo=None)
        changed = cand_changed = elig_changed = False

        def finalize(meta, cand, cutoff, elig_rec=None):
            nonlocal changed
            # 资格以截点前已收到的最新记录为准；截点后才收到的
            # 更正不回写（防事后信息污染前瞻判定），但截点前已
            # 确认提前停售必须拦下旧候选。
            elig_rec = elig_rec or {}
            elig_at = _shadow_parse_dt(elig_rec.get("observedAt"))
            elig_known = elig_at is not None and elig_at <= cutoff
            cand_buy = _shadow_parse_dt((cand or {}).get("buyEndTime"))
            meta_buy = _shadow_parse_dt(meta.get("buyEndTime"))
            elig_buy = (_shadow_parse_dt(elig_rec.get("buyEndTime"))
                        if elig_known else None)
            known_buys = [b for b in (cand_buy, elig_buy) if b]
            buy_end = min(known_buys) if known_buys else meta_buy
            buy_end_raw = (elig_rec.get("buyEndTime")
                           if elig_known and elig_buy else
                           (cand or {}).get("buyEndTime")
                           or meta.get("buyEndTime"))
            pat = _shadow_parse_dt(
                (cand or {}).get("snapshotAt")
                or (cand or {}).get("predictedAt")) if cand else None
            if buy_end is None:
                reason = "buy_end_unknown"
            elif not cutoff < buy_end:
                reason = "cutoff_after_buy_end"
            elif elig_known and elig_rec.get("onSale") is False:
                reason = "sale_ended_before_cutoff"
            elif cand is None:
                reason = "no_precutoff_snapshot"
            elif pat is None or pat > cutoff:
                reason = "candidate_after_cutoff"
            elif (cutoff - pat).total_seconds() > \
                    SHADOW_SNAPSHOT_MAX_MIN * 60:
                reason = "stale_snapshot"
            else:
                reason = None
            if reason:
                missed.append({
                    "key": meta["key"], "saleDay": meta.get("saleDay"),
                    "code": meta.get("code"), "league": meta.get("league"),
                    "home": meta.get("home"), "away": meta.get("away"),
                    "kickoff": meta.get("kickoff"),
                    "buyEndTime": buy_end_raw,
                    "cutoffAt": cutoff.strftime("%Y-%m-%d %H:%M:%S"),
                    "snapshotAt": (cand or {}).get("snapshotAt")
                    or (cand or {}).get("predictedAt"),
                    "snapshotAgeMinAtCutoff": (
                        round((cutoff - pat).total_seconds() / 60.0, 1)
                        if pat is not None else None),
                    "b1Stale": (cand or {}).get("b1Stale"),
                    "eligibilityObservedAt": elig_rec.get("observedAt"),
                    "eligibilityOnSale": elig_rec.get("onSale"),
                    "reason": reason,
                    "registeredAt": now.strftime("%Y-%m-%d %H:%M:%S")})
            else:
                cand["status"] = "pending"
                cand["lockedAt"] = now.strftime("%Y-%m-%d %H:%M:%S")
                entries.append(cand)
            known.add(meta["key"])
            changed = True

        for m in matches or []:
            if not m.get("isJc"):
                continue
            kick = _shadow_parse_dt(m.get("kickoff"))
            if kick is None:
                continue
            cutoff = kick - timedelta(hours=SHADOW_CUTOFF_HOURS)
            key = "%s|%s" % (m.get("dayKey") or m.get("processDate") or "",
                             m.get("jcCode") or m.get("id") or "")
            if key in known:
                continue
            on_sale = (not m.get("isEnd")) and m.get("isActive") is not False
            buy_end = _shadow_parse_dt(m.get("buyEndTime"))
            if buy_end is not None and buy_end <= now:
                on_sale = False
            if now <= cutoff:
                # 资格记录每轮更新（停售/下架/改期也更新），与
                # 概率候选分离；finalize 只认截点前已收到的版本。
                elig[key] = {
                    "key": key, "saleDay": m.get("dayKey"),
                    "code": m.get("jcCode"), "league": m.get("league"),
                    "home": m.get("home"), "away": m.get("away"),
                    "kickoff": m.get("kickoff"),
                    "buyEndTime": m.get("buyEndTime"),
                    "onSale": bool(on_sale and m.get("state") == "pre"),
                    "isEnd": bool(m.get("isEnd")),
                    "isActive": m.get("isActive"),
                    "state": m.get("state"),
                    "cutoffAt": cutoff.strftime("%Y-%m-%d %H:%M:%S"),
                    "observedAt": now.strftime("%Y-%m-%d %H:%M:%S")}
                elig_changed = True
                if on_sale and m.get("state") == "pre":
                    pred = shadow_predict(coef, m)
                    cands[key] = {
                        "key": key, "saleDay": m.get("dayKey"),
                        "code": m.get("jcCode"), "league": m.get("league"),
                        "home": m.get("home"), "away": m.get("away"),
                        "homeEn": m.get("homeEn"), "awayEn": m.get("awayEn"),
                        "espnId": m.get("espnId"),
                        "kickoff": m.get("kickoff"),
                        "buyEndTime": m.get("buyEndTime"),
                        "cutoffAt": cutoff.strftime("%Y-%m-%d %H:%M:%S"),
                        "snapshotAt": now.strftime("%Y-%m-%d %H:%M:%S"),
                        "predictedAt": now.strftime("%Y-%m-%d %H:%M:%S"),
                        "probs": {k: pred[k] for k in
                                  ("A", "A1", "B1", "C")},
                        "llh": pred["llh"], "lla": pred["lla"],
                        "homeId": pred["homeId"], "awayId": pred["awayId"],
                        "unmapped": pred["unmapped"],
                        "leagueCode": pred["leagueCode"],
                        "coefVersion": pred["coefVersion"],
                        "coefDate": pred["coefDate"],
                        "coefAgeDays": pred.get("coefAgeDays"),
                        "coefGeneratedAt": pred.get("coefGeneratedAt"),
                        "coefAgeHours": pred.get("coefAgeHours"),
                        "trainDataThrough": pred.get("trainDataThrough"),
                        "trainDataLagDays": pred.get("trainDataLagDays"),
                        "b1Stale": pred.get("b1Stale"),
                        "leagueStale": pred.get("leagueStale"),
                        "leagueTrainThrough": pred.get("leagueTrainThrough"),
                        "leagueUnmappedMatches": pred.get(
                            "leagueUnmappedMatches"),
                        "leagueIncomplete": pred.get("leagueIncomplete"),
                        "leagueCompleteness": pred.get(
                            "leagueCompleteness"),
                        "leagueCompletenessReasons": pred.get(
                            "leagueCompletenessReasons"),
                        "leagueHealthyEligible": pred.get(
                            "leagueHealthyEligible"),
                        "b1StaleReasons": pred.get("b1StaleReasons"),
                        "status": "candidate",
                    }
                    cand_changed = True
                continue
            # 已过截点：只固定截点前合格候选，绝不事后补录
            cand = cands.pop(key, None)
            if cand is not None:
                cand_changed = True
            elig_rec = elig.pop(key, None)
            if elig_rec is not None:
                elig_changed = True
            finalize({"key": key, "saleDay": m.get("dayKey"),
                      "code": m.get("jcCode"), "league": m.get("league"),
                      "home": m.get("home"), "away": m.get("away"),
                      "kickoff": m.get("kickoff"),
                      "buyEndTime": m.get("buyEndTime")}, cand, cutoff,
                     elig_rec)
        # 场次停售下架后不在 matches 里：过截点的孤儿候选同样收尾，
        # 否则漏锁永远不登记、候选文件只增不减
        for key in list(cands.keys()):
            if key in known:
                cands.pop(key, None)
                cand_changed = True
                continue
            cand = cands.get(key) or {}
            cutoff = _shadow_parse_dt(cand.get("cutoffAt"))
            if cutoff is None:
                kick = _shadow_parse_dt(cand.get("kickoff"))
                cutoff = (kick - timedelta(hours=SHADOW_CUTOFF_HOURS)
                          if kick is not None else None)
            if cutoff is None or now <= cutoff:
                continue
            cands.pop(key, None)
            cand_changed = True
            elig_rec = elig.pop(key, None)
            if elig_rec is not None:
                elig_changed = True
            finalize({"key": key, "saleDay": cand.get("saleDay"),
                      "code": cand.get("code"),
                      "league": cand.get("league"),
                      "home": cand.get("home"), "away": cand.get("away"),
                      "kickoff": cand.get("kickoff"),
                      "buyEndTime": cand.get("buyEndTime")}, cand, cutoff,
                     elig_rec)
        # 只有资格记录、无候选的场次（停售下架后消失）过截点同样
        # 登记漏锁，不让应锁场次从分母里消失
        for key in list(elig.keys()):
            if key in known:
                elig.pop(key, None)
                elig_changed = True
                continue
            rec = elig.get(key) or {}
            cutoff = _shadow_parse_dt(rec.get("cutoffAt"))
            if cutoff is None or now <= cutoff:
                continue
            elig.pop(key, None)
            elig_changed = True
            finalize({"key": key, "saleDay": rec.get("saleDay"),
                      "code": rec.get("code"),
                      "league": rec.get("league"),
                      "home": rec.get("home"), "away": rec.get("away"),
                      "kickoff": rec.get("kickoff"),
                      "buyEndTime": rec.get("buyEndTime")}, None, cutoff,
                     rec)
        if _shadow_settle(entries, espn_events):
            changed = True
        if changed:
            _shadow_save_json(SHADOW_LEDGER_FILE, ledger)
        if cand_changed:
            _shadow_save_json(SHADOW_CAND_FILE, cands)
        if elig_changed:
            _shadow_save_json(SHADOW_ELIG_FILE, elig)
        return {"entries": len(entries), "missed": len(missed),
                "candidates": len(cands),
                "coefVersion": (coef or {}).get("version")}


def shadow_summary():
    """后台统计（第一阶段不进 /api/panel、不开放页面）。主对照
    （models/common）只算健康样本：b1Stale=False 且
    leagueIncomplete=False（新鲜且完整才可用；incomplete 联赛
    如比甲隔离单报，旧条目完整性未知同样剔除）；stale 与旧条目
    新鲜度未知一并剔除并单报计数，全覆盖口径另列
    modelsFull/commonFull/coverage.full。共同场次口径，样本不足
    如实标；300场只观察不作转正门槛。"""
    ledger = _shadow_load_json(SHADOW_LEDGER_FILE,
                               {"entries": [], "missed": []})
    if ledger is None:
        return {"paused": True}
    entries = ledger.get("entries") or []
    done = [e for e in entries if e.get("status") == "settled"
            and e.get("result") in ("home", "draw", "away")]
    def _is_healthy(e):
        return (e.get("b1Stale") is False
                and e.get("leagueIncomplete") is False
                and e.get("leagueCompleteness") == "complete"
                and e.get("leagueHealthyEligible") is True)
    healthy_done = [e for e in done if _is_healthy(e)]
    incomplete_done = [e for e in done
                       if e.get("leagueIncomplete") is True]
    unknown_incomplete_done = [e for e in done
                               if e.get("leagueIncomplete") is not True
                               and e.get("leagueIncomplete") is not False]
    stale_done = [e for e in done if e.get("b1Stale") is True]
    unknown_done = [e for e in done
                    if e.get("b1Stale") is not True
                    and e.get("b1Stale") is not False]

    def _models(rows_done):
        models = {}
        for name in ("A", "A1", "B1", "C"):
            rows = [e for e in rows_done
                    if (e.get("probs") or {}).get(name)]
            if not rows:
                models[name] = {"n": 0}
                continue
            ll = brier = hits = 0.0
            trig = trig_draw = draws = 0
            for e in rows:
                p = e["probs"][name]
                y = e["result"]
                ll += -math.log(max(p.get(y) or 0, 1e-12))
                brier += sum((p[k] - (1 if k == y else 0)) ** 2
                             for k in ("home", "draw", "away"))
                hits += 1 if max(p, key=p.get) == y else 0
                if y == "draw":
                    draws += 1
                if (p.get("draw") or 0) >= 0.28:
                    trig += 1
                    trig_draw += 1 if y == "draw" else 0
            models[name] = {
                "n": len(rows), "logLoss": round(ll / len(rows), 6),
                "brier": round(brier / len(rows), 6),
                "hitRate": round(hits / len(rows), 4),
                "drawTrig": trig,
                "drawTrigRate": (round(trig_draw / trig, 4)
                                 if trig else None),
                "drawCoverage": (round(trig_draw / draws, 4)
                                 if draws else None),
            }
        return models

    def _pair(rows_done):
        common = [e for e in rows_done
                  if all((e.get("probs") or {}).get(k)
                         for k in ("A", "A1", "B1", "C"))]
        if not common:
            return None

        def _ll(e, name):
            return -math.log(max(e["probs"][name].get(e["result"]) or 0,
                                 1e-12))
        return {"n": len(common),
                "a1MinusC": round(sum(_ll(e, "A1") - _ll(e, "C")
                                      for e in common) / len(common), 6),
                "aMinusC": round(sum(_ll(e, "A") - _ll(e, "C")
                                     for e in common) / len(common), 6)}

    def _coverage(rows_entries, rows_done):
        b1 = sum(1 for e in rows_entries
                 if (e.get("probs") or {}).get("B1"))
        return {"locked": len(rows_entries), "settled": len(rows_done),
                "b1": b1,
                "coverageB1": (round(b1 / len(rows_entries), 4)
                               if rows_entries else None)}

    healthy_entries = [e for e in entries if _is_healthy(e)]
    missed_rows = ledger.get("missed") or []
    missed_by_reason = {}
    for e in missed_rows:
        r = e.get("reason") or "unknown"
        missed_by_reason[r] = missed_by_reason.get(r, 0) + 1
    coef = _shadow_load_coef()
    fresh = _shadow_freshness(coef)
    cov_full = _coverage(entries, done)
    cov_healthy = _coverage(healthy_entries, healthy_done)
    # 有效覆盖率（Codex oss13）：分母=全部应锁合资格场次
    # （已锁定 + 技术漏锁），不以已锁定为分母自证100%。
    # 停售/停售未知属不可评估，单列不进分母。
    _tech_reasons = {"no_precutoff_snapshot", "stale_snapshot",
                     "candidate_after_cutoff"}
    _uneval_reasons = {"cutoff_after_buy_end", "buy_end_unknown",
                       "sale_ended_before_cutoff"}
    technical_missed = sum(1 for e in missed_rows
                           if e.get("reason") in _tech_reasons)
    unevaluable = sum(1 for e in missed_rows
                      if e.get("reason") in _uneval_reasons)
    eligible_total = len(entries) + technical_missed
    healthy_b1 = sum(1 for e in healthy_entries
                     if (e.get("probs") or {}).get("B1"))
    healthy_b1c = sum(1 for e in healthy_entries
                      if (e.get("probs") or {}).get("B1")
                      and (e.get("probs") or {}).get("C"))
    effective = {
        "eligibleTotal": eligible_total,
        "locked": len(entries),
        "technicalMissed": technical_missed,
        "unevaluable": unevaluable,
        "healthyB1": healthy_b1,
        "healthyB1C": healthy_b1c,
        "coverageHealthyB1": (round(healthy_b1 / eligible_total, 4)
                              if eligible_total else None),
        "coverageHealthyB1C": (round(healthy_b1c / eligible_total, 4)
                               if eligible_total else None),
        "note": "分母=已锁定+技术漏锁；停售/停售未知不可评估单列",
    }
    return {"locked": len(entries), "settled": len(done),
            "settledHealthy": len(healthy_done),
            "settledIncomplete": len(incomplete_done),
            "settledUnknownIncomplete": len(unknown_incomplete_done),
            "settledStale": len(stale_done),
            "settledUnknownFreshness": len(unknown_done),
            "pending": sum(1 for e in entries
                           if e.get("status") == "pending"),
            "missed": len(missed_rows),
            "missedByReason": missed_by_reason,
            "coverageB1": cov_full["coverageB1"],
            "coverageB1Healthy": cov_healthy["coverageB1"],
            "coverage": {"healthy": cov_healthy, "full": cov_full,
                         "effective": effective,
                         "lockedScopeNote": "healthy/full为已锁定内"
                                            "B1可用率，有效覆盖率看"
                                            "coverage.effective"},
            "mainScope": "healthy_only_excl_stale_incomplete_and_unknown",
            "models": _models(healthy_done), "common": _pair(healthy_done),
            "modelsFull": _models(done), "commonFull": _pair(done),
            "coefVersion": (coef or {}).get("version"),
            "coefDate": (coef or {}).get("coefDate"),
            "coefGeneratedAt": fresh["coefGeneratedAt"],
            "coefAgeHours": fresh["coefAgeHours"],
            "trainDataThrough": fresh["trainDataThrough"],
            "trainDataLagDays": fresh["trainDataLagDays"],
            "b1Stale": fresh["b1Stale"],
            "b1StaleReasons": fresh["b1StaleReasons"],
            "note": "第一阶段后台记录；主对照剔除b1Stale、leagueIncomplete"
                    "与新鲜度/完整性未知旧条目，"
                    "全覆盖另列modelsFull/commonFull；A1/C跨市场迁移待重新"
                    "验证；300场只观察不作转正门槛"}


def _mapping_alerts(matches):
    """开售前置映射校验（后台字段，不进展示）：未开赛未停售的竞彩场，
    espnId 空或支持联赛 B1 队名未映射列 unmappedAlerts，提前暴露
    好在截点前补映射；B1 不支持的联赛单列 unsupported，不混告警。"""
    coef = _shadow_load_coef()
    leagues = (coef or {}).get("leagues") or {}
    now = now_bj().replace(tzinfo=None)
    alerts, unsupported = [], []
    for m in matches or []:
        if not m.get("isJc"):
            continue
        if m.get("state") not in (None, "", "pre"):
            continue
        if m.get("isEnd") or m.get("isActive") is False:
            continue
        buy_end = _shadow_parse_dt(m.get("buyEndTime"))
        if buy_end is not None and buy_end <= now:
            continue
        league = m.get("league")
        code = _SHADOW_LEAGUE_CODE.get(league or "")
        supported = bool(code and code in leagues)
        reasons, unmapped_teams = [], []
        if not m.get("espnId"):
            reasons.append("espn_unmatched")
        if supported:
            if not _shadow_team(coef, code, m.get("home"),
                                m.get("homeEn")):
                unmapped_teams.append(m.get("home"))
            if not _shadow_team(coef, code, m.get("away"),
                                m.get("awayEn")):
                unmapped_teams.append(m.get("away"))
            if unmapped_teams:
                reasons.append("b1_team_unmapped")
        base = {"saleDay": m.get("dayKey"), "code": m.get("jcCode"),
                "league": league, "leagueCode": code,
                "home": m.get("home"), "away": m.get("away"),
                "homeEn": m.get("homeEn"), "awayEn": m.get("awayEn"),
                "espnId": m.get("espnId"), "kickoff": m.get("kickoff"),
                "buyEndTime": m.get("buyEndTime")}
        if reasons:
            alerts.append(dict(base, reasons=reasons,
                               unmappedTeams=unmapped_teams))
        if not supported:
            unsupported.append(dict(
                base, espnUnmatched=not m.get("espnId"),
                reason=("coef_league_missing" if code
                        else "league_unsupported")))
    return alerts, unsupported


def _data_quality(matches, ledger_entries, errors, fetch_stats=None):
    """轻量数据质量监控（后台统计，不新增展示）：缺失/重复/错配/采集。"""
    jc = [m for m in matches if m.get("isJc")]
    ids = [str(m.get("id")) for m in matches]
    espn_ids = [str(e.get("espnId")) for e in ledger_entries if e.get("espnId")]
    settled = [e for e in ledger_entries if e.get("result") in ("命中", "未中")]
    unmapped_alerts, unsupported = _mapping_alerts(matches)
    return {
        "jcTotal": len(jc),
        "oddsIncomplete": sum(1 for m in jc if m.get("oddsIncomplete")),
        "oddsMissing": sum(1 for m in jc if not m.get("odds")),
        "espnUnmatched": sum(1 for m in jc if not m.get("espnId")),
        "unmappedAlerts": unmapped_alerts,
        "unmappedAlertCount": len(unmapped_alerts),
        "unsupportedLeagues": unsupported,
        "unsupportedLeagueCount": len(unsupported),
        "unsupportedLeagueNames": sorted({u["league"] for u in unsupported
                                           if u.get("league")}),
        "dupMatchIds": len(ids) - len(set(ids)),
        "ledgerTotal": len(ledger_entries), "ledgerSettled": len(settled),
        "ledgerDupEspnIds": len(espn_ids) - len(set(espn_ids)),
        "fetchErrors": len(errors or []),
        # 真实采集成功率（2026-12-23评审④）：尝试/成功计数，非文件解析率
        "collectAttempts": (fetch_stats or {}).get("attempts"),
        "collectSuccesses": (fetch_stats or {}).get("successes"),
        "collectSuccessRate": (
            round(fetch_stats["successes"] / fetch_stats["attempts"], 4)
            if fetch_stats and fetch_stats.get("attempts") else None),
        # collectAttempts 为单次刷新尝试数（固定176=500四页+ESPN172），
        # 不是累计；累计看下面三项（进程启动以来，cnmap3新增）
        "collectScope": "perRefresh",
        "collectAttemptsTotal": (fetch_stats or {}).get("totalAttempts"),
        "collectSuccessesTotal": (fetch_stats or {}).get("totalSuccesses"),
        "collectRefreshes": (fetch_stats or {}).get("refreshes"),
    }


_COLLECT_TOTALS = {"attempts": 0, "successes": 0, "refreshes": 0}


def build_panel():
    """抓取双源并组装面板数据。任一源失败都尽量降级，全部失败抛异常。"""
    errors = []
    jc_matches = {}
    fetch_stats = {"attempts": 0, "successes": 0}
    try:
        fetch_stats["attempts"] += 1
        _main_html = fetch_text_gbk(URL_500_MAIN)
        fetch_stats["successes"] += 1
        jc_matches = parse_500(_main_html)
        if not jc_matches and "暂无赛事信息" not in _main_html \
                and "总 0 场比赛" not in _main_html:
            # 页面明示暂无赛事（如圣诞休赛期真无在售）不算抓取故障，不报错
            errors.append("500竞彩主页未解析到场次（可能被拦截或页面改版）")
    except Exception as exc:
        errors.append("500竞彩主页抓取失败: %s" % exc)
    if jc_matches:
        for url, label in ((URL_500_BF, "比分"), (URL_500_JQS, "总进球"),
                           (URL_500_BQC, "半全场")):
            try:
                fetch_stats["attempts"] += 1
                extra = parse_500(fetch_text_gbk(url))
                fetch_stats["successes"] += 1
                for fid, em in extra.items():
                    if fid in jc_matches:
                        for key in ("scoreOdds", "goalOdds", "halfOdds"):
                            if em.get(key):
                                jc_matches[fid][key] = em[key]
            except Exception as exc:
                errors.append("500%s页抓取失败: %s" % (label, exc))

    espn_events, espn_errors = fetch_espn()
    errors.extend(espn_errors)
    fetch_stats["attempts"] += _ESPN_FETCH_STATS["attempts"]
    fetch_stats["successes"] += _ESPN_FETCH_STATS["successes"]
    _COLLECT_TOTALS["attempts"] += fetch_stats["attempts"]
    _COLLECT_TOTALS["successes"] += fetch_stats["successes"]
    _COLLECT_TOTALS["refreshes"] += 1
    fetch_stats.update(totalAttempts=_COLLECT_TOTALS["attempts"],
                       totalSuccesses=_COLLECT_TOTALS["successes"],
                       refreshes=_COLLECT_TOTALS["refreshes"])
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        with open(COLLECT_STATS_FILE, "a", encoding="utf-8") as _fh:
            _fh.write(json.dumps(
                {"ts": now_bj().strftime("%Y-%m-%d %H:%M:%S"),
                 "attempts": fetch_stats["attempts"],
                 "successes": fetch_stats["successes"],
                 "errors": len(errors)}, ensure_ascii=False) + "\n")
    except Exception:
        pass

    if not jc_matches and not espn_events:
        raise RuntimeError("双源均抓取失败: " + "; ".join(errors))

    today = now_bj().date()
    tomorrow = today + timedelta(days=1)
    used, matches = set(), []

    for jc in jc_matches.values():
        # 对齐体彩销售安排：全部在售销售日都展示（周末常提前多日开售），
        # 只剔除已停售的旧销售日场次
        try:
            pdate = datetime.strptime(jc["processDate"], "%Y-%m-%d").date()
        except Exception:
            pdate = today
        try:
            buy_end = datetime.strptime(jc["buyEndTime"],
                                        "%Y-%m-%d %H:%M:%S")
        except Exception:
            buy_end = None
        if pdate < today and not (buy_end and buy_end > now_bj().replace(tzinfo=None)):
            continue
        jc["dayKey"] = jc["processDate"]
        jc["kickoff"] = "%s %s" % (jc["matchDate"], jc["matchTime"])
        ev = match_espn(jc, espn_events, used)
        if ev:
            used.add(ev["espnId"])
            jc.update({
                "espnId": ev["espnId"],
                "statusDetail": ev.get("statusDetail", ""),
                "liveEvents": ev.get("liveEvents", []),
                "liveStats": ev.get("liveStats", {}),
                "homeEn": ev["homeEn"], "awayEn": ev["awayEn"],
                "venueCity": ev.get("venueCity",""), "venueCountry": ev.get("venueCountry",""),
                "homeLoc": ev.get("homeLoc",""), "awayLoc": ev.get("awayLoc",""),
                "homeForm": ev["homeForm"], "awayForm": ev["awayForm"],
                "homeRecord": ev["homeRecord"],
                "awayRecord": ev["awayRecord"],
                "refOdds": ev["refOdds"], "overUnder": ev["overUnder"],
                "overOdds": ev["overOdds"], "underOdds": ev["underOdds"],
                "state": ev["state"], "clock": ev["clock"],
                "homeScore": ev["homeScore"], "awayScore": ev["awayScore"],
            })
        else:
            try:
                _kt = datetime.strptime(jc["kickoff"], "%Y-%m-%d %H:%M")
                _st = "pre" if _kt > now_bj().replace(tzinfo=None) else "in"
            except Exception:
                _st = "pre"
            jc.update({"espnId": None, "statusDetail": "",
                       "liveEvents": [], "liveStats": {},
                       "homeEn": "", "awayEn": "", "homeForm": "",
                       "awayForm": "", "homeRecord": "", "awayRecord": "",
                       "refOdds": None, "state": _st, "clock": "",
                       "homeScore": None, "awayScore": None})
        matches.append(enrich(jc, ev))

    # ESPN 参考场次（非竞彩在售，明确标注不能照此出票）
    for ev in espn_events:
        if ev["espnId"] in used:
            continue
        day = ev["kickoffBj"].date()
        if not (today <= day <= today + timedelta(days=3)):
            continue
        if not any((ev["refOdds"] or {}).values()):
            continue
        m = {
            "id": "ref-" + str(ev["espnId"]), "espnId": ev["espnId"],
            "statusDetail": ev.get("statusDetail", ""),
            "liveEvents": ev.get("liveEvents", []),
            "liveStats": ev.get("liveStats", {}),
            "isJc": False, "jcCode": "",
            "league": ev["note"] or "参考场次",
            "home": ev["homeEn"], "away": ev["awayEn"],
            "homeEn": ev["homeEn"], "awayEn": ev["awayEn"],
            "venueCity": ev.get("venueCity",""), "venueCountry": ev.get("venueCountry",""),
            "homeLoc": ev.get("homeLoc",""), "awayLoc": ev.get("awayLoc",""),
            "homeRank": None, "awayRank": None,
            "dayKey": day.isoformat(),
            "kickoff": ev["kickoffBj"].strftime("%Y-%m-%d %H:%M"),
            "buyEndTime": "", "handicap": 0, "isActive": False,
            "singleSpf": False, "singleBf": False,
            "odds": ev["refOdds"], "handicapOdds": {}, "scoreOdds": {},
            "goalOdds": {}, "halfOdds": {}, "refOdds": None,
            "homeForm": ev["homeForm"], "awayForm": ev["awayForm"],
            "homeRecord": ev["homeRecord"], "awayRecord": ev["awayRecord"],
            "overUnder": ev["overUnder"], "overOdds": ev["overOdds"],
            "underOdds": ev["underOdds"], "state": ev["state"],
            "clock": ev["clock"], "homeScore": ev["homeScore"],
            "awayScore": ev["awayScore"],
        }
        matches.append(enrich(m, ev))

    try:
        ledger_entries = settle_ledger(espn_events)
    except Exception:
        ledger_entries = load_ledger()
    try:
        shadow_tick(matches, espn_events)   # V5.1影子后台记录，异常隔离
    except Exception as _shadow_exc:
        print("[天机] 影子记录异常（不影响正式面板）: %r" % (_shadow_exc,),
              flush=True)
    matches.sort(key=lambda m: (m["dayKey"], not m["isJc"],
                                m.get("jcCode") or "", m["kickoff"]))
    try:
        fill_cup_standings(matches)
        signal_coverage = attach_signals(matches)
    except Exception:
        signal_coverage = {}
    # 今日主推票：同一销售日内锁定不随刷新乱跳。
    # 规则：竞彩在售信心>=4星优先；竞彩无高信心才用参考盘高信心；
    # 都不高时仍取竞彩。池内按信心、概率、开赛时间、编号确定性排序，
    # 选定后写入 hero_pin.json 锁定，场次开赛/停售后才重选。
    sale_days = sorted({m["dayKey"] for m in matches if m["isJc"]})
    hero_day = sale_days[0] if sale_days else today.isoformat()
    _now = now_bj().replace(tzinfo=None)
    def _pre_sale(m):
        """主推/价值榜候选：未停售且未开赛（2026-12-22评审③；
        2026-12-23评审②补 isEnd/isActive 与时间解析失败不通过）。"""
        if m.get("state") != "pre":
            return False
        if m.get("isJc") and (m.get("isEnd") or m.get("isActive") is False):
            return False
        for key in ("buyEndTime", "kickoff"):
            v = m.get(key)
            if v:
                t = None
                for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
                    try:
                        t = datetime.strptime(str(v)[:19], fmt)
                        break
                    except Exception:
                        continue
                if t is None or t <= _now:
                    return False
        return True
    cands = [m for m in matches
             if m["dayKey"] == hero_day and _pre_sale(m)
             and m.get("pick") and not m.get("oddsIncomplete")]

    def hero_key(m):
        prob = (m.get("probs") or {}).get(m.get("pick")) or 0
        return (-(m.get("confidence") or 0), -prob,
                m.get("kickoff") or "", str(m.get("id")))

    jc_c = sorted([m for m in cands if m["isJc"]], key=hero_key)
    ref_c = sorted([m for m in cands if not m["isJc"]], key=hero_key)
    if jc_c and (jc_c[0].get("confidence") or 0) >= 4:
        pool = jc_c
    elif ref_c and (ref_c[0].get("confidence") or 0) >= 4:
        pool = ref_c
    else:
        pool = jc_c or ref_c
    hero_id = None
    pin_file = os.path.join(DATA_DIR, "hero_pin.json")
    try:
        with open(pin_file, encoding="utf-8") as fh:
            pin = json.load(fh)
        if pin.get("day") == hero_day and \
                any(m["id"] == pin.get("id") for m in cands):
            hero_id = pin["id"]
    except Exception:
        pass
    if hero_id is None and pool:
        hero_id = pool[0]["id"]
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            with open(pin_file, "w", encoding="utf-8") as fh:
                json.dump({"day": hero_day, "id": hero_id}, fh)
        except Exception:
            pass
    value_cands = [m for m in matches if m["isJc"] and _pre_sale(m)
                   and m.get("modelBestEdge")]
    value_cands.sort(key=lambda m: -m["modelBestEdge"]["edge"])
    value_board = [{
        "id": m["id"], "jcCode": m.get("jcCode"), "home": m["home"],
        "away": m["away"], "key": m["modelBestEdge"]["key"],
        "label": m["modelBestEdge"]["label"],
        "odds": (m.get("odds") or {}).get(m["modelBestEdge"]["key"]),
        "edge": m["modelBestEdge"]["edge"],
        "confidence": m.get("confidence") or 1,
    } for m in value_cands[:3]]
    return {
        "panelVersion": PANEL_VERSION,
        "valueBoard": value_board,
        "heroId": hero_id, "heroDay": hero_day,
        "fetchedAt": now_bj().strftime("%Y-%m-%d %H:%M:%S"),
        "fetchedTs": time.time(),
        "today": today.isoformat(), "tomorrow": tomorrow.isoformat(),
        "saleDays": sorted({m["dayKey"] for m in matches if m["isJc"]}),
        "days": sorted({m["dayKey"] for m in matches}),
        "jcCount": sum(1 for m in matches if m["isJc"]),
        "refCount": sum(1 for m in matches if not m["isJc"]),
        "espnCount": len(espn_events),
        "signalCoverage": signal_coverage,
        "dataQuality": _data_quality(matches, ledger_entries, errors, fetch_stats),
        "ledger": ledger_entries,
        "ledgerSummary": ledger_summary(ledger_entries),
        "errors": errors,
        "matches": matches,
    }


# ---------------------------------------------------------------- 缓存与刷新
class PanelStore:
    def __init__(self):
        self.lock = threading.Lock()
        self.data = None
        self.last_error = ""
        self.last_attempt = 0
        self.refreshing = False
        self._last_snapshot_ts = None
        _load_first_probs()
        self._load_cache()

    def _load_cache(self):
        try:
            with open(CACHE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            # 旧版缓存不混入新版（2026-12-23评审⑥）：版本不一致丢弃重抓
            self.data = data if data.get("panelVersion") == PANEL_VERSION else None
        except Exception:
            self.data = None

    def _save_cache(self):
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            tmp = CACHE_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.data, f, ensure_ascii=False)
            os.replace(tmp, CACHE_FILE)
        except Exception:
            pass

    def age(self):
        if not self.data:
            return None
        return time.time() - float(self.data.get("fetchedTs") or 0)

    def refresh(self, wait=False):
        with self.lock:
            if self.refreshing:
                thread = None
            else:
                self.refreshing = True
                thread = threading.Thread(target=self._do_refresh,
                                          daemon=True)
                thread.start()
        if wait and thread:
            thread.join(timeout=60)
        return thread

    def _do_refresh(self):
        try:
            self.last_attempt = time.time()
            data = build_panel()
            with self.lock:
                self.data = data
                self.last_error = ""
                snap = data.get("fetchedTs") != self._last_snapshot_ts
                if snap:
                    self._last_snapshot_ts = data.get("fetchedTs")
            self._save_cache()
            if snap:
                append_snapshots(data)   # 数据采集，失败不影响面板
                append_signals(data)     # 公开信号影子记录
        except Exception as exc:
            with self.lock:
                self.last_error = str(exc)      # 保留旧缓存，不白屏
        finally:
            with self.lock:
                self.refreshing = False

    def snapshot(self):
        age = self.age()
        if age is None:
            self.refresh()                      # 无缓存时等首次抓取完成
            deadline = time.time() + 60
            while self.data is None and time.time() < deadline:
                with self.lock:
                    busy = self.refreshing
                if not busy:
                    break
                time.sleep(0.3)
        elif age > STALE_SEC:
            self.refresh()                      # 过期后台更新，先给旧数据
        with self.lock:
            data = dict(self.data) if self.data else {
                "fetchedAt": "", "fetchedTs": 0, "matches": [],
                "jcCount": 0, "refCount": 0, "espnCount": 0, "errors": [],
                "today": now_bj().date().isoformat(),
                "tomorrow": (now_bj().date()
                             + timedelta(days=1)).isoformat(),
            }
            try:
                _entries = load_ledger()
                data["ledger"] = _entries
                data["ledgerSummary"] = ledger_summary(_entries)
            except Exception:
                pass
            # payload瘦身：参考场次裁剪前端不用字段，影子信号已落盘signals.jsonl
            _ms=[]
            for _m in data.get("matches",[]):
                _m=dict(_m)
                _m.pop("signals",None); _m.pop("modelEdge",None); _m.pop("modelProbsV3",None); _m.pop("modelProbsV4",None); _m.pop("modelProbsV4Version",None)
                _m.pop("venueCity",None); _m.pop("venueCountry",None)
                if not _m.get("isJc"):
                    _m.pop("valueTip",None)
                    if _m.get("scorePred"): _m["scorePred"]=_m["scorePred"][:3]
                    if _m.get("explain"): _m["explain"]=_m["explain"][:2]
                _ms.append({k:v for k,v in _m.items() if v not in (None,"",[],{}) or k in ("odds","probs")})
            data["matches"]=_ms
            data.pop("dataQuality", None)      # 后台字段不进公开 payload
            data.pop("signalCoverage", None)
            data["panelVersion"] = data.get("panelVersion") or PANEL_VERSION
            data["lastError"] = self.last_error
            data["refreshing"] = self.refreshing
            data["ageSec"] = int(self.age() or 0)
            return data


STORE = PanelStore()

_LIVE_CACHE = {"ts": 0, "data": None}
_LIVE_LEAGUE_CACHE = {"ts": 0, "events": []}
_LIVE_LOCK = threading.Lock()


_SHOTS_CACHE = {}
def _fetch_shots(ev):
    """ESPN summary commentary 含射门坐标(起点fieldPosition/落点fieldPosition2,进攻方向归一向右)。"""
    eid = str(ev.get("espnId") or "")
    now = time.time()
    hit = _SHOTS_CACHE.get(eid)
    if hit and now - hit[0] < 60:
        return hit[1]
    shots = []
    try:
        d = _get_json("https://site.api.espn.com/apis/site/v2/sports/soccer/all/summary?event=%s" % eid)
        comps = ((d.get("header") or {}).get("competitions") or [{}])[0].get("competitors") or []
        home_name = next((c["team"].get("displayName") or "" for c in comps if c.get("homeAway") == "home"), "")
        for cm in d.get("commentary") or []:
            pl = cm.get("play") or {}
            t = (pl.get("type") or {}).get("type") or ""
            if not (t.startswith("shot") or t.startswith("goal") or t in ("own-goal", "penalty---saved", "penalty---scored")):
                continue
            if pl.get("fieldPositionX") is None:
                continue
            shots.append({
                "clock": (pl.get("clock") or {}).get("displayValue") or "",
                "side": "home" if (pl.get("team") or {}).get("displayName") == home_name else "away",
                "goal": bool(pl.get("scoringPlay")) or t.startswith("goal"),
                "x": pl["fieldPositionX"], "y": pl.get("fieldPositionY", 50),
                "x2": pl.get("fieldPosition2X", 100), "y2": pl.get("fieldPosition2Y", 50),
            })
    except Exception:
        shots = hit[1] if hit else []
    _SHOTS_CACHE[eid] = (now, shots)
    return shots


def fetch_live():
    """直播轻量接口：ESPN 总表 15 秒缓存；竞彩联赛补抓 60 秒缓存合并，
    避免 54 个联赛每 15 秒全抓打爆 ESPN。失败保留旧数据，沙盘不消失。"""
    now = time.time()
    with _LIVE_LOCK:
        if _LIVE_CACHE["data"] is not None and now - _LIVE_CACHE["ts"] < 15:
            return _LIVE_CACHE["data"]
    evs, _ = _fetch_espn_events(_espn_urls((-1, 0)))
    with _LIVE_LOCK:
        league_fresh = now - _LIVE_LEAGUE_CACHE["ts"] < 60
        league_evs = list(_LIVE_LEAGUE_CACHE["events"])
    if not league_fresh:
        try:
            fresh, _ = _fetch_espn_events(
                [u for u in _espn_urls(_live_league_deltas(), leagues=True)
                 if "/all/" not in u])
            if fresh:
                league_evs = fresh
                with _LIVE_LOCK:
                    _LIVE_LEAGUE_CACHE.update(ts=now, events=fresh)
        except Exception:
            pass  # 补抓失败用旧联赛数据，不清空沙盘
    seen = {e["espnId"] for e in evs}
    evs = evs + [e for e in league_evs if e["espnId"] not in seen]
    if not evs:
        # 圣诞等无赛日 ESPN 昨/今两天总表为空：补抓明日赛程，
        # 避免一直返回多日前的旧缓存、直播更新时间冻结（2026-12-25 维护）
        try:
            evs, _ = _fetch_espn_events(_espn_urls((1,)))
        except Exception:
            evs = []
    out = [{
        "espnId": ev["espnId"], "state": ev["state"],
        "home": ev.get("homeEn", ""), "away": ev.get("awayEn", ""),
        "league": ev.get("note") or "参考场次",
        "kickoff": ev["kickoffBj"].strftime("%Y-%m-%d %H:%M"),
        "dayKey": ev["kickoffBj"].strftime("%Y-%m-%d"),
        "statusDetail": ev.get("statusDetail", ""),
        "clock": ev["clock"],
        "homeScore": ev["homeScore"],
        "awayScore": ev["awayScore"],
        "liveEvents": ev.get("liveEvents", []),
        "liveStats": ev.get("liveStats", {}),
    } for ev in evs]
    # 重点时刻轨迹：进行中/已完场且有事件的场次补射门坐标(上限16场,60秒缓存)
    _cand = ([e for e in out if e["state"] == "in"]
             + [e for e in out if e["state"] == "post"])[:16]
    if _cand:
        from concurrent.futures import ThreadPoolExecutor
        try:
            with ThreadPoolExecutor(max_workers=8) as _ex:
                for _e, _sh in zip(_cand, _ex.map(_fetch_shots, _cand)):
                    if _sh:
                        _e["shots"] = _sh
        except Exception:
            pass
    # 只增不减：新抓取为空/缺统计时保留旧缓存，避免沙盘被清空
    with _LIVE_LOCK:
        old_data = _LIVE_CACHE["data"]
    if not out and old_data:
        return old_data
    if old_data:
        old_by = {e.get("espnId"): e for e in old_data.get("events", [])}
        for e in out:
            o = old_by.get(e.get("espnId"))
            if not o:
                continue
            def _has_stats(x):
                st = x.get("liveStats") or {}
                return any(v not in (None, "", "0", "0.0", 0)
                           for side in st.values() if isinstance(side, dict)
                           for v in side.values())
            if _has_stats(o) and not _has_stats(e):
                e["liveStats"] = o.get("liveStats", {})
            if len(o.get("liveEvents") or []) > len(e.get("liveEvents") or []):
                e["liveEvents"] = o.get("liveEvents", [])
            if not e.get("shots") and o.get("shots"):
                e["shots"] = o["shots"]
    data = {"fetchedAt": now_bj().strftime("%Y-%m-%d %H:%M:%S"),
            "events": out}
    with _LIVE_LOCK:
        _LIVE_CACHE.update(ts=now, data=data)
    return data


def auto_refresh_loop():
    while True:
        time.sleep(60)
        age = STORE.age()
        if age is None or age > AUTO_REFRESH_SEC:
            STORE.refresh()
            continue
        # 待结算场次已过开赛100分钟以上时加密刷新，完场后尽快自动结算
        if age > 180:
            try:
                now = now_bj()
                for e in load_ledger():
                    if e.get("result") in ("命中", "未中", "作废"):
                        continue
                    try:
                        kt = datetime.strptime(e.get("kickoff") or "",
                                               "%Y-%m-%d %H:%M").replace(tzinfo=BJ)
                    except Exception:
                        continue
                    if (now - kt).total_seconds() > 100 * 60:
                        STORE.refresh()
                        break
            except Exception:
                pass



# ---------------------------------------------------------------- HTTP 服务
class Handler(BaseHTTPRequestHandler):
    server_version = "FootballPanel/1.0"

    def log_message(self, fmt, *args):
        pass                                    # 安静运行，日志走 systemd

    def _send(self, code, body, ctype):
        raw = body.encode("utf-8") if isinstance(body, str) else body
        if code == 200 and ctype.startswith("text/html"):
            import hashlib as _hl
            _etag = '"' + _hl.md5(raw).hexdigest() + '"'
            if self.headers.get("If-None-Match") == _etag:
                self.send_response(304)
                self.send_header("ETag", _etag)
                self.send_header("Cache-Control", "no-cache, must-revalidate")
                self.end_headers(); return
            self._etag = _etag
        # gzip 压缩大响应，防弱网截断 IncompleteRead
        gz = False
        if len(raw) > 2048 and "gzip" in (self.headers.get("Accept-Encoding") or ""):
            import gzip as _gzip
            raw = _gzip.compress(raw, compresslevel=6)
            gz = True
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        if gz:
            self.send_header("Content-Encoding", "gzip")
            self.send_header("Vary", "Accept-Encoding")
        self.send_header("Content-Length", str(len(raw)))
        if getattr(self, "_etag", None) and ctype.startswith("text/html"):
            self.send_header("ETag", self._etag)
            self.send_header("Cache-Control", "no-cache, must-revalidate")
        else:
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Pragma", "no-cache")
        self.send_header("Expires", "0")
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self):
        _path = self.path.split("?")[0]
        if _path in ("/preview", "/preview.html"):
            self._send(200, PREVIEW_HTML, "text/html; charset=utf-8")
        elif _path in ("/", "/index.html"):
            self._send(200, INDEX_HTML, "text/html; charset=utf-8")
        elif self.path.startswith("/api/live"):
            self._send(200, json.dumps(fetch_live(), ensure_ascii=False),
                       "application/json; charset=utf-8")
        elif self.path.startswith("/api/panel"):
            self._send(200, json.dumps(STORE.snapshot(),
                                       ensure_ascii=False),
                       "application/json; charset=utf-8")
        elif _path == "/healthz":
            snap_age = STORE.age()
            self._send(200, json.dumps({
                "ok": True,
                "hasData": STORE.data is not None,
                "jcCount": (STORE.data or {}).get("jcCount", 0),
                "ageSec": int(snap_age) if snap_age is not None else None,
                "lastError": STORE.last_error,
            }), "application/json; charset=utf-8")
        else:
            self._send(404, "not found", "text/plain; charset=utf-8")

    def do_POST(self):
        global _LAST_MANUAL_REFRESH
        _path = self.path.split("?")[0]
        if _path == "/api/feedback":
            # 开源版：纯文本建议，无匿名文件上传；限流 + 请求体/落盘上限
            try:
                raw_len = int(self.headers.get("Content-Length") or 0)
                if raw_len < 0 or raw_len > 16384:
                    raise ValueError("请求体过大或格式无效")
                data = json.loads(self.rfile.read(raw_len) or b"{}")
                text = str(data.get("text") or "").strip()[:2000]
                contact = str(data.get("contact") or "").strip()[:100]
                if len(text) < 2:
                    raise ValueError("建议太短")
                import hashlib
                ip = self.client_address[0]
                ip_hash = hashlib.sha256(str(ip).encode()).hexdigest()[:12]
                now_ts = time.time()
                with _FB_LOCK:
                    hist = [t for t in _FB_RATE.get(ip_hash, []) if now_ts - t < 3600]
                    if len(hist) >= 10:
                        self._send(429, json.dumps({"error": "提交过于频繁，请稍后再试"}, ensure_ascii=False),
                                   "application/json; charset=utf-8")
                        return
                    hist.append(now_ts)
                    _FB_RATE[ip_hash] = hist
                    if len(_FB_RATE) > 2000:
                        _FB_RATE.clear()
                    fb_file = os.path.join(DATA_DIR, "feedback.jsonl")
                    if os.path.exists(fb_file) and os.path.getsize(fb_file) > FEEDBACK_MAX_BYTES:
                        raise ValueError("建议存储已达上限")
                    os.makedirs(DATA_DIR, exist_ok=True)
                    row = {"ts": now_bj().strftime("%Y-%m-%d %H:%M:%S"),
                           "text": text, "contact": contact,
                           "ipHash": ip_hash,
                           "ua": str(self.headers.get("User-Agent") or "")[:160],
                           "status": "pending"}
                    with open(fb_file, "a", encoding="utf-8") as f:
                        f.write(json.dumps(row, ensure_ascii=False) + "\n")
                self._send(200, json.dumps({"ok": True}, ensure_ascii=False),
                           "application/json; charset=utf-8")
            except ValueError as e:
                self._send(400, json.dumps({"error": str(e)}, ensure_ascii=False),
                           "application/json; charset=utf-8")
            except Exception:
                self._send(500, json.dumps({"error": "提交失败，请稍后再试"}, ensure_ascii=False),
                           "application/json; charset=utf-8")
        elif _path == "/api/refresh":
            if ADMIN_TOKEN:
                from urllib.parse import parse_qs, urlparse
                tok = (self.headers.get("X-Admin-Token")
                       or (parse_qs(urlparse(self.path).query).get("token") or [""])[0])
                if tok != ADMIN_TOKEN:
                    self._send(403, json.dumps({"error": "unauthorized"}, ensure_ascii=False),
                               "application/json; charset=utf-8")
                    return
            now_ts = time.time()
            with _REFRESH_LOCK:
                if now_ts - _LAST_MANUAL_REFRESH < REFRESH_COOLDOWN_SEC:
                    self._send(429, json.dumps({"error": "refresh cooldown active"}, ensure_ascii=False),
                               "application/json; charset=utf-8")
                    return
                _LAST_MANUAL_REFRESH = now_ts
            STORE.refresh(wait=True)
            self._send(200, json.dumps(STORE.snapshot(),
                                       ensure_ascii=False),
                       "application/json; charset=utf-8")
        else:
            self._send(404, "not found", "text/plain; charset=utf-8")

PREVIEW_HTML = r"""<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>竞彩足球推荐面板</title>
<meta http-equiv="Cache-Control" content="no-store, no-cache, must-revalidate">
<style>
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif;background:#eef3ee;color:#17312d;font-variant-numeric:tabular-nums}
header{background:#073e35;color:#fff;padding:14px 14px 0}
.hwrap{max-width:980px;margin:auto}
.brand{font-size:20px;font-weight:800;letter-spacing:1px}
.brand small{font-size:12px;font-weight:400;color:#bfe3d2;margin-left:8px}
.meta{font-size:12px;color:#bfe3d2;margin:4px 0 10px}
.tabs{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:4px}
.tabs button{min-width:0;border:0;background:rgba(255,255,255,.13);color:#fff;padding:11px 1px;border-radius:11px 11px 0 0;font-size:clamp(13px,3.6vw,17px);font-weight:600;white-space:nowrap;cursor:pointer}
.tabs button.on{background:#eef3ee;color:#073e35;font-weight:800}
main{max-width:980px;margin:auto;padding:12px 12px 70px}
.panel{display:none}.panel.on{display:block}
.toolbar{display:flex;gap:7px;flex-wrap:wrap;align-items:center;margin-bottom:10px}
.seg{display:flex;background:#dde8dd;border-radius:10px;padding:3px}
.seg button{border:0;background:none;padding:7px 14px;border-radius:8px;font-size:14px;cursor:pointer;color:#33524a}
.seg button.on{background:#fff;font-weight:800;color:#073e35;box-shadow:0 1px 4px rgba(0,0,0,.12)}
select,input[type=search]{padding:8px;border:1px solid #c4d4c4;border-radius:9px;background:#fff;font-size:14px;max-width:100%}
.note{font-size:12.5px;color:#5b7066;line-height:1.7}
.card{background:#fff;border:1px solid #d9e4d9;border-radius:14px;padding:11px 13px;margin-bottom:9px;cursor:pointer}
.mmeta{font-size:12px;color:#6b7f74;display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.badge{background:#fdf3d7;color:#8a5a00;border-radius:6px;padding:1px 7px;font-weight:700}
.src{background:#e8eef7;color:#4669ab;border-radius:6px;padding:1px 7px}
.teams{font-size:16.5px;font-weight:750;margin:4px 0 7px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.teams .vs{color:#8aa096;font-weight:400;font-size:13px}
.pcts{display:grid;grid-template-columns:1fr 1fr 1fr;font-size:13.5px;margin-bottom:4px}
.pcts b{font-size:15px}
.p-home{color:#00775d}.p-draw{color:#bd6a09;text-align:center}.p-away{color:#4669ab;text-align:right}
.bar{display:flex;height:8px;border-radius:5px;overflow:hidden;background:#e3eae3}
.bar i{display:block;height:100%}
.b-home{background:#00966f}.b-draw{background:#e39737}.b-away{background:#5b7fb8}
.sub{font-size:12.5px;color:#4c6258;margin-top:7px;display:flex;gap:10px;flex-wrap:wrap}
.stars{color:#b9a13c;font-size:12px;letter-spacing:1px}
.detail{display:none;border-top:1px dashed #d9e4d9;margin-top:9px;padding-top:9px;font-size:13px;color:#3d554b;line-height:1.75;cursor:default}
.card.open .detail{display:block}
.empty{background:#fff;border:1px dashed #b9cdb9;border-radius:14px;padding:26px 16px;text-align:center;color:#4c6258}
.btn{border:0;background:#0b6b4f;color:#fff;border-radius:9px;padding:9px 18px;font-size:14px;cursor:pointer;margin-top:10px}
.statgrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(140px,1fr));gap:9px;margin-bottom:11px}
.stat{background:#fff;border:1px solid #d9e4d9;border-radius:12px;padding:12px}
.stat b{font-size:21px;display:block}.stat span{font-size:12px;color:#6b7f74}
h3{font-size:15.5px;margin:16px 0 8px;color:#073e35}
table{width:100%;border-collapse:collapse;background:#fff;font-size:13px;border-radius:10px;overflow:hidden}
th,td{border-bottom:1px solid #e4ece4;padding:7px 8px;text-align:center}
th{background:#e7f0e7;color:#33524a}
td.l,th.l{text-align:left}
.hl{background:#fdf3d7;font-weight:700}
textarea{width:100%;min-height:90px;border:1px solid #c4d4c4;border-radius:10px;padding:10px;font-size:14px}
input[type=password],input[type=text]{padding:9px;border:1px solid #c4d4c4;border-radius:9px;font-size:14px}
@media(max-width:480px){main{padding:10px 9px 60px}.teams{font-size:15.5px}.card{padding:10px 11px}}

.daybar{display:flex;gap:6px;overflow-x:auto;scrollbar-width:none;margin-bottom:8px}.daybar::-webkit-scrollbar{display:none}
.daybar button{flex:0 0 auto;border:1px solid #c4d4c4;background:#fff;border-radius:8px;padding:6px 11px;font-size:13px;white-space:nowrap;cursor:pointer}
.daybar button.on{background:#0d3b2e;color:#fff;border-color:#0d3b2e}
.countdown{color:#c0392b;font-weight:700}
.odds{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:9px 0}
.odd{border:1px solid #d7e0e7;border-radius:9px;padding:8px;text-align:center;cursor:pointer;background:#fbfcfd}
.odd b{display:block;font-size:14px}.odd span{font-size:12px;color:#6b7a86}
.odd.sel,.cell.sel{background:#0d3b2e;color:#fff;border-color:#0d3b2e}.odd.sel span,.cell.sel span{color:#cfe6dc}
.valueTip{font-size:12.5px;font-weight:700;border-radius:7px;padding:5px 8px;margin-top:6px}
.valueTip.candidate{color:#0b5d3b;background:#e3f4e9}.valueTip.none,.valueTip.weak{color:#8a97a3;background:#eef2f0}
.valueTip.hot{color:#b03a2e;background:#fdecea}.valueTip.drawGuard{color:#8a5a00;background:#fdf3d7}
.shadow{font-size:12px;color:#7a6a2f;background:#fdf8e3;border-radius:7px;padding:5px 8px;margin-top:7px}
.play{margin-top:9px;border-top:1px dashed #d9e4d9;padding-top:8px}
.play h4{margin:0 0 6px;font-size:13px;color:#0b5d3b}
.grid{display:grid;gap:6px}.g3{grid-template-columns:repeat(3,1fr)}.g4{grid-template-columns:repeat(4,1fr)}.g8{grid-template-columns:repeat(4,1fr)}
.cell{border:1px solid #e1e8ed;border-radius:8px;padding:6px 2px;text-align:center;background:#fbfcfd;font-size:13px;cursor:pointer}
.cell b{display:block;font-size:13px}.cell span{font-size:11px;color:#6b7a86}
details.play summary{cursor:pointer;font-size:13px;color:#0b5d3b;font-weight:700}
.chip{display:inline-block;border:1px solid #0b5d3b;color:#0b5d3b;border-radius:14px;padding:3px 10px;margin:2px;cursor:pointer;font-size:13px;background:#eef7f1}
.slipTabs{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:10px}
.slipTabs button{border:1px solid #c4d4c4;background:#fff;border-radius:16px;padding:6px 13px;cursor:pointer}
.slipTabs button.on{background:#0d3b2e;color:#fff}
.calc{background:#fff;border:1px solid #d9e4d9;border-radius:14px;padding:14px;line-height:1.9;font-size:14px}
.calc input,.calc select{padding:6px;border:1px solid #c4d4c4;border-radius:7px;width:90px}
.toolbar .tbtn{border:1px solid #c4d4c4;background:#fff;border-radius:8px;padding:7px 13px;cursor:pointer;font-size:14px}
#toast{position:fixed;left:50%;bottom:76px;transform:translateX(-50%);background:rgba(13,59,46,.94);color:#fff;padding:9px 16px;border-radius:18px;font-size:13px;display:none;z-index:8;max-width:88vw;text-align:center}
#bottomSlip{position:fixed;left:0;right:0;bottom:0;background:rgba(255,255,255,.96);border-top:1px solid #d9e4d9;box-shadow:0 -3px 14px rgba(11,93,59,.10);z-index:5}
.bsInner{max-width:980px;margin:0 auto;padding:11px 14px;display:flex;justify-content:space-between;align-items:center;gap:10px;font-size:14px}
.bsInner .btn{margin-top:0}
.scoreTop{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin-top:7px}
.scoreTopLab{font-size:12px;color:#6b7a86;font-weight:700}
.scoreCap{display:inline-flex;align-items:baseline;gap:6px;border:1px solid #d9e4d9;background:#eef7f1;border-radius:14px;padding:3px 10px}
.scoreCap b{font-size:13px;color:#0d3b2e}.scoreCap span{font-size:11px;color:#6b7a86}
.formBox{font-size:11px;color:#5b6b76;margin:2px 0 8px;line-height:1.7}
.formTitle{font-weight:700;color:#0b5d3b;font-size:11px}
.formRow{display:grid;grid-template-columns:minmax(48px,1fr) auto auto auto;gap:2px clamp(4px,2vw,10px);align-items:center;white-space:nowrap;font-size:clamp(11px,3.2vw,13px)}
.formTeam{font-weight:600;color:#0d3b2e;overflow:hidden;text-overflow:ellipsis}
.fw{color:#0b5d3b;font-weight:700}.fd{color:#8a97a3;font-weight:700}.fl{color:#c0392b;font-weight:700}
.refNote{font-size:12px;color:#8a97a3;margin-top:6px}
.dayHead{font-size:15px;font-weight:700;color:#0b5d3b;margin:14px 2px 8px}
.rankRow{display:grid;grid-template-columns:minmax(0,1fr) 118px;gap:8px;align-items:start;padding:8px 0;border-bottom:1px solid #e3efe7}
.rankRow:last-child{border-bottom:none}
.rankLeft{min-width:0;line-height:1.55;font-size:15px;white-space:nowrap;overflow:hidden}
.rankRight{width:118px;line-height:1.55;white-space:nowrap;font-size:15px}
.rankLine{display:grid;grid-template-columns:3em 54px;justify-content:end;text-align:left}
.rankStars{display:block;width:100%;text-align:right;white-space:nowrap;font-size:16px;letter-spacing:2px;line-height:1.4;margin-top:2px}
@media(max-width:480px){.rankRow{grid-template-columns:minmax(0,1fr) 112px;gap:6px}.rankRight{width:112px;font-size:14px}.rankLine{grid-template-columns:3em 50px}.rankStars{font-size:15px;letter-spacing:1px}}
.liveBadge{display:inline-block;background:#c0392b;color:#fff;border-radius:6px;padding:1px 8px;font-size:12px;font-weight:700}
.liveBadge.fin{background:#8a97a3}.liveBadge.pre{background:#0b5d3b}
.liveScore{font-size:30px;font-weight:800;text-align:center;margin:6px 0;color:#0d3b2e}
.shotSvg{position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
.pitch{position:relative;height:120px;border-radius:12px;margin:10px 0;overflow:hidden;background:linear-gradient(90deg,#2e9e63 var(--hp,50%),#57b87e var(--hp,50%))}
.pitch:before{content:"";position:absolute;left:50%;top:0;bottom:0;width:2px;background:rgba(255,255,255,.75)}
.pitch:after{content:"";position:absolute;left:50%;top:50%;width:64px;height:64px;border:2px solid rgba(255,255,255,.75);border-radius:50%;transform:translate(-50%,-50%)}
.pitch .boxL,.pitch .boxR{position:absolute;top:26px;width:52px;height:68px;border:2px solid rgba(255,255,255,.75)}
.pitch .boxL{left:0;border-left:0}.pitch .boxR{right:0;border-right:0}
.pitch .pLab{position:absolute;top:6px;color:#fff;font-size:12px;font-weight:700;text-shadow:0 1px 3px rgba(0,0,0,.35);z-index:1}
.statBar{display:grid;grid-template-columns:44px 1fr 64px 1fr 44px;align-items:center;gap:6px;font-size:12px;margin:5px 0}
.statBar .bar{height:8px;background:#e3efe7;border-radius:4px;overflow:hidden;display:flex}
.statBar .bar i{display:block;height:100%;background:#0d7a4a}
.statBar .bar.r{justify-content:flex-end}.statBar .bar.r i{background:#b8860b}
.statBar .lab{text-align:center;color:#6b7a86}.statBar .v{text-align:center;font-weight:700}
.tline{position:relative;height:26px;margin:8px 4px 2px;border-top:2px solid #d9e4d9}
.tline .mk{position:absolute;top:-7px;transform:translateX(-50%);font-size:11px;white-space:nowrap}
.evList{font-size:13px;line-height:1.9;color:#44545f}
.spark{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
.info{font-size:13px;color:#44545f;line-height:1.65}
</style></head><body>
<header><div class="hwrap">
<div class="brand">竞彩足球推荐面板</div>
<div class="meta" id="meta">加载中…</div>
<nav class="tabs" id="tabs"></nav>
</div></header>
<main>
<section class="panel on" id="tab-rec">
 <div class="toolbar">
  <div class="seg"><button id="srcJc" class="on">竞彩</button><button id="srcRef">参考盘</button></div>
  <select id="sortSel"><option value="time">按开赛时间</option><option value="draw">按平局概率</option><option value="gap">按概率差距</option></select>
  <select id="leagueSel"><option value="">全部联赛</option></select>
  <input type="search" id="q" placeholder="搜球队">
 </div>
 <div class="daybar" id="dayFilter"></div><div id="hero"></div><div class="note" id="recNote"></div>
 <div id="list"></div>
</section>
<section class="panel" id="tab-live"><div id="liveBox"><div class="empty">直播数据加载中…</div></div></section>
<section class="panel" id="tab-slip">
<div class="slipTabs" id="slipTabs"></div>
<div class="toolbar"><button class="tbtn" id="newSlip">＋ 新建串单</button><button class="tbtn" id="delSlip">删除当前串单</button><button class="tbtn" id="clearSlip">清空选择</button></div>
<div id="slipList"></div>
<div class="calc" id="slipCalc"></div>
<p class="note">玩法说明：同一场比赛一张票只能选一种玩法（胜平负、让球、比分、总进球、半全场五选一），同玩法内可复选；不同场次可混合过关，也可跨销售日串同一张票。串关上限：胜平负/让球/总进球/半全场最多8串1，比分最多4串1，混合过关按所含玩法最低上限。比分/总进球/半全场理论命中率按赔率去水估算。容错串关如 3串4＝3注2串1＋1注3串1，4串11＝6注2串1＋4注3串1＋1注4串1，错一场也能中一部分。在「推荐」页点任意玩法赔率加入串单。</p>
</section>
<section class="panel" id="tab-record"><div id="recordBox"></div></section>
<section class="panel" id="tab-odds">
 <div class="toolbar">
  <div class="seg"><button id="oddsJc" class="on">竞彩</button><button id="oddsRef">参考</button><button id="oddsAll">全部</button></div>
  <span class="note" id="oddsCount"></span>
 </div>
 <div class="note">赔率与价值差一览（真实走势曲线待快照积累后上线）。参考场次不可出票。</div>
 <div id="oddsBox"></div><h3>赔率变化（积累中）</h3><div class="note">下图为竞彩去水概率对参考盘概率的两点对比，不是历史曲线；快照攒够后显示真实走势。</div><div id="moveList"></div>
</section>
<section class="panel" id="tab-fb">
 <h3>优化建议</h3><div class="note">私密提交，不公开显示。</div>
 <p><textarea id="fbText" placeholder="写下你的建议"></textarea></p>
 <p><input type="text" id="fbContact" maxlength="100" placeholder="昵称/联系方式（可选）" style="width:100%"></p>
 <button class="btn" id="fbBtn">提交建议</button><div class="note" id="fbMsg"></div>
</section>
<section class="panel" id="tab-about"><h3>数据说明</h3>
<div class="note">
<p><b>怎么看</b>：推荐页只显示体彩在售场次。主推是最可能方向，星越多越稳；价值差看赔率划不划算，两者不是一回事。</p>
<p><b>价值差</b>：价值差＝基准概率（赔率加法去水）×赔率－1。大于0是价值候选，－2%～0接近合理，－8%以下观望。例：概率56%、赔率1.70，价值差约－4.8%，长期每投100约亏4.8。热门低赔容易中但价值为负，不适合串关。</p>
<p><b>防平</b>：平局概率28%以上的场次才在主推旁标「防平提醒」（参考场次标「防平提醒（参考盘）」）；第二名只展示排名（如「第二名 平局」），低于28%不提醒。防平是买保险、不是有价值：串关避开或双选防一手，单买平长期期望仍为负。平局概率排第一时主推会如实显示平局，不设比例。</p>
<p><b>平局与不确定性</b>：每张卡显示平局概率及排名、第一与第二概率的差距和不确定性（差距小于5个百分点为高、5到12为中、大于12为低）。排名第一不等于概率过半：三项接近时主推只是相对最可能，不确定性高就更适合观望或防一手。推荐页可按平局概率排序，并可切换含参考场次（参考盘不可出票）。</p>
<p><b>让球价值</b>：同理算让球盘，方向是让球后的主胜/平/客胜，串关选让球时参考。</p>
<p><b>基准与影子模型</b>：卡片展示的概率与价值差均为纯加法去水基准。旧v3模型因训练/推理口径不一致已退出展示、冻结存档后台对照；v4b继续影子运行验证，尚未证明增量、不转正、不展示。因果信号只在后台记录，不改展示概率与账本主推。</p>
<p><b>数据</b>：面板精简展示，后台全量收集：体彩SP每10分钟快照、参考盘、外盘共识、交易所中间价与尖锐盘、排名近况、滚动预期进球（xG，自动采集已暂停）、首发伤停、新闻、天气距离、直播沙盘轨迹。抓不到如实暂无，不编造，不用内幕传闻。</p>
<p><b>直播/赔率</b>：直播只播体彩场次沙盘；赔率页是竞彩与参考盘概率对比，快照攒够后显示真实走势。</p>
<p><b>建议</b>：建议页提交不公开，整理后商议再改，不擅自改面板。</p>
<p><b>风险</b>：竞彩返还率约88%，长期期望为负，串关越多抽水越狠。本面板只作数据分析，不构成投注建议，未满18岁不得购彩。</p>
</div></section>
</main>
<div id="fbModal" style="display:none;position:fixed;inset:0;background:rgba(0,0,0,.45);z-index:99;align-items:center;justify-content:center;padding:20px"><div style="background:#fff;border-radius:16px;padding:24px;max-width:360px;width:100%;text-align:center"><h3 style="margin:0 0 10px">提交成功</h3><p class="note">已收到，谢谢。</p><button class="btn" id="fbClose">关闭</button></div></div>
<div id="bottomSlip"></div><div id="toast"></div>
<script>
var TABS=[["rec","推荐"],["live","直播"],["slip","串单"],["record","战绩"],["odds","赔率"],["fb","建议"],["about","说明"]];
var DATA={matches:[],ledger:[]},SRC="jc",ODDS_SRC="jc",day="all";
let slips=[{name:"串单1",sel:{}}],curSlip=0;
const LBL={home:"主胜",draw:"平局",away:"客胜"};
var openCards=new Set();
function esc(s){return String(s==null?"":s).replace(/[&<>"]/g,function(c){return{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]})}
function pct(p){return p==null?"—":(p*100).toFixed(1)+"%"}
function $(id){return document.getElementById(id)}
$("tabs").innerHTML=TABS.map(function(t,i){return '<button data-tab="'+t[0]+'" class="'+(i==0?"on":"")+'">'+t[1]+"</button>"}).join("");
$("tabs").addEventListener("click",function(e){var b=e.target.closest("button");if(!b)return;
 document.querySelectorAll("#tabs button").forEach(function(x){x.classList.toggle("on",x===b)});
 document.querySelectorAll(".panel").forEach(function(x){x.classList.toggle("on",x.id==="tab-"+b.dataset.tab)});
 if(b.dataset.tab==="live"){renderLive();refreshLive();}if(b.dataset.tab==="slip")renderSlip();if(b.dataset.tab==="record"){renderRecord();load();}if(b.dataset.tab==="odds")renderMove();});
const LZH={'Copa del Rey':'国王杯','Serie A':'意甲','Serie B':'意乙','LALIGA':'西甲','LALIGA 2':'西乙','English Premier League':'英超','Premier League':'英超','Liga Portugal':'葡超','Turkish Super Lig':'土超','Greek Super League':'希超','Saudi Pro League':'沙特联','South African Premiership':'南非超','EFL League One':'英甲','EFL League Two':'英乙','EFL Championship':'英冠','National League':'英全国联','SPFL Championship':'苏冠','Scottish Premiership':'苏超','Keuken Kampioen Divisie':'荷乙','Japanese J1 League':'日职','Japanese J2 League':'日职乙','Liga MX Femenil':'墨女超','Liga MX':'墨超','Carabao Cup':'英联杯','Coppa Italia':'意大利杯','Copa Colombia':'哥杯','Copa Argentina':'阿杯','Coupe de France':'法杯','DFB-Pokal':'德杯','KNVB Cup':'荷杯','Bundesliga':'德甲','Bundesliga 2':'德乙','Ligue 1':'法甲','Ligue 2':'法乙','Eredivisie':'荷甲','UEFA Champions League':'欧冠','UEFA Europa League':'欧联','UEFA Conference League':'欧协联','UEFA Youth League':'青年欧冠','FA Cup':'足总杯','A-League Men':'澳超','A-League Women':'澳女超','A-League':'澳超','Colombian Primera A':'哥甲','Intercontinental Cup':'洲际杯','FIFA Club World Cup':'世俱杯','Club World Cup':'世俱杯','FIFA World Cup':'世界杯','World Cup':'世界杯','Belgian Pro League':'比甲','Austrian Bundesliga':'奥甲','Swiss Super League':'瑞士超','Danish Superliga':'丹超','Swedish Allsvenskan':'瑞典超','Norwegian Eliteserien':'挪超','Finnish Veikkausliiga':'芬超','Major League Soccer':'美职联','MLS':'美职联','Brazilian Serie A':'巴甲','Argentine Primera Division':'阿甲','Korean K League 1':'韩职','K League 1':'韩职','Chinese Super League':'中超','Indian Super League':'印超','Russian Premier League':'俄超','Ukrainian Premier League':'乌超','Czech First League':'捷甲','Polish Ekstraklasa':'波甲','Croatian Football League':'克甲','Serbian SuperLiga':'塞超','Romanian SuperLiga':'罗超','Bulgarian First League':'保甲','Hungarian NB I':'匈甲','Israeli Premier League':'以色列超','Qatar Stars League':'卡星联','UAE Pro League':'阿联酋超','Egyptian Premier League':'埃及超','Moroccan Botola':'摩甲','Chilean Primera Division':'智甲','Peruvian Liga 1':'秘甲','Uruguayan Primera Division':'乌甲','Paraguayan Primera Division':'巴拉甲','Ecuadorian Serie A':'厄甲','Venezuelan Primera Division':'委甲','Costa Rican Primera Division':'哥斯甲','USL Championship':'美冠联','NWSL':'美女超','Women\'s Super League':'英女超','WSL':'英女超','Primera Division':'甲级联赛','Segunda Division':'乙级联赛'};
const LSTAGE={'Final':'决赛','Finals':'总决赛','Semifinals':'半决赛','Semi-finals':'半决赛','Quarterfinals':'四分之一决赛','Quarter-finals':'四分之一决赛','Round of 32':'32强赛','Round of 16':'16强赛','Round of 64':'64强赛','League Phase':'联赛阶段','Group Stage':'小组赛','Group Phase':'小组赛','Play-offs':'附加赛','Playoffs':'附加赛','Playoff':'附加赛','Apertura':'开幕阶段','Clausura':'闭幕阶段','Qualifying':'资格赛','Qualification':'资格赛','First Round':'第一轮','Second Round':'第二轮','Third Round':'第三轮','Fourth Round':'第四轮','Fifth Round':'第五轮','Relegation Round':'保级轮','Championship Round':'争冠轮','Regular Season':'常规赛','Knockout Round':'淘汰赛','Knockout Phase':'淘汰赛阶段'};
const LWORD=[['A-League Women','澳女超'],['A-League Men','澳超'],['A-League','澳超'],['Bundesliga','德甲'],['Eredivisie','荷甲'],['Ligue 1','法甲'],['Ligue 2','法乙'],['Serie A','意甲'],['Serie B','意乙'],['FA Cup','足总杯'],['Champions Cup','冠军杯'],['Champions','冠军'],['Unknown','未知'],['UEFA Champions League','欧冠'],['UEFA Europa League','欧联杯'],['UEFA Conference League','欧协联'],['Champions League','欧冠'],['Europa League','欧联'],['Conference League','欧协联'],['Intercontinental Cup','洲际杯'],['Club World Cup','世俱杯'],['World Cup','世界杯'],['Premier League','超级联赛'],['Super League','超级联赛'],['Pro League','职业联赛'],['Primera A','甲级联赛'],['Primera Division','甲级联赛'],['Segunda Division','乙级联赛'],['South African','南非'],['Colombian','哥伦比亚'],['Argentine','阿根廷'],['Brazilian','巴西'],['Mexican','墨西哥'],['Japanese','日本'],['Korean','韩国'],['Chinese','中国'],['Australian','澳大利亚'],['American','美国'],['English','英格兰'],['Scottish','苏格兰'],['Welsh','威尔士'],['Spanish','西班牙'],['Italian','意大利'],['German','德国'],['French','法国'],['Portuguese','葡萄牙'],['Dutch','荷兰'],['Belgian','比利时'],['Turkish','土耳其'],['Greek','希腊'],['Saudi','沙特'],['Russian','俄罗斯'],['Ukrainian','乌克兰'],['Polish','波兰'],['Czech','捷克'],['Croatian','克罗地亚'],['Serbian','塞尔维亚'],['Romanian','罗马尼亚'],['Bulgarian','保加利亚'],['Hungarian','匈牙利'],['Israeli','以色列'],['Egyptian','埃及'],['Moroccan','摩洛哥'],['Chilean','智利'],['Peruvian','秘鲁'],['Uruguayan','乌拉圭'],['Paraguayan','巴拉圭'],['Ecuadorian','厄瓜多尔'],['Venezuelan','委内瑞拉'],['Femenil','女足'],['Women','女足'],['Men','男足'],['Championship','锦标赛'],['Division','级别联赛'],['League','联赛'],['Cup','杯'],['Copa','杯'],['Coppa','杯'],['Coupe','杯'],['Trophy','奖杯赛'],['Shield','盾杯'],['Super','超级'],['First','甲级'],['Second','乙级'],['Third','丙级'],['National','全国'],['Regional','地区'],['Youth','青年'],['Reserve','预备队'],['Friendly','友谊赛'],['International','国际'],['European','欧洲'],['Asian','亚洲'],['African','非洲'],['North American','北美'],['South American','南美'],['Central American','中美'],['Oceania','大洋洲'],['UEFA','欧足联'],['FIFA','国际足联'],['AFC','亚足联'],['CAF','非洲足联'],['CONCACAF','中北美足联'],['CONMEBOL','南美足联'],['EFL','英格兰足球联赛'],['SPFL','苏格兰职业足球联赛']];
function lzh(l){if(!l)return l;if(LZH[l])return LZH[l];
 const parts=String(l).split(',').map(x=>x.trim()).filter(Boolean);
 let base=parts[0]||l;
 const stageText=parts.slice(1).join(' ');
 if(base==='Colombian Primera A'&&/Finals/.test(stageText))return '哥甲总决赛';
 if(LZH[base])return LZH[base];
 return lzhWord(base)}
function lzhWord(s){let out=' '+String(s)+' ';
 for(const [en,zh] of LWORD){out=out.replace(new RegExp('(^|[\\s\\-])'+en.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')+'(?=$|[\\s\\-,])','gi'),'$1'+zh)}
 return out.replace(/\s+/g,'').replace(/·+/g,'·').trim()}
const TZH={"Arsenal": "阿森纳", "Chelsea": "切尔西", "Liverpool": "利物浦", "Manchester City": "曼城", "Manchester United": "曼联", "Tottenham Hotspur": "热刺", "Newcastle United": "纽卡斯尔", "Aston Villa": "阿斯顿维拉", "Brighton & Hove Albion": "布莱顿", "West Ham United": "西汉姆联", "Everton": "埃弗顿", "Fulham": "富勒姆", "Brentford": "布伦特福德", "Crystal Palace": "水晶宫", "Wolverhampton Wanderers": "狼队", "Nottingham Forest": "诺丁汉森林", "Bournemouth": "伯恩茅斯", "Leeds United": "利兹联", "Sunderland": "桑德兰", "Burnley": "伯恩利", "Hull City": "赫尔城", "Leicester City": "莱斯特城", "Southampton": "南安普顿", "Ipswich Town": "伊普斯维奇", "Real Madrid": "皇家马德里", "Barcelona": "巴塞罗那", "Atlético Madrid": "马德里竞技", "Atletico Madrid": "马德里竞技", "Sevilla": "塞维利亚", "Real Betis": "皇家贝蒂斯", "Villarreal": "比利亚雷亚尔", "Real Sociedad": "皇家社会", "Athletic Club": "毕尔巴鄂竞技", "Valencia": "瓦伦西亚", "Espanyol": "西班牙人", "Celta Vigo": "塞尔塔", "Getafe": "赫塔费", "Osasuna": "奥萨苏纳", "Mallorca": "马洛卡", "Girona": "赫罗纳", "Rayo Vallecano": "巴列卡诺", "Alavés": "阿拉维斯", "Elche": "埃尔切", "Levante": "莱万特", "Real Oviedo": "皇家奥维耶多", "Real Zaragoza": "皇家萨拉戈萨", "FC Cartagena": "卡塔赫纳", "Zamora CF": "萨莫拉", "Antequera CF": "安特克拉", "CE Europa": "欧罗巴", "Málaga": "马拉加", "Eldense": "埃尔登塞", "FC Andorra": "安道尔", "Juventus": "尤文图斯", "Inter Milan": "国际米兰", "AC Milan": "米兰", "Napoli": "那不勒斯", "Roma": "罗马", "Lazio": "拉齐奥", "Atalanta": "亚特兰大", "Fiorentina": "佛罗伦萨", "Bologna": "博洛尼亚", "Torino": "都灵", "Udinese": "乌迪内斯", "Genoa": "热那亚", "Cagliari": "卡利亚里", "Empoli": "恩波利", "Monza": "蒙扎", "Como": "科莫", "Parma": "帕尔马", "Lecce": "莱切", "Verona": "维罗纳", "Pisa": "比萨", "Sassuolo": "萨索洛", "Cremonese": "克雷莫纳", "Palermo": "巴勒莫", "Bayern Munich": "拜仁慕尼黑", "Borussia Dortmund": "多特蒙德", "RB Leipzig": "莱比锡红牛", "Bayer Leverkusen": "勒沃库森", "Eintracht Frankfurt": "法兰克福", "VfB Stuttgart": "斯图加特", "Borussia Mönchengladbach": "门兴格拉德巴赫", "Wolfsburg": "沃尔夫斯堡", "Freiburg": "弗赖堡", "Hoffenheim": "霍芬海姆", "Werder Bremen": "云达不来梅", "Mainz": "美因茨", "Augsburg": "奥格斯堡", "Union Berlin": "柏林联合", "Hamburger SV": "汉堡", "FC Köln": "科隆", "St. Pauli": "圣保利", "Heidenheim": "海登海姆", "Paris Saint-Germain": "巴黎圣日耳曼", "Marseille": "马赛", "Monaco": "摩纳哥", "Lille": "里尔", "Lyon": "里昂", "Nice": "尼斯", "Lens": "朗斯", "Rennes": "雷恩", "Nantes": "南特", "Toulouse": "图卢兹", "Strasbourg": "斯特拉斯堡", "Montpellier": "蒙彼利埃", "Sochaux": "索肖", "Auxerre": "欧塞尔", "Brest": "布雷斯特", "Le Havre": "勒阿弗尔", "Metz": "梅斯", "Angers": "昂热", "Lorient": "洛里昂", "Paris FC": "巴黎", "Ajax": "阿贾克斯", "PSV Eindhoven": "埃因霍温", "Feyenoord": "费耶诺德", "AZ Alkmaar": "阿尔克马尔", "FC Twente": "特温特", "FC Utrecht": "乌得勒支", "FC Volendam": "福伦丹", "FC Eindhoven": "埃因", "Benfica": "本菲卡", "Porto": "波尔图", "Sporting CP": "葡萄牙体育", "Braga": "布拉加", "Club Brugge": "布鲁日", "Anderlecht": "安德莱赫特", "Galatasaray": "加拉塔萨雷", "Fenerbahçe": "费内巴切", "Besiktas": "贝西克塔斯", "Beşiktaş": "贝西克塔斯", "Trabzonspor": "特拉布宗体育", "Gaziantep FK": "加济安泰普", "Olympiacos": "奥林匹亚科斯", "Panathinaikos": "帕纳辛奈科斯", "AEK Athens": "雅典", "Kifisia": "基菲西亚", "OFI Crete": "克里特", "Gamba Osaka": "大阪钢巴", "Kashima Antlers": "鹿岛鹿角", "Machida Zelvia": "町田泽维亚", "Kashiwa Reysol": "柏太阳神", "Urawa Red Diamonds": "浦和红钻", "Yokohama F. Marinos": "横滨水手", "Kawasaki Frontale": "川崎前锋", "Vissel Kobe": "神户胜利船", "Jeonbuk Hyundai Motors": "全北现代", "Ulsan HD": "蔚山现代", "FC Seoul": "首尔", "Pohang Steelers": "浦项制铁", "Adelaide United": "阿德莱德联", "Brisbane Roar": "布里斯班狮吼", "Sydney FC": "悉尼", "Melbourne Victory": "墨尔本胜利", "Melbourne City": "墨尔本城", "Perth Glory": "珀斯光荣", "Wellington Phoenix": "惠灵顿凤凰", "Inter Miami CF": "迈阿密国际", "LA Galaxy": "洛杉矶银河", "Los Angeles FC": "洛杉矶", "New York City FC": "纽约城", "Seattle Sounders FC": "西雅图海湾人", "Al Hilal": "利雅得新月", "Al Nassr": "利雅得胜利", "Al Ahli": "吉达国民", "Al Ittihad": "吉达联合", "Al Qadsiah": "胡拜尔卡迪西亚", "Al Hazem": "哈森姆", "Al Fateh": "费哈", "Al Kholood": "科鲁德", "Al Shabab": "利雅得青年人", "Neom SC": "尼欧姆", "Bradford City": "布拉德福德城", "América": "墨西哥美洲", "Pumas UNAM": "美洲狮", "América de Cali": "卡利美洲", "Once Caldas": "卡尔达斯十一人"};
const tzh=n=>{let v=TZH[n]||n;return String(v).replace(/FC$/,'').replace(/\bFC\b/g,'').replace(/\bAEK\b/g,'').trim()};
Object.assign(LZH,{'Liga FPD':'哥斯甲','SPFL Premiership':'苏超'});
Object.assign(TZH,{"Monterrey":"蒙特雷","Arbroath":"阿布罗斯","Inverness Caledonian Thistle":"因弗内斯","Ayr United":"艾尔联","Greenock Morton":"格里诺克莫顿","Alajuelense":"阿拉胡埃伦斯","Cartaginés":"卡塔戈","Western Sydney Wanderers FC":"西悉尼流浪者","Newcastle Jets":"纽卡斯尔喷气机","Bolton Wanderers":"博尔顿","Sheffield United":"谢菲尔德联","Middlesbrough":"米德尔斯堡","Royal Charleroi SC":"沙勒罗瓦","Aldershot Town":"奥尔德肖特","Woking":"沃金","Eastleigh":"伊斯特利","Worthing":"沃辛","AFC Bournemouth":"伯恩茅斯","Blackburn Rovers":"布莱克本","Birmingham City":"伯明翰","Cardiff City":"卡迪夫城","Millwall":"米尔沃尔","Charlton Athletic":"查尔顿","Lincoln City":"林肯城","West Bromwich Albion":"西布朗","Portsmouth":"朴茨茅斯","Watford":"沃特福德","Preston North End":"普雷斯顿","Derby County":"德比郡","Queens Park Rangers":"女王公园巡游者","Bristol City":"布里斯托城","Stoke City":"斯托克城","Wrexham":"雷克瑟姆","Norwich City":"诺维奇","Swansea City":"斯旺西","Celtic":"凯尔特人","Motherwell":"马瑟韦尔","Dundee":"邓迪","St Mirren":"圣米伦","Falkirk":"福尔柯克","Dundee United":"邓迪联","St Johnstone":"圣约翰斯通","Aberdeen":"阿伯丁","KV Kortrijk":"科特赖克","Cercle Brugge KSV":"布鲁日塞尔克","Stockport County":"斯托克波特","Burton Albion":"伯顿","Sheffield Wednesday":"谢菲尔德星期三","Doncaster Rovers":"唐卡斯特","Wigan Athletic":"维冈竞技","Huddersfield Town":"哈德斯菲尔德","Blackpool":"布莱克浦","AFC Wimbledon":"温布尔登","Luton Town":"卢顿","Bromley":"布罗姆利","Notts County":"诺茨郡","Cambridge United":"剑桥联","Oxford United":"牛津联","Plymouth Argyle":"普利茅斯","Peterborough United":"彼得伯勒联","Wycombe Wanderers":"韦康比流浪者","Stevenage":"斯蒂夫尼奇","Reading":"雷丁","Barnet":"巴尼特","Colchester United":"科尔切斯特联","Bristol Rovers":"布里斯托流浪者","Walsall":"沃尔索尔","Cheltenham Town":"切尔滕纳姆","Port Vale":"维尔港","Chesterfield":"切斯特菲尔德","Northampton Town":"北安普顿","Crawley Town":"克劳利","Gillingham":"吉林汉姆","Exeter City":"埃克塞特城","Newport County":"纽波特郡","Fleetwood Town":"弗利特伍德","Crewe Alexandra":"克鲁","Oldham Athletic":"奥尔德姆","York City":"约克城","Rotherham United":"罗瑟汉姆联","Rochdale":"罗奇代尔","Salford City":"索尔福德城","Grimsby Town":"格林斯比","Shrewsbury Town":"什鲁斯伯里","Swindon Town":"斯温登","Tranmere Rovers":"特兰米尔","Accrington Stanley":"阿克灵顿","Barrow":"巴罗","AFC Fylde":"费尔德","Boreham Wood":"博勒姆伍德","Wealdstone":"威尔德斯通","Gateshead":"盖茨黑德","Carlisle United":"卡莱尔联","Harrogate Town":"哈罗盖特","FC Halifax Town":"哈利法克斯","Hartlepool United":"哈特尔浦联","Boston United":"波士顿联","Kidderminster Harriers":"基德明斯特","Forest Green Rovers":"森林绿流浪者","Scunthorpe United":"斯肯索普联","Altrincham":"阿尔特林厄姆","Solihull Moors":"索利哈尔","Tamworth":"塔姆沃思","Southend United":"绍森德联","AFC Hornchurch":"霍恩彻奇","Yeovil Town":"约维尔","Sutton United":"萨顿联","Dunfermline Athletic":"邓弗姆林","Raith Rovers":"拉思流浪者","Livingston":"利文斯顿","Stenhousemuir":"斯滕豪斯缪尔","Partick Thistle":"帕尔蒂克蓟花","Queen's Park":"女王公园"});

function stars(n){n=n||0;return "★".repeat(n)+"☆".repeat(Math.max(0,5-n))}
function cardHtml(m){
 var p=m.probs||{},has=p.home!=null;
 var guard=m.drawGuard&&m.drawGuard.triggered;
 var h='<div class="card'+(openCards.has(m.id)?' open':'')+'" data-id="'+esc(m.id)+'"><div class="mmeta"><span>'+esc((m.kickoff||"").slice(5))+'</span><span>'+esc(lzh(m.league)||"")+'</span>';
 if(m.jcCode)h+="<span>"+esc(m.jcCode)+"</span>";
 if(m.dayKey)h+="<span>销售日 "+esc(m.dayKey)+"</span>";
 if(m.buyEndTime)h+="<span>停售 "+esc(m.buyEndTime.slice(5,16))+" · 倒计时 <span class=\"countdown\" data-end=\""+esc(m.buyEndTime)+"\">--</span></span>";
 if(m.singleSpf)h+="<span>胜平负可单关</span>";if(m.singleBf)h+="<span>比分可单关</span>";
 if(!m.isJc)h+='<span class="src">参考盘 · 不可出票</span>';
 if(guard)h+='<span class="badge">平局提醒 ≥28%</span>';
 h+='</div><div class="teams">'+esc(tzh(m.home))+' <span class="vs">VS</span> '+esc(tzh(m.away))+"</div>";
 if(has){
  h+='<div class="pcts"><span class="p-home">主胜 <b>'+pct(p.home)+'</b></span><span class="p-draw">平局 <b>'+pct(p.draw)+'</b></span><span class="p-away">客胜 <b>'+pct(p.away)+"</b></span></div>";
  h+='<div class="bar"><i class="b-home" style="width:'+(p.home*100)+'%"></i><i class="b-draw" style="width:'+(p.draw*100)+'%"></i><i class="b-away" style="width:'+(p.away*100)+'%"></i></div>';
  var rk=["home","draw","away"].slice().sort(function(a,b){return p[b]-p[a]}),LBL={home:"主胜",draw:"平局",away:"客胜"};
  h+='<div class="sub"><span>主推 <b>'+esc(m.pickLabel||"—")+'</b></span><span>平局第'+(m.drawRank||"—")+'位</span>'+(m.pick&&m.pick!=="draw"?'<span>'+LBL[m.pick]+'与平局差距 '+((p[m.pick]-p.draw)*100).toFixed(1)+' 个百分点</span>':"")+'<span>前两名差距（'+LBL[rk[0]]+"-"+LBL[rk[1]]+") "+((p[rk[0]]-p[rk[1]])*100).toFixed(1)+' 个百分点</span><span>不确定性 '+esc(m.uncertainty||"—")+'</span><span class="stars">'+stars(m.confidence)+"</span></div>";
 }else{
  h+='<div class="sub"><span>数据不全 · 观望（无胜平负概率）</span></div>';
 }
 h+='<div class="detail">';
 var o=m.odds||{};
 h+="<div>赔率：主 "+(o.home||"—")+" / 平 "+(o.draw||"—")+" / 客 "+(o.away||"—")+(m.handicap?" · 让球 "+m.handicap:"")+"</div>";
 if(m.modelBestEdge)h+="<div>价值差最高："+esc(m.modelBestEdge.label)+" "+(m.modelBestEdge.edge*100).toFixed(1)+"%（负数即无价值）</div>";
 if(m.homeForm||m.awayForm)h+="<div>近况：主 "+esc(m.homeForm||"暂无")+" · 客 "+esc(m.awayForm||"暂无")+"</div>";
 if(m.scorePred&&m.scorePred.length)h+="<div>比分参考："+m.scorePred.slice(0,3).map(function(s){return esc(s.label)+" "+pct(s.prob)}).join(" · ")+"</div>";
 (m.explain||[]).forEach(function(x){x=String(x).split(m.home).join(tzh(m.home)).split(m.away).join(tzh(m.away));h+="<div>"+esc(x)+"</div>"});

 h+=formHtml(m);
 if(m.isJc){
  h+='<div class="play" style="border-top:0;padding-top:0"><h4>胜平负赔率（体彩）· 点选加入串单</h4><div class="odds" style="margin:0">'+["home","draw","away"].map(function(k){return '<div class="odd '+(isSel(m.id,"spf",k)?"sel":"")+'" onclick="event.stopPropagation();toggleSel(\''+m.id+'\',\'spf\',\''+k+'\')"><span>'+LBL[k]+'</span><b>'+(o[k]==null?"--":o[k])+'</b><span>概率 '+pct(p[k])+'</span></div>'}).join("")+'</div></div>';
  if(m.valueTip)h+='<div class="valueTip '+esc(m.valueTip.kind)+'">'+esc(m.valueTip.text)+'</div>';
  else if(!has)h+='<div class="valueTip none">无胜平负盘·仅让球，价值差暂无</div>';
  if(m.rqValueTip)h+='<div class="valueTip '+(m.rqValueTip.edge>0?"candidate":"weak")+'">'+esc(m.rqValueTip.text)+'</div>';
  if(m.scoreTop3&&m.scoreTop3.length)h+='<div class="scoreTop"><span class="scoreTopLab">比分前三</span>'+m.scoreTop3.map(function(s){return '<span class="scoreCap"><b>'+esc(s.label)+'</b><span>赔率 '+Number(s.odds).toFixed(2)+'</span></span>'}).join("")+'</div>';
  h+=jcPlays(m);
 }else{
  h+=jcPlays(m);
 }
 h+='<div class="note">评级 '+esc(m.rating||"—")+"（星级口径不变）· 数据来源："+(m.isJc?"竞彩 SP 去水":"参考盘赔率去水")+"</div>";
 h+="</div></div>";return h;
}
function renderList(){
 var ms=(DATA.matches||[]).filter(function(m){return (SRC==="jc"?m.isJc:!m.isJc)&&(SRC!=="jc"||day==="all"||m.dayKey===day)});
 var lg=$("leagueSel").value,q=$("q").value.trim();
 if(lg)ms=ms.filter(function(m){return (lzh(m.league))===lg});
 if(q)ms=ms.filter(function(m){return ((tzh(m.home))+(tzh(m.away))).indexOf(q)>=0});
 var s=$("sortSel").value;
 ms.sort(function(a,b){
  if(s==="draw")return ((b.probs||{}).draw||0)-((a.probs||{}).draw||0);
  if(s==="gap")return (a.gapPp==null?999:a.gapPp)-(b.gapPp==null?999:b.gapPp);
  return String(a.kickoff).localeCompare(String(b.kickoff));});
 $("recNote").textContent=SRC==="jc"?("竞彩在售 "+ms.length+" 场 · 点击卡片展开详情"):("参考赛程 "+ms.length+" 场 · 参考盘来源，不可出票 · 点击卡片展开详情");
 if(!ms.length){
  $("list").innerHTML='<div class="empty">'+(SRC==="jc"?"暂无在售竞彩。":"暂无参考赛程。")+(SRC==="jc"?'<br><button class="btn" id="goRef">查看参考赛程</button>':"")+"</div>";
  var g=$("goRef");if(g)g.onclick=function(){setSrc("ref")};
  return;
 }
 $("list").innerHTML=ms.map(cardHtml).join("");tick();
}
function setSrc(s){SRC=s;$("srcJc").classList.toggle("on",s==="jc");$("srcRef").classList.toggle("on",s==="ref");fillLeagues();renderList()}
function fillLeagues(){
 var seen={},opts='<option value="">全部联赛</option>';
 (DATA.matches||[]).forEach(function(m){if((SRC==="jc")===!!m.isJc){var l=lzh(m.league);if(l&&!seen[l]){seen[l]=1;opts+='<option>'+esc(l)+"</option>"}}});
 $("leagueSel").innerHTML=opts;
}
$("srcJc").onclick=function(){setSrc("jc")};
$("srcRef").onclick=function(){setSrc("ref")};
$("sortSel").onchange=renderList;$("leagueSel").onchange=renderList;$("q").oninput=renderList;
$("list").addEventListener("click",function(e){if(e.target.closest(".detail"))return;var c=e.target.closest(".card");if(!c)return;c.classList.toggle("open");if(c.classList.contains("open"))openCards.add(c.dataset.id);else openCards.delete(c.dataset.id)});
function setOddsSrc(s){ODDS_SRC=s;
 $("oddsJc").classList.toggle("on",s==="jc");
 $("oddsRef").classList.toggle("on",s==="ref");
 $("oddsAll").classList.toggle("on",s==="all");
 renderOdds();}
$("oddsJc").onclick=function(){setOddsSrc("jc")};
$("oddsRef").onclick=function(){setOddsSrc("ref")};
$("oddsAll").onclick=function(){setOddsSrc("all")};
function renderOdds(){
 var all=(DATA.matches||[]).filter(function(m){return m.probs&&m.probs.home!=null});
 var jcN=all.filter(function(m){return m.isJc}).length,refN=all.length-jcN;
 $("oddsCount").textContent="竞彩 "+jcN+" 场 · 参考 "+refN+" 场";
 var ms=all.filter(function(m){return ODDS_SRC==="all"?true:ODDS_SRC==="jc"?m.isJc:!m.isJc});
 if(!ms.length){
  $("oddsBox").innerHTML='<div class="empty">'+(ODDS_SRC==="jc"?"暂无在售竞彩。":"暂无参考场次。")+
   (ODDS_SRC==="jc"&&refN?'<br><button class="btn" id="oddsGoRef">查看参考场次（'+refN+' 场）</button>':"")+"</div>";
  var g=$("oddsGoRef");if(g)g.onclick=function(){setOddsSrc("ref")};
  return;
 }
 ms.sort(function(a,b){return ((b.modelBestEdge||{}).edge||-9)-((a.modelBestEdge||{}).edge||-9)});
 $("oddsBox").innerHTML="<div style='overflow-x:auto'><table><tr><th class='l'>比赛</th><th>来源</th><th>主/平/客概率</th><th>价值差最高</th></tr>"+
  ms.map(function(m){var p=m.probs,e=m.modelBestEdge;
   return "<tr><td class='l'>"+esc(tzh(m.home))+" VS "+esc(tzh(m.away))+"</td><td>"+(m.isJc?"竞彩":"参考")+"</td><td style='white-space:nowrap'>"+pct(p.home)+"/"+pct(p.draw)+"/"+pct(p.away)+"</td><td style='white-space:nowrap'>"+(e?esc(e.label)+" "+(e.edge*100).toFixed(1)+"%":"—")+"</td></tr>"}).join("")+"</table></div>";
}
function actualOf(e){if(!e.score)return null;var a=e.score.split("-");if(a.length<2)return null;var h=+a[0],v=+a[1];return h>v?"主胜":h<v?"客胜":"平局"}
function renderRecord(){
 var box=$("recordBox");
 var led=(DATA.ledger||[]).filter(function(e){return e.result==="命中"||e.result==="未中"});
 var sum=DATA.ledgerSummary||{},all=sum.all||{},dr=sum.draw||{};
 var h='<div class="statgrid">';
 h+='<div class="stat"><b>'+pct(all.hitRate)+'</b><span>方向命中率（'+(all.hits||0)+"/"+(all.settled||0)+"）</span></div>";
 h+='<div class="stat"><b>'+(all.roi==null?"—":(all.roi*100).toFixed(1)+"%")+'</b><span>回报率（模拟每场100元）</span></div>';
 h+='<div class="stat"><b>'+pct(dr.settled?dr.draws/dr.settled:null)+'</b><span>实际平局率（'+(dr.draws||0)+"/"+(dr.settled||0)+"）</span></div>";
 h+='<div class="stat"><b>'+pct(dr.missDrawShare)+'</b><span>错场中的平局占比（'+(dr.missDraw||0)+"/"+(dr.misses||0)+"）</span></div></div>";
 var picks=["主胜","平局","客胜"],mx={};
 picks.forEach(function(p){mx[p]={主胜:0,平局:0,客胜:0}});
 led.forEach(function(e){var a=actualOf(e);if(a&&mx[e.pick])mx[e.pick][a]++});
 h+="<h3>主推与实际赛果（混淆矩阵）</h3><table><tr><th class='l'>主推＼实际</th><th>主胜</th><th>平局</th><th>客胜</th><th>合计</th></tr>";
 picks.forEach(function(p){var t=mx[p].主胜+mx[p].平局+mx[p].客胜;
  h+="<tr><td class='l'>"+p+"</td><td>"+mx[p].主胜+"</td><td class='hl'>"+mx[p].平局+"</td><td>"+mx[p].客胜+"</td><td>"+t+"</td></tr>"});
 h+="</table>";
 h+="<h3>错场归因</h3><div class='note'>未中 "+(dr.misses||0)+" 场：实际平局 "+(dr.missDraw||0)+" 场 · 主客方向错误 "+(dr.missDirection||0)+" 场。平局覆盖率（防平触发且实际平局）："+(dr.guardCoverage==null?"样本不足（旧账本无锁定概率）":pct(dr.guardCoverage))+"</div>";
 h+="<h3>评级分组与平局</h3><table><tr><th class='l'>评级</th><th>已结算</th><th>命中率</th><th>实际平局率</th><th>平均预测平局</th><th>预测偏差</th></tr>";
 ["推荐","谨慎","观望"].forEach(function(g){var a=(sum.groups||{})[g]||{},d=(dr.groups||{})[g]||{};
  h+="<tr><td class='l'>"+g+"</td><td>"+(a.settled||0)+"</td><td>"+pct(a.hitRate)+"</td><td>"+pct(d.drawRate)+"</td><td>"+(d.avgPredDraw==null?"样本不足":pct(d.avgPredDraw))+"</td><td>"+(d.bias==null?"样本不足":(d.bias*100).toFixed(1)+"pp")+"</td></tr>"});
 h+="</table>";
 var byConf={};
 led.forEach(function(e){var c=e.confidence||"?";byConf[c]=byConf[c]||{n:0,hit:0};byConf[c].n++;if(e.result==="命中")byConf[c].hit++});
 h+="<h3>不同星级实际命中率</h3><table><tr><th class='l'>星级</th><th>场次</th><th>命中</th><th>命中率</th></tr>";
 Object.keys(byConf).sort().forEach(function(c){var a=byConf[c];h+="<tr><td class='l'>"+c+" 星</td><td>"+a.n+"</td><td>"+a.hit+"</td><td>"+pct(a.n?a.hit/a.n:null)+"</td></tr>"});
 h+="</table>";
 var byLg={};
 led.forEach(function(e){var l=e.league||"未知";byLg[l]=byLg[l]||{n:0,hit:0,draw:0};byLg[l].n++;if(e.result==="命中")byLg[l].hit++;if(actualOf(e)==="平局")byLg[l].draw++});
 h+="<h3>分联赛统计</h3><table><tr><th class='l'>联赛</th><th>场次</th><th>命中率</th><th>实际平局</th></tr>";
 Object.keys(byLg).sort(function(a,b){return byLg[b].n-byLg[a].n}).forEach(function(l){var a=byLg[l];h+="<tr><td class='l'>"+esc(l)+"</td><td>"+a.n+"</td><td>"+pct(a.hit/a.n)+"</td><td>"+a.draw+"</td></tr>"});
 h+="</table>";
 h+="<h3>平局概率分箱校准</h3><table><tr><th class='l'>预测平局概率</th><th>样本</th><th>平均预测</th><th>实际平局率</th><th>Brier</th><th>防平触发率</th></tr>";
 (dr.bins||[]).forEach(function(b){h+="<tr><td class='l'>"+esc(b.label)+"</td><td>"+b.n+"</td><td>"+(b.avgPred==null?"样本不足":pct(b.avgPred))+"</td><td>"+(b.actualRate==null?"样本不足":pct(b.actualRate))+"</td><td>"+(b.brier==null?"—":b.brier.toFixed(3))+"</td><td>"+(b.guardRate==null?"—":pct(b.guardRate))+"</td></tr>"});
 h+="</table><div class='note'>只统计有锁定概率的已结算条目（当前 "+(dr.probN||0)+" 场），旧账本无概率不编造。</div>";
 var mc=sum.modelCompare||{},mn=mc.n||0;
 h+="<h3>模型与市场基准对照</h3><div class='note'>当前样本 "+mn+" 场（"+(mc.days||0)+" 个销售日）｜50初步｜100趋势｜300观察｜2000场+60日正式检查｜当前阶段："+esc(mc.stage||"积累中")+"</div>";
 h+="<table><tr><th class='l'>指标</th><th>市场去水</th><th>天机模型（v4b影子）</th></tr>";
 var mk=mc.market,vk=mc.v4b;
 [["胜平负命中率",mk?pct(mk.hitRate):null,vk?pct(vk.hitRate):null],
  ["平局识别率（防平触发覆盖）",mk?pct(mk.drawRecall):null,vk?pct(vk.drawRecall):null],
  ["Brier Score",mk?mk.brier.toFixed(4):null,vk?vk.brier.toFixed(4):null],
  ["Log Loss",mk?mk.logLoss.toFixed(4):null,vk?vk.logLoss.toFixed(4):null],
  ["平局概率偏差",mk?(mk.drawBias*100).toFixed(1)+"pp":null,vk?(vk.drawBias*100).toFixed(1)+"pp":null]
 ].forEach(function(r){
  h+="<tr><td class='l'>"+r[0]+"</td><td>"+(r[1]==null?"样本不足（"+mn+"/50）":r[1])+"</td><td>"+(r[2]==null?(mc.v4bStatus==="未采集"?"未采集":"样本不足（影子验证中 "+(mc.v4bN||0)+"/50）"):r[2])+"</td></tr>"});
 h+="</table><div class='note'>同场次、同赛前截点比较；50场只看方向、100场看趋势、300场观察，均不作转正依据；2000场且60个比赛日才正式检查，禁止模拟填充。v4b 概率只进快照/信号日志、未采集进账本对照，本列如实标未采集；v4b 相对去水基准暂无已证明增量，过晋级门禁前不转正。</div>";
 h+="<h3>账本明细</h3><div style='overflow:auto'><table><tr><th>日期</th><th>编号</th><th>联赛</th><th>对阵</th><th>主推</th><th>SP</th><th>分组</th><th>比分</th><th>结果</th><th>返还</th></tr>"+
  (DATA.ledger||[]).map(function(r){return "<tr><td>"+esc(String(r.saleDay||"").slice(5))+"</td><td>"+esc(r.code||"")+"</td><td>"+esc(r.league||"")+"</td><td class='l'>"+esc(r.match||"")+"</td><td>"+esc(r.pick||"")+"</td><td>"+(r.sp==null?"":r.sp)+"</td><td>"+esc(r.group||"")+"</td><td>"+esc(r.score||"—")+"</td><td>"+esc(r.result||((r.kickoff&&new Date(String(r.kickoff).replace(" ","T")+":00+08:00")<new Date())?"待结算":"未开赛"))+"</td><td>"+(r.return==null?"—":r.return)+"</td></tr>"}).join("")+"</table></div>";
 box.innerHTML=h;
}
$("fbClose").onclick=function(){$("fbModal").style.display="none"};
$("fbModal").addEventListener("click",function(e){if(e.target.id==="fbModal")$("fbModal").style.display="none"});
$("fbBtn").onclick=async function(){
 var text=$("fbText").value.trim(),contact=$("fbContact").value.trim(),msg=$("fbMsg");
 if(text.length<2){msg.textContent="先写两句建议再提交";return}
 msg.textContent="提交中…";$("fbBtn").disabled=true;
 try{
  var r=await fetch("/api/feedback",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({text:text,contact:contact})});
  var d=await r.json();if(!r.ok)throw new Error(d.error||"提交失败");
  $("fbText").value="";msg.textContent="";$("fbModal").style.display="flex";
 }catch(e){msg.textContent=e.message||"提交失败，请稍后再试"}
 $("fbBtn").disabled=false;
};

function renderBottom(){const sel=slips[curSlip].sel,n=Object.keys(sel).length;
 const legs=Object.entries(sel);let comb=1;legs.forEach(([id])=>{const m=DATA.matches.find(x=>x.id===id),v=selOf(id);if(m&&v)comb*=Math.max(...v.keys.map(k=>playOdds(m,v.play,k)||1))});
 $('bottomSlip').innerHTML=`<div class="bsInner"><span>串关单（${esc(slips[curSlip].name)}）：${n?n+'场 · 最高组合赔率 '+comb.toFixed(2):'点任意玩法赔率加入串单'}</span><button class="btn" onclick="document.querySelector('[data-tab=slip]').click()">去组串单</button></div>`;}
const PLAY={spf:'胜平负',rq:'让球胜平负',bf:'比分',jq:'总进球数',bqc:'半全场'};
function selOf(id){const v=slips[curSlip].sel[id];if(!v)return null;return Array.isArray(v)?{play:'spf',keys:v}:v}
function isSel(id,play,k){const v=selOf(id);return !!v&&v.play===play&&v.keys.includes(k)}
function devigJS(d){const ks=Object.keys(d||{}).filter(k=>d[k]>1);const t=ks.reduce((a,k)=>a+1/d[k],0);const o={};ks.forEach(k=>o[k]=(1/d[k])/t);return o}
function playOdds(m,play,k){if(play==='spf')return m.odds?.[k];if(play==='rq')return m.handicapOdds?.[k];
 if(play==='bf')return m.scoreOdds?.[k];if(play==='jq')return m.goalOdds?.[k];if(play==='bqc')return m.halfOdds?.[k]}
function playProb(m,play,k){if(play==='spf')return m.probs?.[k]||0;if(play==='rq')return m.handicapProbs?.[k]||0;
 if(play==='bf'){const o=(m.scoreOptions||[]).find(x=>x.label===k);return o?o.prob:0}
 if(play==='jq')return devigJS(m.goalOdds)[k]||0;if(play==='bqc')return devigJS(m.halfOdds)[k]||0;return 0}
function optLabel(play,k){if(play==='spf'||play==='rq')return LBL[k];if(play==='jq')return k==='7'?'7球以上':k+'球';
 if(play==='bqc'){const W={'3':'胜','1':'平','0':'负'};return W[k[0]]+W[k[2]]}return k}
function playOutcomes(m,play){if(play==='spf'||play==='rq')return['home','draw','away'];
 if(play==='bf')return Object.keys(m.scoreOdds||{});if(play==='jq')return Object.keys(m.goalOdds||{});
 if(play==='bqc')return Object.keys(m.halfOdds||{});return[]}
let toastTimer=null;
function toast(msg){const t=$('toast');t.textContent=msg;t.style.display='block';
 clearTimeout(toastTimer);toastTimer=setTimeout(()=>t.style.display='none',2600)}
function playGrid(title,cells,cls){return `<div class="play"><h4>${title}</h4><div class="grid ${cls}">${cells}</div></div>`}
let openPlays=new Set(),closedPlays=new Set();
function toggleFold(el,id,play){const key=id+'|'+play,willOpen=!el.parentElement.open;
 if(willOpen){openPlays.add(key);closedPlays.delete(key)}else{closedPlays.add(key);openPlays.delete(key)}}
function foldOpen(m,play){const key=m.id+'|'+play,v=selOf(m.id);
 return !closedPlays.has(key)&&(openPlays.has(key)||(v&&v.play===play))}
function foldPlay(m,play,title,cells,cls,count){
 return `<details class="play"${foldOpen(m,play)?' open':''}><summary onclick="event.stopPropagation();toggleFold(this,'${m.id}','${play}')">${title} · 点开看全部${count}项</summary><div class="grid ${cls}" style="margin-top:6px">${cells}</div></details>`}
function cell(m,play,k,label){const odds=playOdds(m,play,k);
 if(odds==null)return `<div class="cell" style="cursor:default"><span>${esc(label)}</span><b>暂无</b></div>`;
 return `<div class="cell ${isSel(m.id,play,k)?'sel':''}" onclick="event.stopPropagation();toggleSel('${m.id}','${play}','${k}')"><span>${esc(label)}</span><b>${odds}</b></div>`}
function formHtml(m){
 const side=(name,form,record,rank)=>{
  const chips=String(form||'').split('').map(c=>c==='W'?'<span class="fw">胜</span>':c==='D'?'<span class="fd">平</span>':c==='L'?'<span class="fl">负</span>':'').join('');
  const rec=String(record||'').split('-');
  const recTxt=rec.length===3?`赛季${rec[0]}-${rec[1]}-${rec[2]}`:(record?'赛季'+esc(record):'');
  return `<div class="formRow"><span class="formTeam">${esc(tzh(name))}</span><span class="formSeg">${chips?'近5场 '+chips:'近况暂无'}</span><span class="formSeg">${recTxt}</span><span class="formSeg">${rank?'第'+rank+'名':''}</span></div>`};
 return `<div class="formBox"><div class="formTitle">近况</div>${side(m.home,m.homeForm,m.homeRecord,m.homeRank)}${side(m.away,m.awayForm,m.awayRecord,m.awayRank)}</div>`}
function jcPlays(m){
 if(!m.isJc){const pred=(m.scorePred||[]).map(s=>`<span class="scoreCap"><b>${esc(s.label)}</b><span>概率 ${pct(s.prob)}</span></span>`).join('');
  return `<div class="refNote">参考盘无体彩比分/让球/总进球/半全场玩法，仅胜平负参考赔率，不可出票；比分玩法只在竞彩在售场次有。</div>${pred?`<div class="scoreTop"><span class="scoreTopLab">参考比分预测（模型估算·不可出票）</span>${pred}</div>`:''}`;}
 let h='';
 const hc=m.handicap||0, hlabel=hc>0?`主队受让${hc}球`:hc<0?`主队让${-hc}球`:'让球';
 h+=playGrid(`让球胜平负（${hlabel}）`,['home','draw','away'].map(k=>cell(m,'rq',k,LBL[k])).join(''),'g3');
 const so=m.scoreOdds||{};
 if(Object.keys(so).length){
  const grp=(name,keys)=>`<div class="note" style="margin:6px 0 3px">${name}</div><div class="grid g4">${keys.filter(k=>so[k]).map(k=>cell(m,'bf',k,k)).join('')}</div>`;
  const keys=Object.keys(so);
  h+=`<details class="play"${foldOpen(m,'bf')?' open':''}><summary onclick="event.stopPropagation();toggleFold(this,'${m.id}','bf')">比分赔率（体彩）· 点开看全部${keys.length}项</summary>`
   +grp('主胜比分',keys.filter(k=>k==='胜其它'||(k.includes(':')&&+k.split(':')[0]>+k.split(':')[1])))
   +grp('平局比分',keys.filter(k=>k==='平其它'||(k.includes(':')&&k.split(':')[0]===k.split(':')[1])))
   +grp('客胜比分',keys.filter(k=>k==='负其它'||(k.includes(':')&&+k.split(':')[0]<+k.split(':')[1])))
   +'</details>';
 }else h+=playGrid('比分赔率（体彩）',cell(m,'bf','','比分'),'g3');
 h+=foldPlay(m,'jq','总进球数',['0','1','2','3','4','5','6','7'].map(k=>cell(m,'jq',k,k==='7'?'7球以上':k+'球')).join(''),'g8',8);
 const HW={'3':'胜','1':'平','0':'负'};
 h+=foldPlay(m,'bqc','半全场',['3-3','3-1','3-0','1-3','1-1','1-0','0-3','0-1','0-0'].map(k=>cell(m,'bqc',k,HW[k[0]]+HW[k[2]])).join(''),'g3',9);
 return h;}
function preSale(m){const n=Date.now();return m.state==='pre'&&(!m.isJc||(!m.isEnd&&m.isActive!==false))&&(!m.buyEndTime||new Date(m.buyEndTime.replace(' ','T')+'+08:00')>n)&&(!m.kickoff||new Date(m.kickoff.replace(' ','T')+'+08:00')>n)}
function topPicks(n){return DATA.matches.filter(m=>m.isJc&&(day==='all'?m.dayKey===(DATA.saleDays?.[0]||DATA.today):m.dayKey===day)&&preSale(m)&&m.pick&&!m.oddsIncomplete)
 .slice().sort((a,b)=>((b.isJc?1:0)-(a.isJc?1:0))||((b.confidence||0)-(a.confidence||0))||((b.probs?.[b.pick]||0)-(a.probs?.[a.pick]||0))||String(a.kickoff||'').localeCompare(String(b.kickoff||''))||String(a.id).localeCompare(String(b.id))).slice(0,n)}
function renderHero(){if(SRC!=="jc"){$('hero').innerHTML='';return}const t=topPicks(5);if(!t.length){$('hero').innerHTML='';return}
 const _dk=day==='all'?(DATA.saleDays?.[0]||DATA.today):day;const main=DATA.matches.find(m=>m.id===DATA.heroId&&m.isJc&&m.dayKey===_dk&&preSale(m)&&m.pick&&!m.oddsIncomplete)||t[0];
 $('hero').innerHTML=`<div class="card" style="background:linear-gradient(135deg,#0b5d3b,#12805c);color:#fff">
 <div style="font-size:13px;opacity:.85">今日主推票</div>
 <div class="teams" style="color:#fff">${esc(tzh(main.home))} VS ${esc(tzh(main.away))}</div>
 <div style="font-size:14px;white-space:nowrap;margin-top:4px">推荐：${esc(main.pickLabel||'')}　赔率：${main.odds?.[main.pick]??'--'}　概率：${pct(main.probs?.[main.pick])}</div>
 <div style="font-size:14px;white-space:nowrap;margin-top:2px">评级：${esc(main.rating)} ${'★'.repeat(main.confidence||1)}${'☆'.repeat(5-(main.confidence||1))}${main.cover?'　第二名：'+esc(LBL[main.cover]||''):''}</div>
</div>
 <div class="card"><b>稳胆榜</b><div class="note">按信心星与主推概率排序，竞彩在售优先；参考盘不可出票。</div>
 ${t.map((m,i)=>`<div class="rankRow">
 <div class="rankLeft" style="font-size:${(tzh(m.home).length+tzh(m.away).length)<=8?16:(tzh(m.home).length+tzh(m.away).length)<=10?14.5:(tzh(m.home).length+tzh(m.away).length)<=12?13.5:(tzh(m.home).length+tzh(m.away).length)<=14?12.5:12}px">${i+1}. <span class="rankTeam">${esc(tzh(m.home))}</span> VS <span class="rankTeam">${esc(tzh(m.away))}</span></div>
 <div class="rankRight"><div class="rankLine"><span class="rankLab">推荐：</span><span class="rankVal">${esc(m.pickLabel||'')}</span></div>
 <div class="rankLine"><span class="rankLab">赔率：</span><span class="rankVal">${m.odds?.[m.pick]??'--'}</span></div>
 <div class="rankLine"><span class="rankLab">胜率：</span><span class="rankVal">${pct(m.probs?.[m.pick])}</span></div>
 <div class="rankStars">${'★'.repeat(m.confidence||1)}${'☆'.repeat(5-(m.confidence||1))}</div></div></div>`).join('')}</div>${valueBoardHtml()}`;}
function valueBoardHtml(){const _dk=day==='all'?(DATA.saleDays?.[0]||DATA.today):day;const _vb=(DATA.valueBoard||[]).filter(v=>{const m=DATA.matches.find(x=>x.id===v.id);return m&&m.isJc&&m.dayKey===_dk&&preSale(m)&&m.pick&&!m.oddsIncomplete});const vb=_vb.length?_vb:DATA.matches.filter(m=>m.isJc&&m.dayKey===_dk&&preSale(m)&&m.pick&&!m.oddsIncomplete&&m.modelBestEdge).sort((a,b)=>b.modelBestEdge.edge-a.modelBestEdge.edge).slice(0,3).map(m=>({home:m.home,away:m.away,label:m.modelBestEdge.label,odds:m.odds?.[m.modelBestEdge.key],edge:m.modelBestEdge.edge,confidence:m.confidence||1}));
 const hasPos=vb.some(v=>v.edge>0);
 const rows=vb.map((v,i)=>`<div class="rankRow"><div class="rankLeft" style="font-size:${(tzh(v.home).length+tzh(v.away).length)<=10?15:(tzh(v.home).length+tzh(v.away).length)<=13?13.5:12.5}px">${i+1}. <span class="rankTeam">${esc(tzh(v.home))}</span> VS <span class="rankTeam">${esc(tzh(v.away))}</span></div><div class="rankRight"><div class="rankLine"><span class="rankLab">方向：</span><span class="rankVal">${esc(v.label)}</span></div><div class="rankLine"><span class="rankLab">赔率：</span><span class="rankVal">${v.odds??'--'}</span></div><div class="rankLine"><span class="rankLab">价值差：</span><span class="rankVal" style="color:${v.edge>0?'#0b5d3b':'#8a97a3'}">${v.edge>=0?'+':''}${(v.edge*100).toFixed(1)}%</span></div><div class="rankStars">${'★'.repeat(v.confidence||1)}${'☆'.repeat(5-(v.confidence||1))}</div></div></div>`).join('');
 return `<div class="card"><b>价值榜</b><div class="note">按基准概率×赔率算价值差排序，只提示不改账本主推；${hasPos?'价值差为正才算候选。':'今日无正价值场次，观望为主，下表为最接近的场次。'}</div>${rows||'<div class="note">今日无正价值场次，观望为主。</div>'}</div>`;}
function toggleSel(id,play,k){const s=slips[curSlip].sel;let v=selOf(id);
 if(v&&v.play!==play){toast('同一场一张票只能选一种玩法，已用「'+PLAY[play]+'」替换「'+PLAY[v.play]+'」');v={play,keys:[k]}}
 else if(!v){v={play,keys:[k]}}
 else{const i=v.keys.indexOf(k);if(i>=0)v.keys.splice(i,1);else v.keys.push(k)}
 if(v.keys.length)s[id]=v;else delete s[id];
 renderList();renderHero();renderBottom();renderSlip();}
function tick(){document.querySelectorAll('.countdown').forEach(el=>{
 if(!el.dataset.end)return;const end=new Date(el.dataset.end.replace(' ','T')+'+08:00'); let sec=Math.floor((end-Date.now())/1000);
 if(sec<0){el.textContent='已停售';return}
 const h=Math.floor(sec/3600),mi=Math.floor(sec%3600/60),s=sec%60;
 el.textContent=(h?h+'小时':'')+mi+'分'+String(s).padStart(2,'0')+'秒';});
document.querySelectorAll('[data-kick]').forEach(el=>{
 if(!el.dataset.kick)return;const end=new Date(el.dataset.kick.replace(' ','T')+':00+08:00');let sec=Math.floor((end-Date.now())/1000);
 if(sec<0){el.textContent='即将开赛';return}
 const h=Math.floor(sec/3600),mi=Math.floor(sec%3600/60),s=sec%60;
 el.textContent=(h?h+'小时':'')+mi+'分'+String(s).padStart(2,'0')+'秒';});}
setInterval(tick,1000);
// ---- 串单 ----
function combos(arr,k){if(k===0)return[[]];if(arr.length<k)return[];
 const [h,...t]=arr;return combos(t,k-1).map(c=>[h,...c]).concat(combos(t,k));}
function renderSlip(){
 $('slipTabs').innerHTML=slips.map((s,i)=>`<button class="${i===curSlip?'on':''}" onclick="curSlip=${i};renderSlip();renderList();renderHero();renderBottom()">${esc(s.name)}</button>`).join('');
 const sel=slips[curSlip].sel, legs=Object.keys(sel).map(id=>({m:DATA.matches.find(x=>x.id===id),v:selOf(id)})).filter(x=>x.m&&x.v);
 $('slipList').innerHTML=legs.length?legs.map(({m,v})=>`<div class="card"><div class="teams" style="font-size:15px">${esc(m.jcCode||'参考盘·不可出票')} ${esc(tzh(m.home))} VS ${esc(tzh(m.away))}</div>
 <div class="info">玩法：<b>${PLAY[v.play]}</b>${v.play==='rq'?'（'+(m.handicap<0?'主队让'+(-m.handicap)+'球':m.handicap>0?'主队受让'+m.handicap+'球':'')+'）':''} · 点选项可取消，回「推荐」可加选/换玩法</div>
 <div>${v.keys.map(k=>`<span class="chip" onclick="event.stopPropagation();toggleSel('${m.id}','${v.play}','${k}')">${esc(optLabel(v.play,k))} @ ${playOdds(m,v.play,k)??'--'} ×</span>`).join('')}</div></div>`).join('')
 :'<div class="card">还没选场次，去「推荐」点任意玩法赔率加入：胜平负、让球、比分、总进球、半全场都能串。</div>';
 const n=legs.length, box=$('slipCalc');
 if(n<1){box.innerHTML='选好场次后这里算注数、组合赔率、最高奖金与理论命中率。';return}
 const limit=Math.min(...legs.map(({v})=>v.play==='bf'?4:8));
 const over=n>limit, eff=Math.min(n,limit);
 const plays=[...new Set(legs.map(({v})=>PLAY[v.play]))].join('＋');
 const opts=[]; for(let k=1;k<=eff;k++)opts.push({label:over?(n+'场选'+k+'串1'+(k<eff?'＋'+eff+'串1':'')):(n+'串'+(k===n?1:combos(legs.map((_,i)=>i),k).length+1)),ks:k<eff?[k,eff]:[eff]});
 const full={label:(over?n+'场·':'')+eff+'串'+Array.from({length:eff-1},(_,i)=>combos(legs.map((_,j)=>j),i+2).length).reduce((a,b)=>a+b,0)+'（容错全包）',ks:Array.from({length:eff-1},(_,i)=>i+2)};
 const allOpts=eff>=3?[...opts.slice(1),full]:opts;
 box.innerHTML=`<div>串关方式：${plays}${legs.length>1&&new Set(legs.map(({v})=>v.play)).size>1?'（混合过关）':''} · 已选 ${n} 场 · 本票上限 ${limit} 串1${over?` · <b style="color:#c0392b">已超上限，请删减到 ${limit} 场以内才能出票</b>`:''}</div>
 过关方式 <select id="passType">${allOpts.map((o,i)=>`<option value="${i}">${o.label}</option>`).join('')}</select>
 总金额 <input id="stake" type="number" value="100" min="2"> 元 <span id="calcOut"></span>`;
 const calc=()=>{const o=allOpts[+$('passType').value], stake=+$('stake').value||0;
  let bets=0,maxPay=0,hitProb=0;
  for(const k of o.ks)for(const sub of combos(legs.map((_,i)=>i),k)){
   bets+=sub.reduce((a,i)=>a*legs[i].v.keys.length,1);
   maxPay+=sub.reduce((a,i)=>a*Math.max(...legs[i].v.keys.map(key=>playOdds(legs[i].m,legs[i].v.play,key)||1)),1);}
  // 理论命中率：按各玩法全部结果枚举（比分31项等），组合数过大时跳过
  const outs=legs.map(({m,v})=>playOutcomes(m,v.play));
  const scenarios=outs.reduce((a,x)=>a*Math.max(x.length,1),1);
  if(scenarios<=300000){const idx=new Array(n).fill(0);
   for(let s=0;s<scenarios;s++){let prob=1;const out=[];
    for(let i=0;i<n;i++){out.push(outs[i][idx[i]]);prob*=playProb(legs[i].m,legs[i].v.play,outs[i][idx[i]])}
    let win=false;
    for(const k of o.ks)for(const sub of combos(legs.map((_,i)=>i),k))
     if(sub.every(i=>legs[i].v.keys.includes(out[i])))win=true;
    if(win)hitProb+=prob;
    for(let i=n-1;i>=0;i--){idx[i]++;if(idx[i]<outs[i].length)break;idx[i]=0}}}
  const per=bets?stake/bets:0;
  $('calcOut').innerHTML=`<br>${n}场 · 共 <b>${bets}</b> 注 · 每注 ${per.toFixed(2)} 元 · 最高奖金约 <b>${(maxPay*per).toFixed(2)}</b> 元${scenarios<=300000?` · 理论命中率（至少中一注）约 <b>${pct(hitProb)}</b>`:' · 场次/选项太多，理论命中率略'}`;};
 $('passType').onchange=calc;$('stake').oninput=calc;calc();}
$('newSlip').onclick=()=>{slips.push({name:'串单'+(slips.length+1),sel:{}});curSlip=slips.length-1;renderSlip();renderList();renderHero();renderBottom()};
$('delSlip').onclick=()=>{if(slips.length>1){slips.splice(curSlip,1);curSlip=0;renderSlip();renderList();renderHero();renderBottom()}};
$('clearSlip').onclick=()=>{slips[curSlip].sel={};renderSlip();renderList();renderHero();renderBottom()};
function renderMove(){const ms=DATA.matches.filter(m=>m.isJc&&m.probs&&m.refProbs&&m.refProbs.home!=null).slice(0,12);
 $('moveList').innerHTML=ms.map(m=>{const pts=['home','draw','away'].map(k=>{
   const a=m.refProbs[k]*100,b=m.probs[k]*100;
   return `<div class="spark"><span style="width:38px">${LBL[k]}</span>
   <svg width="120" height="26"><polyline points="4,${24-a*0.22} 116,${24-b*0.22}" fill="none" stroke="#0d7a4a" stroke-width="2"/>
   <circle cx="4" cy="${24-a*0.22}" r="3" fill="#8a97a3"/><circle cx="116" cy="${24-b*0.22}" r="3" fill="#0d7a4a"/></svg>
   <span class="note">参考 ${pct(m.refProbs[k])} → 竞彩 ${pct(m.probs[k])}</span></div>`}).join('');
  return `<div class="card"><div class="teams" style="font-size:15px">${esc(tzh(m.home))} VS ${esc(tzh(m.away))}</div>${pts}</div>`}).join('')
  ||'<div class="card">暂无可对比场次</div>';}

// ---- 直播 ----
const EVZH={'Goal':'进球','Penalty - Scored':'点球进球','Penalty':'点球','Own Goal':'乌龙球','Yellow Card':'黄牌','Red Card':'红牌','Second Yellow Card':'两黄变红','Substitution':'换人','Kickoff':'开球','Halftime':'中场','Full Time':'完场','VAR':'视频裁判'};
function evLabel(e){if(e.scoring)return e.penalty?'点球进球':e.ownGoal?'乌龙球':'进球';
 if(e.red)return'红牌';if(e.yellow)return'黄牌';return EVZH[e.type]||e.type||'事件'}
function statNum(m,side,k){const v=m.liveStats?.[side]?.[k];const n=parseFloat(v);return isNaN(n)?null:n}
function statBars(m){const rows=[['控球率','possessionPct','%'],['射门','totalShots',''],['射正','shotsOnTarget',''],['角球','wonCorners',''],['犯规','foulsCommitted','']];
 let h='';for(const[lab,k,suf]of rows){const a=statNum(m,'home',k),b=statNum(m,'away',k);
  if(a==null&&b==null)continue;const t=(a||0)+(b||0)||1;
  h+=`<div class="statBar"><span class="v">${a??'--'}${suf}</span><span class="bar r"><i style="width:${(a||0)/t*100}%"></i></span><span class="lab">${lab}</span><span class="bar"><i style="width:${(b||0)/t*100}%"></i></span><span class="v">${b??'--'}${suf}</span></div>`}
 return h}
function liveCard(m){const st=m.state||'pre';
 const kw=encodeURIComponent(tzh(m.home)+' '+tzh(m.away)+' 直播');
 const badge=st==='in'?`<span class="liveBadge">直播中 ${esc(m.clock||'')}</span>`
  :st==='post'?`<span class="liveBadge fin">${esc(m.statusDetail||'已完场')}</span>`
  :`<span class="liveBadge pre">未开赛</span>`;
 let hp=statNum(m,'home','possessionPct');if(hp!=null&&(hp<=0||hp>=100))hp=null;
 const hasSand=st!=='pre'||statsHas(m.liveStats)||(m.liveEvents||[]).length>0;
 const shotSvg=(m.shots&&m.shots.length)?`<svg class="shotSvg" viewBox="0 0 100 100" preserveAspectRatio="none">${m.shots.map(sh=>{const mir=sh.side==='away';const x1=mir?100-sh.x:sh.x,x2=mir?100-sh.x2:sh.x2;const col=sh.goal?'#ffd54f':mir?'#ff9e57':'#ffffff';return `<line x1="${x1}" y1="${sh.y}" x2="${x2}" y2="${sh.y2}" stroke="${col}" stroke-width="${sh.goal?1.6:0.8}" opacity="${sh.goal?1:0.65}"><title>${esc(sh.clock)} ${sh.side==='home'?esc(tzh(m.home)):esc(tzh(m.away))} ${sh.goal?'进球':'射门'}轨迹</title></line><circle cx="${x1}" cy="${sh.y}" r="${sh.goal?1.6:1}" fill="${col}"/>`}).join('')}</svg>`:'';
 const pitch=hasSand?`<div class="pitch" style="--hp:${hp==null?50:hp}%"><span class="boxL"></span><span class="boxR"></span>${shotSvg}
  <span class="pLab" style="left:10px">${esc(tzh(m.home))}${hp==null?'':' 控球'+hp+'%'}</span>
  <span class="pLab" style="right:10px">${esc(tzh(m.away))}${hp==null?'':' 控球'+(100-hp).toFixed(1)+'%'}</span></div>`:'';
 const evs=(m.liveEvents||[]).filter(e=>e.scoring||e.yellow||e.red);
 const marks=evs.map(e=>{const min=parseInt(e.clock)||0;const left=Math.min(98,Math.max(2,min/95*100));
  return `<span class="mk" style="left:${left}%" title="${esc(e.clock)} ${evLabel(e)}">${e.scoring?'⚽':e.red?'🟥':'🟨'}</span>`}).join('');
 const evHtml=st==='pre'?'':(evs.length?`<div class="tline">${marks}</div><div class="evList">${evs.map(e=>`${esc(e.clock)} ${e.scoring?'⚽':e.red?'🟥':'🟨'} ${evLabel(e)} · ${esc(e.side==='home'?tzh(m.home):e.side==='away'?tzh(m.away):'')}${e.players&&e.players.length?' · '+esc(e.players.join('、')):''}`).join('<br>')}</div>`
  :'<div class="note">暂无进球/红黄牌事件数据</div>');
 const when=st==='pre'?`<div class="info">北京时间 ${esc((m.kickoff||'').slice(5))} 开赛 · 倒计时 <span class="countdown" data-kick="${esc(m.kickoff||'')}">--</span></div>`:'';
 const score=st==='pre'?'':`<div class="liveScore">${esc(m.homeScore??0)} : ${esc(m.awayScore??0)}</div>`;
 return `<div class="card"><div class="meta"><span>${esc(lzh(m.league))}</span>${badge}<span>${m.isJc?'竞彩在售':'参考场次'}</span></div>
 <div class="teams" style="text-align:center">${esc(tzh(m.home))} VS ${esc(tzh(m.away))}</div>${score}${when}${pitch}${(m.shots&&m.shots.length)?'<div class="note">重点时刻轨迹：箭头线为射门起点→落点（真实坐标），黄线进球、白线主队射门、橙线客队射门，点线可看分钟。</div>':''}${hasSand?statBars(m):''}${evHtml}</div>`}
// 沙盘只增不减：新数据为空/为0/状态倒退时保留旧统计、事件、比分
const LIVE_KEEP={};const ST_RANK={pre:0,in:1,post:2};let LIVE_AUTH={},LIVE_AT='';
function statsHas(st){if(!st)return false;for(const side of['home','away']){const o=st[side]||{};
 for(const k in o){const n=parseFloat(o[k]);if(!isNaN(n)&&n>0)return true}}return false}
function mergeStats(oldSt,newSt){if(!statsHas(newSt))return oldSt||newSt||{};
 if(!statsHas(oldSt))return newSt;const out={home:{...(oldSt.home||{})},away:{...(oldSt.away||{})}};
 for(const side of['home','away']){for(const k in (newSt[side]||{})){const nv=parseFloat(newSt[side][k]);
  const ov=parseFloat(out[side][k]);
  if(isNaN(nv))continue;
  if(k==='possessionPct'){if(nv>0&&nv<100)out[side][k]=newSt[side][k];continue}
  if(isNaN(ov)||nv>=ov)out[side][k]=newSt[side][k];}}
 return out}
function keepLive(m){if(!m||!m.espnId)return;const k=LIVE_KEEP[m.espnId]||(LIVE_KEEP[m.espnId]={});
 k.liveStats=mergeStats(k.liveStats,m.liveStats);
 if((m.liveEvents||[]).length>=(k.liveEvents||[]).length)k.liveEvents=m.liveEvents||[];if((m.shots||[]).length>=(k.shots||[]).length)k.shots=m.shots||[];
 if((ST_RANK[m.state]??0)>=(ST_RANK[k.state]??0)){k.state=m.state;k.clock=m.clock;k.statusDetail=m.statusDetail}
 for(const f of['homeScore','awayScore']){const n=parseFloat(m[f]);
  if(!isNaN(n)&&(k[f]==null||n>=parseFloat(k[f])))k[f]=m[f]}}
function applyKeep(m){if(!m||!m.espnId)return m;keepLive(m);const k=LIVE_KEEP[m.espnId];
 m.liveStats=mergeStats(m.liveStats,k.liveStats);
 if((k.liveEvents||[]).length>(m.liveEvents||[]).length)m.liveEvents=k.liveEvents;if((k.shots||[]).length>(m.shots||[]).length)m.shots=k.shots;
 if((ST_RANK[k.state]??0)>(ST_RANK[m.state]??0)){m.state=k.state;m.clock=k.clock;m.statusDetail=k.statusDetail}
 for(const f of['homeScore','awayScore'])if(k[f]!=null&&(m[f]==null||parseFloat(k[f])>parseFloat(m[f])))m[f]=k[f];
 keepLive(m);return m}
function mergeLiveEvent(m,e){if(!e)return m;
 const cand={...m,...e};cand.liveStats=mergeStats(m.liveStats,e.liveStats);
 cand.liveEvents=(e.liveEvents||[]).length>=(m.liveEvents||[]).length?(e.liveEvents||[]):(m.liveEvents||[]);cand.shots=(e.shots||[]).length>=(m.shots||[]).length?(e.shots||[]):(m.shots||[]);
 if((ST_RANK[e.state]??0)<(ST_RANK[m.state]??0)){cand.state=m.state;cand.clock=m.clock;cand.statusDetail=m.statusDetail}
 for(const f of['homeScore','awayScore'])if(m[f]!=null&&parseFloat(m[f])>parseFloat(e[f]??-1))cand[f]=m[f];
 Object.assign(m,cand);return applyKeep(m)}
function authoritative(m){const e=m.espnId&&LIVE_AUTH[m.espnId];if(!e)return applyKeep(m);
 const out={...m,...e,isJc:m.isJc,jcCode:m.jcCode};
 if(!statsHas(e.liveStats)&&statsHas(m.liveStats))out.liveStats=m.liveStats;
 if(!(e.liveEvents||[]).length&&(m.liveEvents||[]).length)out.liveEvents=m.liveEvents;
 if(!(e.shots||[]).length&&(m.shots||[]).length)out.shots=m.shots;
 keepLive(out);return out}
function renderLive(){const ms=(DATA.matches||[]).filter(m=>m.isJc).map(m=>authoritative(m));
 const live=ms.filter(m=>m.state==='in');
 const fin=ms.filter(m=>m.state==='post').slice(-8).reverse();
 const soon=ms.filter(m=>m.state==='pre')
  .sort((a,b)=>String(a.kickoff).localeCompare(String(b.kickoff))).slice(0,12);
 let h='';
 if(live.length)h+='<div class="dayHead">正在直播</div>'+live.map(liveCard).join('');
 else h+='<div class="card">当前没有进行中的比赛，下面是今日赛程，开赛后这里自动变成直播沙盘。</div>';
 if(soon.length)h+='<div class="dayHead">今日赛程</div>'+soon.map(liveCard).join('');
 if(fin.length)h+='<div class="dayHead">已完场</div>'+fin.map(liveCard).join('');
 $('liveBox').innerHTML=(LIVE_AT?'<div class="note" style="text-align:right">直播数据更新 '+esc(LIVE_AT)+' · 每20秒刷新</div>':'')+h;tick();}
let LIVE_LOADING=false;
async function refreshLive(){if(LIVE_LOADING)return;LIVE_LOADING=true;
 try{const ctl=new AbortController();const timer=setTimeout(()=>ctl.abort(),20000);
  const r=await fetch('/api/live?t='+Date.now(),{signal:ctl.signal,cache:'no-store'});clearTimeout(timer);
  if(!r.ok)throw new Error('HTTP '+r.status);
  const d=await r.json();
  if(!d||!Array.isArray(d.events)||!d.events.length)throw new Error('空直播数据');
  LIVE_AUTH={};d.events.forEach(e=>{LIVE_AUTH[e.espnId]=e;keepLive(e)});LIVE_AT=d.fetchedAt||'';
  if($('tab-live').classList.contains('on'))renderLive();
 }catch(e){setTimeout(()=>{if($('tab-live').classList.contains('on'))refreshLive()},5000)}
 finally{LIVE_LOADING=false}}
setInterval(()=>{if($('tab-live').classList.contains('on'))refreshLive()},20000);
// ---- 数据加载（自动重试，失败保留旧数据不清空）----
let LOAD_OK=false,LOADING=false;
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
function renderDays(){var ds=DATA.saleDays||[];if(day!=="all"&&ds.indexOf(day)<0)day="all";
 $("dayFilter").innerHTML=[["all","全部销售日"]].concat(ds.map(function(d){return[d,d.slice(5)]}))
  .map(function(x){return '<button class="'+(day===x[0]?"on":"")+'" data-day="'+x[0]+'">'+x[1]+"</button>"}).join("");
 $("dayFilter").querySelectorAll("button").forEach(function(b){b.onclick=function(){day=b.dataset.day;renderDays();renderHero();renderList()}});}
function load(){
 fetch("/api/panel?t="+Date.now(),{cache:"no-store"}).then(function(r){return r.json()}).then(function(d){
  if(!d||!Array.isArray(d.matches))throw new Error("空数据");
  (DATA.matches||[]).forEach(keepLive);DATA=d;(DATA.matches||[]).forEach(applyKeep);LOAD_OK=true;
  $("meta").textContent="数据更新 "+(d.fetchedAt||"—")+" · 竞彩 "+(d.jcCount||0)+" 场 · 参考 "+(d.refCount||0)+" 场";
  renderDays();fillLeagues();renderHero();renderList();renderOdds();renderMove();renderRecord();renderSlip();renderBottom();
 }).catch(function(){if(!LOAD_OK){$("meta").textContent="数据加载失败，自动重试中…";$("list").innerHTML='<div class="empty">数据加载中，自动重试中…</div>'}
  setTimeout(load,10000)});
}
load();setInterval(load,5*60*1000);
setInterval(function(){if($("tab-record").classList.contains("on"))load()},60000);
</script></body></html>
"""

INDEX_HTML = PREVIEW_HTML


def main():
    os.makedirs(DATA_DIR, exist_ok=True)
    if STORE.age() is None or STORE.age() > STALE_SEC:
        STORE.refresh()
    threading.Thread(target=auto_refresh_loop, daemon=True).start()
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    print("football-panel listening on %s:%d" % (HOST, PORT), flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
