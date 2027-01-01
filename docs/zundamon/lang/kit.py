"""連載「言語を作る」の共通の部品。台本の書き方、.mf から規則を読んで描く、本物の答えを黒板に出す、確かめる。

せりふは 1 行に 1 つ: `話す人 自分の顔/相手の顔 字幕 | 読み`（相手の顔と読みは省ける）。`@名前` の行で黒板を替える。
字幕は長ければ読点の所で 2 行にする。読みは、YOMI で直し切れない時だけ書く。"""
import functools, pathlib, re, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[2]
for q in (pathlib.Path.home() / 'Documents/cs-history/movie', HERE.parent):
    if str(q) not in sys.path: sys.path.insert(0, str(q))
from board import mark, code, p
from calc import tree
FACES = dict(N='normal', H='happy', W='wow', S='sad', X='shock', C='cry', A='angry', J='jito', Q='huh', D='down', P='smug', Y='shy')
YOMI = [('lean-prolog', 'リーンプロログ'), ('Prolog', 'プロログ'), ('Lean', 'リーン'), ('letrec', 'レットレック'), ('let', 'レット'), ('then', 'ゼン'), ('else', 'エルス'), ('if', 'イフ'), ('fun', 'ファン'), ('some', 'サム'), ('none', 'ノン'),
        ('1つずつ', 'ひとつずつ'), ('1つ', 'ひとつ'), ('2つ', 'ふたつ'), ('3つ', 'みっつ'), ('4つ', 'よっつ'), ('5つ', 'いつつ'), ('1人', 'ひとり'), ('3人', 'さんにん'), ('2行', 'にぎょう'), ('1行', 'いちぎょう'), ('難しい方', '難しいほう'), ('割る', 'わる'), ('その後', 'そのあと'), ('重な', 'かさな'), ('Z', 'ゼット'), ('並べ', 'ならべ'), ('あんこ色', 'あんこいろ'), ('何でも', 'なんでも'), ('中身', 'なかみ'), ('間違', 'まちが'), ('値', 'あたい'), ('型', 'かた'), ('中', 'なか'), ('上', 'うえ'), ('下', 'した'), ('空', 'から'), ('一覧', 'いちらん'), ('0', 'ゼロ')]
KEEP = [('10', '\x01'), ('20', '\x02'), ('50', '\x03'), ('途中', 'とちゅう'), ('中途', 'ちゅうと'), ('世の中', 'よのなか'), ('以上', 'いじょう'), ('上手', 'じょうず'), ('上限', 'じょうげん'), ('下線', 'かせん'), ('典型', 'てんけい'), ('大型', 'おおがた'), ('真ん中', 'まんなか'), ('空っぽ', 'からっぽ'), ('上が', 'うえが'), ('下さ', 'くださ')]
def say(t):
    t = t.replace('\n', '')
    for a, b in KEEP + YOMI: t = t.replace(a, b)
    t = t.replace('\x01', '10').replace('\x02', '20').replace('\x03', '50')
    return re.sub(r'[「」]', '', t).replace('……', '、').replace('、、', '、').lstrip('、')
wide = lambda s: sum(.55 if ord(c) < 128 else 1 for c in s)
def wrap(t, n=29):
    if '\n' in t or wide(t) <= n: return t
    at = [i + 1 for i, c in enumerate(t[:-1]) if c in '、。？！…' and t[i + 1] not in '、。？！…」']
    i = min(at, key=lambda i: max(wide(t[:i]), wide(t[i:])), default=0); assert i and max(wide(t[:i]), wide(t[i:])) <= n + 1, ('字幕が長い', t)
    return t[:i] + '\n' + t[i:].lstrip()
def lines(text):
    out, b = [], None
    for s in filter(None, map(str.strip, text.split('\n'))):
        if s[0] == '@': b = s[1:]; continue
        w, f, t = s.split(' ', 2); f, g = (f + '/N').split('/')[:2]; t, _, r = t.partition(' | '); t = t.replace('\\n', '\n')
        out.append((w, b, FACES[f], FACES[g], wrap(t), r or say(t)))
    return out

# ======== lean-prolog を動かす ========
@functools.cache
def lp(src, *opt):  # [(問い合わせの表示, [答えの行])]
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / 'a.mf'; f.write_text(src)
        r = subprocess.run([str(ROOT / 'lean-prolog/.lake/build/bin/lprolog'), *opt, str(f)], cwd=ROOT / 'lean-prolog', capture_output=True, text=True, timeout=60)
    out = []
    for s in (r.stdout + r.stderr).rstrip('\n').split('\n'):
        if s.startswith('?- '): out.append((s, []))
        else: assert out, r; out[-1][1].append(s[2:])
    return out
sq = lambda s: re.sub(r'\s+', '', s)
esc = lambda s: s.replace('[', '«').replace(']', '»')
def hl(s, **c):  # 角括弧を守ってから、色を付ける。hl('a[X]', y='X')
    s = esc(s)
    for k, ws in c.items():
        for w in [ws] if isinstance(ws, str) else ws:
            w = esc(w); assert w in s, (w, s); s = s.replace(w, f'[{k}:{w}]')
    return s
class Mf:
    def __init__(self, name):
        self.src = (HERE / name).read_text(); self.rules, self.ask = {}, [s for s in self.src.split('\n') if s.startswith('?- ')]
        self.base = re.sub(r'(?m)^\?- .*\n?', '', self.src).rstrip('\n') + '\n\n'; self.claims = set()
        for up, nm, dn in re.findall(r'(?m)((?:^[^\n]+\n)+)^-{3,} (\S+)\n([^\n]+)$', self.src):
            self.rules[nm] = ([x for r in up.strip('\n').split('\n') if not r.startswith('--') for x in re.split(r' {3,}', r.strip())], dn)
    def rule(self, nm, cls='', label=True, **c):
        up, dn = self.rules[nm]; each = lambda s: hl(s, **{k: [w for w in ([v] if isinstance(v, str) else v) if w in s] for k, v in c.items()})
        return fig([each(u) for u in up], each(dn), nm if label else '', cls)
    def lines(self, *starts, cls='', **c):  # その書き出しで始まる塊を、そのまま
        bl = self.src.split('\n'); out = []
        for s in starts:
            i = next(i for i, x in enumerate(bl) if x.startswith(s)); out.append(bl[i]); i += 1
            while i < len(bl) and bl[i].startswith('  '): out.append(bl[i]); i += 1
        return code(hl('\n'.join(out), **c), cls)
    def q(self, n, show=None, rows=9, cls='', want=None, tail=None, **c):  # n 番目（0 から）の問い合わせと、本物の答え
        src = self.ask[n]; assert show is None or sq(show) == sq(src[3:]), (show, src)
        got = lp(self.src); assert len(got) == len(self.ask), (len(got), len(self.ask))
        return answer(src[3:] if show is None else show, got[n][1], rows, cls, want, tail, **c)
    def new(self, q, extra='', src=None, **k): return answer(q, lp((self.base if src is None else src) + extra + '\n?- ' + q.replace('\n', ' ') + '\n')[0][1], **k)
def answer(q, got, rows=9, cls='', want=None, tail=None, **c):
    """want は、この答えのはず（違えば失敗）。rows は出す行数。tail なら、最後の何行かも出す。want=... だと答えを隠す"""
    hide = want is ...
    if want is not None and not hide: assert (got == want.split('\n') if want[0] != '~' else got[0] == want[1:]), (q, got, want)
    body = got if len(got) <= rows else got[:rows - (tail or 0)] + ['  …'] + (got[-tail:] if tail else [])
    f = lambda s: re.sub(r'^( *)(.*)$', lambda m: m[1] + hl(m[2], **{k: v for k, v in c.items() if v in m[2]}), s)
    return code('?- ' + esc(q).replace('\n', '\n   '), 'ask ' + cls) + (p('？', 'c m y') if hide else code('\n'.join(f(s) for s in body), cls + (' no' if got[0].startswith(('いいえ', 'エラー', '（歩数')) else ' ok')))
def fig(ups, down, name='', cls=''):  # 横線の図。ups は文字か、中の図（html）
    u = ''.join(f'<span>{x if x.startswith("<div") else mark(x)}</span>' for x in ups)
    return f'<div class="fig"><div class="rule {cls}"><div class="up">{u}</div><div class="bar"></div><div class="dn">{mark(down)}</div></div>' + (f'<em>{name}</em>' if name else '') + '</div>'
def rows(*rs): return '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in r) + '</tr>' for r in rs) + '</table>'
def side(*xs): return '<div class="side">' + ''.join(f'<div>{x}</div>' for x in xs) + '</div>'
h2 = lambda s: f'<h2>{mark(s)}</h2>'
big = lambda s, cls='': f'<p class="huge {cls}">{mark(s)}</p>'
def memo(*ls, name='メモ', hot=None):  # 環境の絵。上の行が新しい
    return f'<div class="memo"><b>{name}</b>' + (''.join(f'<div class="{"new" if i == hot else ""}">{mark(esc(x))}</div>' for i, x in enumerate(ls)) or '<div class="emp">（空）</div>') + '</div>'
def ntree(t, w=900, h=330, hot=(), fs=44):  # 子がいくつでもよい木。t は 葉か (札, 子, ...)
    n, pos = [0], {}
    def walk(t, path):
        if not isinstance(t, tuple): pos[path] = (n[0], t, False); n[0] += 1; return
        for i, c in enumerate(t[1:]): walk(c, path + str(i))
        ks = [pos[path + str(i)][0] for i in range(len(t) - 1)]; pos[path] = (sum(ks) / len(ks), t[0], True)
    walk(t, ''); dep = max(map(len, pos)) or 1; gx = w / n[0]; gy = (h - 84) / dep; at = lambda q: (gx * (pos[q][0] + .5), 42 + gy * len(q)); s = ''
    for q in pos:
        if q: (a, b), (c, d) = at(q[:-1]), at(q); s += f'<path d="M{a:.0f} {b:.0f}L{c:.0f} {d:.0f}" stroke="#f7f5ea" stroke-width="5"/>'
    for q, (_, v, op) in pos.items():
        x, y = at(q); c = '#ffe066' if q in hot else '#8fd0ff' if op else '#f7f5ea'; bw = max(76, wide(v) * fs + 36)
        s += f'<rect x="{x-bw/2:.0f}" y="{y-38:.0f}" width="{bw:.0f}" height="76" rx="38" fill="#17302a" stroke="{c}" stroke-width="5"/><text x="{x:.0f}" y="{y+fs*.36:.0f}" text-anchor="middle" font-size="{fs}" font-weight="700" fill="{c}">{v}</text>'
    return f'<svg width="{w}" height="{h}" viewBox="0 0 {w} {h}" style="align-self:center">{s}</svg>'
def title(n, t): return f'<h1>{t}</h1>' + p(f'言語を作る 第{n}話', 'c m') + p('lean-tprolog', 'c g')
def credit(f): return h2('クレジット') + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん') + p(f'コード: lean-tprolog の docs/zundamon/lang/{f}', 's') + p('立ち絵: 坂本アヒル', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト', 's') + p('台本、黒板、動画、音楽: Claude Code が生成', 's')
CSS = '''td{white-space:nowrap}.side{display:flex;justify-content:space-around;align-items:center;text-align:center;gap:20px}.side pre{text-align:left}.side svg{display:block}
.huge{font-size:96px;text-align:center;line-height:1.25}pre.mid{font-size:30px}pre.sm{font-size:26px}pre.xs{font-size:23px}pre.ok{border-left:8px solid #8fd0ff}pre.no{border-left:8px solid #ff9d8f;white-space:pre-wrap}
.fig{align-self:center;display:flex;align-items:center;justify-content:center;gap:18px}.fig em{font:700 30px "Hiragino Sans";color:#a8bdb3;white-space:nowrap}.rule{white-space:nowrap}.rule .up{align-items:flex-end;gap:44px}.rule.l{font-size:52px}.rule.l .up{gap:64px}.rule.s{font-size:33px}.rule.s .up{gap:34px}.rule.xs{font-size:29px}.rule.xs .up{gap:26px;padding:0 8px}
.memo{display:inline-block;background:#fff3b0;color:#3a3422;border-radius:8px;padding:12px 26px;font:700 38px/1.5 Menlo,"Hiragino Sans",monospace;text-align:center;box-shadow:0 8px 0 #0004;min-width:230px}.memo b{display:block;font:700 28px "Hiragino Sans";color:#9a8540;border-bottom:3px dashed #d8c36a;margin-bottom:6px;padding-bottom:4px}.memo .new{color:#c03a22}.memo .emp{color:#9a8540}.memo i.g{color:#b5a566}'''
SE0 = {'title': 'open', 'sum': 'ding', 'home': 'quiz', 'credit': 'open'}
def main(E):  # 台本の確かめ。黒板の答えは、作る時に本物の出力から取っている
    L, B = E['LINES'], E['BOARDS']; used = {x[1] for x in L}; assert set(B) == used, set(B) ^ used; assert set(E['SE']) <= used, set(E['SE']) - used
    for x in L:
        assert x[4].count('\n') < 2 and all(wide(s) <= 31 for s in x[4].split('\n')), x[4]
        if m := re.findall(r'[a-z⇓⊢↦→$#%*/=_|\[\]()×+-]+', x[5]): print('読みに残った記号:', m, x[5])
    print('ok', E['OUT'], len(L), 'せりふ', len(B), '枚', round(sum(len(x[5]) for x in L) / 7.2 + len(L) * .55), '秒くらい')
