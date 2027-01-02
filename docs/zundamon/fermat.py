"""番外編: フェルマーの最終定理。動画は `zundamovie fermat.py`、黒板の数字の確かめは `python3 fermat.py`。"""
import math, pathlib, sys
MOVIE = pathlib.Path.home() / 'Documents/cs-history/movie'
if str(MOVIE) not in sys.path: sys.path.insert(0, str(MOVIE))
from board import *
OUT, BYE = 'fermat', '余白は、広めに取っておくのだ！'
Z, M = 'z', 'm'; N, H, W, S = 'normal', 'happy', 'wow', 'sad'
X, C, A, J, D, P, Y = 'shock', 'cry', 'angry', 'jito', 'down', 'smug', 'shy'
CAST = 'sprites'
LINES = []
def l(who, board, me, you, text, read=None): LINES.append((who, board, me, you, text, read or re.sub('[「」]', '', text.replace('\n', '')).replace('……', '、').lstrip('、')))

# ======== 台本 ========
l(Z, 'title', P, N, '大発見なのだ！\nフェルマーの最終定理を、破ったのだ！', 'だいはっけんなのだ！フェルマーの最終定理を、やぶったのだ！')
l(M, 'title', J, H, 'はいはい。見せてごらんなさい')
l(Z, 'near', H, N, 'この足し算、電卓でたたくと、\n左と右が、ぴったり同じなのだ！', 'この足し算、電卓でたたくと、ひだりとみぎが、ぴったり同じなのだ！')
l(M, 'near', N, H, '待って。偶数と奇数を足したら、奇数でしょ。\n右は、偶数よ？', '待って。ぐうすうときすうを足したら、きすうでしょ。みぎは、ぐうすうよ？')
l(Z, 'near2', X, N, 'ほんとなのだ！\n10けた目から、ずれてるのだ……', 'ほんとなのだ！じゅっけためから、ずれてるのだ')
l(M, 'near2', A, X, '電卓の画面が、狭いだけじゃない！', '電卓の画面が、せまいだけじゃない！')
# 主張
l(Z, 'square', N, N, '気を取り直して、2乗から。\n9個と16個のタイルで、25個の正方形になるのだ', '気を取り直して、にじょうから。きゅうこと、じゅうろっこのタイルで、にじゅうごこの正方形になるのだ')
l(M, 'square', H, N, '3と4と5ね。\nこういう組は、いくらでもあるのよね', 'さんと、よんと、ご、ね。こういう組は、いくらでもあるのよね')
l(Z, 'cube', N, N, '次は3乗。6の立方体と、8の立方体を崩して、\n9の立方体を作るのだ', '次は、さんじょう。ろくの立方体と、はちの立方体を崩して、きゅうの立方体を作るのだ')
l(M, 'cube', N, N, '216足す512で、728。\n9の3乗は……729！', 'にひゃくじゅうろく、たす、ごひゃくじゅうに、で、728。きゅうのさんじょうは、ななひゃくにじゅうきゅう！')
l(Z, 'cube', C, W, '1個、足りないのだー！', 'いっこ、足りないのだー！')
l(Z, 'claim', N, N, '3乗でも、4乗でも、100乗でも、\nぴったりは、絶対にない。これが、定理なのだ', 'さんじょうでも、よんじょうでも、ひゃくじょうでも、ぴったりは、絶対にない。これが、定理なのだ')
l(M, 'claim', N, N, '主張は、中学生でも分かるのね', '主張は、ちゅうがくせいでも分かるのね')
# 余白
l(Z, 'margin', N, N, '1637年ごろ、フェルマーは、本の余白に書いたのだ。\n「驚くべき証明を見つけた」', 'せんろっぴゃくさんじゅうななねんごろ、フェルマーは、本のよはくに書いたのだ。驚くべき証明を見つけた')
l(Z, 'margin', P, N, '「でも、この余白は狭すぎて、書けない」', 'でも、このよはくは、せますぎて、書けない')
l(M, 'margin', A, H, '宿題を忘れた人の、言い訳じゃない！', '宿題を忘れた人の、いいわけじゃない！')
l(Z, 'margin', N, N, '本当に証明があったのかは、\n今では、疑わしいとされているのだ')
l(M, 'name', N, N, '「最終」って、最後に書いた定理なの？')
l(Z, 'name', N, N, '違うのだ。フェルマーが残した主張の中で、\n最後まで、証明されずに残ったからなのだ')
# n = 4
l(Z, 'prime', N, N, '実は、全部のnを調べなくていいのだ。\n6乗は、「2乗したものの3乗」なのだ', '実は、全部のエヌを調べなくていいのだ。ろくじょうは、にじょうしたものの、さんじょうなのだ')
l(M, 'prime', W, N, '3乗で無理なら、6乗も無理！\n残るのは、4と、奇数の素数だけね', 'さんじょうで無理なら、ろくじょうも無理！残るのは、よんと、きすうのそすうだけね')
l(Z, 'descent', H, N, '4は、フェルマー本人の方法で解けるのだ。\nまず、答えが1つあったとするのだ', 'よんは、フェルマー本人の方法で解けるのだ。まず、答えがひとつあったとするのだ')
l(Z, 'descent', N, N, 'すると、その答えから、\nもっと小さい答えを、作れてしまうのだ')
l(M, 'descent', N, N, 'その答えからも、もっと小さい答えが……。\nでも、正の整数は、1より下がないわ', 'その答えからも、もっと小さい答えが。でも、せいのせいすうは、いちよりしたがないわ')
l(Z, 'descent', P, W, 'だから、最初の答えも、なかったのだ！\n「無限降下法」なのだ', 'だから、最初の答えも、なかったのだ！むげんこうかほう、なのだ')
l(M, 'descent', J, H, 'あなたのおやつが、\n半分ずつ減っていくのと、同じね')
# 歴史
l(Z, 'people', N, N, '3はオイラー、5はディリクレとルジャンドル、\n7はラメ。1つ解くのも、大仕事なのだ', 'さんはオイラー、ごはディリクレとルジャンドル、ななはラメ。ひとつ解くのも、おおしごとなのだ')
l(M, 'people', D, N, '素数は、無限にあるのに？', 'そすうは、むげんにあるのに？')
l(Z, 'kummer', N, N, '邪魔をしたのは、素因数分解なのだ。\n数の世界を広げると、1通りに決まらなくなるのだ', '邪魔をしたのは、そいんすうぶんかいなのだ。数の世界を広げると、ひととおりに決まらなくなるのだ')
l(M, 'kummer', X, N, '6が、2通りに分かれてる！', 'ろくが、ふたとおりに分かれてる！')
l(Z, 'kummer2', H, N, 'クンマーは「理想数」を考えて、乗り越えたのだ。\n100までの素数で残ったのは、3つだけなのだ', 'クンマーは、りそうすうを考えて、乗り越えたのだ。ひゃくまでのそすうで残ったのは、みっつだけなのだ')
l(M, 'kummer2', N, N, 'すごい！\nでも、全部の素数には、届かないのね', 'すごい！でも、全部のそすうには、とどかないのね')
# 楕円曲線とモジュラー形式
l(Z, 'turn', P, N, 'ここで、話が変わるのだ。\n関係なさそうな2つの世界が、出てくるのだ', 'ここで、話が変わるのだ。関係なさそうな、ふたつの世界が、出てくるのだ')
l(Z, 'mod5', N, N, '1つ目は、楕円曲線。5で割った余りの世界で、\n式に合う点を数えると、4個なのだ', 'ひとつめは、だえんきょくせん。ごで割った余りの世界で、式に合う点を数えると、よんこなのだ')
l(M, 'mod5', N, N, '5から4を引いて、1。\nこの数を、覚えておくのね', 'ごからよんを引いて、いち。この数を、覚えておくのね')
l(Z, 'eta', N, N, '2つ目は、モジュラー形式。今日は、\nこの掛け算を展開して、係数を見るだけでいいのだ', 'ふたつめは、モジュラー形式。今日は、この掛け算を展開して、けいすうを見るだけでいいのだ')
l(Z, 'match', H, N, '2つを、並べてみるのだ', 'ふたつを、並べてみるのだ')
l(M, 'match', W, H, 'えっ、全部同じ！\n点を数えただけなのに！')
l(Z, 'tani', N, N, '「どの楕円曲線にも、こういう相棒がいる」。\n日本の谷山と志村から始まった、予想なのだ', 'どのだえんきょくせんにも、こういうあいぼうがいる。日本の、たにやまと、しむらから始まった、よそうなのだ')
l(M, 'tani', N, N, 'きれいだけど……、\nフェルマーと、どう関係あるの？')
# フライ
l(Z, 'frey', P, N, 'フェルマーの式に、もし答えがあったら、\nそれを使って、楕円曲線を作るのだ', 'フェルマーの式に、もし答えがあったら、それを使って、だえんきょくせんを作るのだ')
l(Z, 'frey', N, N, 'フライは気づいたのだ。この曲線は、\n変すぎて、相棒がいないはずだ、と', 'フライは気づいたのだ。このきょくせんは、変すぎて、あいぼうがいないはずだ、と')
l(Z, 'ribet', N, N, '1986年、リベットが証明したのだ。相棒がいるなら、\n「2番の棚」にも仲間がいる。でも、棚は空っぽ', 'せんきゅうひゃくはちじゅうろくねん、リベットが証明したのだ。あいぼうがいるなら、にばんのたなにも、仲間がいる。でも、たなはからっぽ')
l(M, 'logic', W, H, '待って。予想が正しければ、相棒はいる。\nでも、いない。……矛盾！', '待って。よそうが正しければ、あいぼうはいる。でも、いない。むじゅん！')
l(Z, 'logic', H, H, 'だから、最初の答えが、ないのだ！\n残るは、予想の証明だけなのだ', 'だから、最初の答えが、ないのだ！残るは、よそうの証明だけなのだ')
# ワイルズ
l(Z, 'wiles', N, N, 'そこに、ワイルズ。10歳の時に図書館で出会った\nこの問題に、7年間、ほぼ秘密で取り組んだのだ', 'そこに、ワイルズ。じゅっさいの時に図書館で出会ったこの問題に、ななねんかん、ほぼ秘密で取り組んだのだ')
l(Z, 'wiles', H, N, '1993年、ケンブリッジの講演で、\nついに発表！ 大ニュースなのだ！', 'せんきゅうひゃくきゅうじゅうさんねん、ケンブリッジの講演で、ついに発表！だいニュースなのだ！')
l(M, 'wiles', H, N, 'めでたし、めでたしね')
l(Z, 'gap', C, X, 'ところが、証明に、穴が見つかったのだ……', 'ところが、証明に、あながみつかったのだ')
l(M, 'gap', X, N, '7年かけたのに！？', 'ななねんかけたのに！？')
l(Z, 'gap', N, N, '教え子のテイラーと直しても、うまくいかない。\n諦めかけた、1994年9月19日', '教え子のテイラーと直しても、うまくいかない。あきらめかけた、せんきゅうひゃくきゅうじゅうよねん、くがつじゅうくにち')
l(Z, 'fix', H, W, '前に捨てた方法が、\n穴を、ぴたりとふさいだのだ！', 'まえに捨てた方法が、あなを、ぴたりとふさいだのだ！')
l(M, 'fix', H, H, '失敗した方法も、\n取っておくものね')
l(Z, 'fix', N, N, '1995年に論文が出て、約350年の問題が、\n終わったのだ', 'せんきゅうひゃくきゅうじゅうごねんに論文が出て、やく、さんびゃくごじゅうねんの問題が、終わったのだ')
# Lean
l(M, 'lean', J, N, 'でも、一度は穴があったんでしょ。\n今度は、本当に大丈夫なの？', 'でも、いちどは、あながあったんでしょ。今度は、本当に大丈夫なの？')
l(Z, 'lean', P, N, 'そこで、Leanなのだ。2026年9月、証明の全部が、\n機械で確かめられた、と発表されたのだ', 'そこで、リーンなのだ。にせんにじゅうろくねん、くがつ、証明の全部が、機械で確かめられた、と発表されたのだ')
l(Z, 'lean', N, N, '書いたのは、AIのClaude。\n1300万行を、11日で書いたのだ', '書いたのは、エーアイのクロード。せんさんびゃくまんぎょうを、じゅういちにちで書いたのだ')
l(M, 'lean', J, Y, 'この動画を作ったのも、Claudeよね。\n……自慢？', 'この動画を作ったのも、クロードよね。じまん？')
l(Z, 'lean2', Y, J, '新しい証明ではないのだ。道を見つけたのは、\n人間。機械は、1歩ずつ確かめたのだ', '新しい証明ではないのだ。道を見つけたのは、人間。機械は、いっぽずつ確かめたのだ')
l(M, 'lean2', N, N, '人が読んで分かる形にするのは、\nまた別の仕事なのね', '人が読んで分かる形にするのは、また別の仕事なのね')
# まとめ
l(Z, 'sum', H, H, 'まとめなのだ。答えがあるなら、変な曲線ができる。\nそんな曲線は、ない。だから、答えもない！', 'まとめなのだ。答えがあるなら、変なきょくせんができる。そんなきょくせんは、ない。だから、答えもない！')
l(M, 'sum', H, H, '足し算の問題が、\n遠くの2つの世界を、つないだのね', '足し算の問題が、遠くの、ふたつの世界を、つないだのね')
l(Z, 'sum', P, N, 'ぼくは、もっと短い証明を見つけたのだ。\nでも、この黒板は狭すぎて……')
l(M, 'sum', A, X, '消して書きなさい！')
l(Z, 'credit', H, H, '余白は、広めに取っておくのだ！', 'よはくは、ひろめに取っておくのだ！')

# ======== 図 ========
WH, RED, BLUE, YEL, DIM = '#f7f5ea', '#ff9d8f', '#8fd0ff', '#ffe066', '#a8bdb3'
T = lambda x, y, t, fs=36, c=WH, a='middle': f'<text x="{x:.1f}" y="{y:.1f}" font-size="{fs}" fill="{c}" text-anchor="{a}" font-family="Hiragino Sans" font-weight="700">{t}</text>'
svg = lambda w, h, s: f'<svg style="align-self:center;flex:none" width="{w}" height="{h}" viewBox="0 0 {w} {h}">{s}</svg>'
h2 = lambda s: f'<h2>{mark(s)}</h2>'
rows = lambda *r: '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in x) + '</tr>' for x in r) + '</table>'
CSS = 'td{white-space:nowrap}h2{font-size:46px}sup{font-size:.62em;line-height:0}.eq{font:700 64px/1.4 "Times New Roman",serif;text-align:center}.eq.l{font-size:84px;color:#ffe066}.num td{text-align:center;font-size:40px}'
def eq(s, cls=''): return f'<div class="eq {cls}">' + re.sub(r'\^(\w+)', r'<sup>\1</sup>', mark(s)) + '</div>'
def up(s): return re.sub(r'\^(\w+)', r'<sup>\1</sup>', s)
ease = lambda u: u * u * (3 - 2 * u)
# 9 個と 16 個のタイルが 25 個になる。赤は L 字の縁に移る
def square(u):
    q, s = 52, ''; tx, ty = 690, 70
    edge = [(4, i) for i in range(5)] + [(i, 4) for i in range(4)]; assert len(edge) == 9
    def tile(x, y, c): return f'<rect x="{x:.1f}" y="{y:.1f}" width="{q-5}" height="{q-5}" rx="6" fill="{c}"/>'
    ghost = lambda x, y, c: f'<rect x="{x+2}" y="{y+2}" width="{q-9}" height="{q-9}" rx="6" fill="none" stroke="{c}" stroke-width="3" opacity=".45"/>'
    s += ''.join(ghost(300 + i * q, 122 + j * q, BLUE) for i in range(4) for j in range(4)) + ''.join(ghost(50 + i * q, 174 + j * q, RED) for i in range(3) for j in range(3))
    for k, (i, j) in enumerate((i, j) for i in range(4) for j in range(4)):
        v = ease(min(1, max(0, u * 2 - k * .02))); x, y = 300 + i * q, 122 + j * q; s += tile(x + (tx + i * q - x) * v, y + (ty + j * q - y) * v, BLUE)
    for k, (i, j) in enumerate(edge):
        v = ease(min(1, max(0, u * 2.2 - 1 - k * .02))); x, y = 50 + (k % 3) * q, 174 + (k // 3) * q; s += tile(x + (tx + i * q - x) * v, y + (ty + j * q - y) * v, RED)
    return svg(990, 400, s + T(128, 380, '9', 44, RED) + T(252, 265, '+', 50) + T(404, 380, '16', 44, BLUE) + T(600, 265, '=', 50) + T(820, 380, '25', 44, YEL))
# 立方体（1 辺 n 個）
def cube(x, y, n, c, q=21):
    a, b = q * .87, q * .5; s = ''
    P0 = lambda i, j, k: (x + (i - j) * a, y + (i + j) * b - k * q)
    poly = lambda ps, op: '<path d="M' + 'L'.join(f'{u:.1f} {v:.1f}' for u, v in ps) + f'Z" fill="{c}" fill-opacity="{op}" stroke="#23443a" stroke-width="1.6"/>'
    for i in range(n):
        for j in range(n):
            s += poly([P0(i, j, n), P0(i+1, j, n), P0(i+1, j+1, n), P0(i, j+1, n)], 1)
            s += poly([P0(n, i, j), P0(n, i+1, j), P0(n, i+1, j+1), P0(n, i, j+1)], .55)
            s += poly([P0(i, n, j), P0(i+1, n, j), P0(i+1, n, j+1), P0(i, n, j+1)], .75)
    return s
def cubes(): return svg(990, 430, cube(140, 200, 6, RED, 19) + cube(450, 190, 8, BLUE, 19) + cube(810, 185, 9, YEL, 19) + T(296, 250, '+', 54) + T(634, 250, '≠', 54) + T(140, 400, '216', 42, RED) + T(450, 400, '512', 42, BLUE) + T(810, 412, '729', 42, YEL))
def descent(u):  # 答えの大きさの棒が、右へ行くほど低くなる。1 より下へは行けない
    hs = [300, 205, 138, 88, 50, 22]; k = min(len(hs), int(u * 6.99) + 0) if u < 1 else 6; s = f'<path d="M60 350H930" stroke="{WH}" stroke-width="5"/>'
    for i, h in enumerate(hs[:max(1, k)]):
        x = 85 + i * 130; s += f'<rect x="{x}" y="{350-h}" width="84" height="{h}" rx="8" fill="{YEL if i == 0 else BLUE}"/>'
        if i + 1 < max(1, k): s += T(x + 107, 338, '→', 34, DIM)
    return svg(990, 420, s + T(127, 400, '最初の答え', 30, YEL) + (T(905, 320, '✕', 74, RED) + T(855, 400, '1 より下は、ない', 30, RED) if k == 6 else ''))
E = lambda x, y: y * y + y - x ** 3 + x * x
POINTS = {q: [(x, y) for x in range(q) for y in range(q) if E(x, y) % q == 0] for q in (2, 3, 5, 7, 13, 17)}
def mod5():
    s = ''
    for x in range(5):
        for y in range(5):
            on = (x, y) in POINTS[5]; cx, cy = 190 + x * 76, 335 - y * 72; s += f'<circle cx="{cx}" cy="{cy}" r="{24 if on else 8}" fill="{YEL if on else DIM}"/>'
    s += ''.join(T(190 + i * 76, 395, str(i), 30, DIM) + T(130, 346 - i * 72, str(i), 30, DIM) for i in range(5))
    return svg(990, 410, s + T(770, 150, f'点は {len(POINTS[5])} 個', 48, YEL) + T(770, 240, f'5 − {len(POINTS[5])} = {5-len(POINTS[5])}', 56))
def coeffs(n=40):  # q Π(1-q^n)^2(1-q^11n)^2 の係数
    f = [1] + [0] * n
    def times(k): return [f[i] - (f[i-k] if i >= k else 0) for i in range(n + 1)]
    for k in range(1, n + 1):
        for m in (k, k, 11 * k, 11 * k):
            if m <= n: f = times(m)
    return [0] + f[:n]
AP = coeffs()
def series(n=7):
    s = 'q'
    for i in range(2, n + 1):
        c = AP[i]; s += (' − ' if c < 0 else ' + ') + (str(abs(c)) if abs(c) != 1 else '') + f'q^{i}'
    return s + ' + …'
def match():
    qs = list(POINTS); neg = lambda v: str(v).replace('-', '−'); tr = lambda h, f: f'<tr><td style="text-align:left;font-size:31px">{mark(h)}</td>' + ''.join(f'<td>{mark(f(q))}</td>' for q in qs) + '</tr>'
    return '<table class="num">' + tr('素数 p', str) + tr('点の数', lambda q: str(len(POINTS[q]))) + tr('[b:p − 点の数]', lambda q: f'[b:{neg(q-len(POINTS[q]))}]') + tr('[r:qᵖ の係数]', lambda q: f'[r:{neg(AP[q])}]') + '</table>'
def curve():  # y^2 = x(x-a)(x+b) の形（a = 1, b = 1.4 の例）
    g = lambda x: x * (x - 1) * (x + 1.4); X0 = lambda x: 440 + 150 * x; Y0 = lambda y: 165 - 62 * y; s = f'<path d="M140 165H850M440 10V320" stroke="{DIM}" stroke-width="3"/>'
    L = [-1.4 + 1.4 * i / 80 for i in range(81)]; R = [1 + .9 * i / 80 for i in range(81)]; r = lambda x: math.sqrt(max(0, g(x)))
    path = lambda ps, z: '<path d="M' + 'L'.join(f'{X0(a):.1f} {Y0(b):.1f}' for a, b in ps) + f'{z}" fill="none" stroke="{YEL}" stroke-width="9" stroke-linejoin="round"/>'
    return svg(990, 330, s + path([(x, r(x)) for x in L] + [(x, -r(x)) for x in L[::-1]], 'Z') + path([(x, r(x)) for x in R[::-1]] + [(x, -r(x)) for x in R], ''))
def book():
    lines = ''.join(f'<path d="M250 {70+i*34}H{690 - (60 if i % 4 == 3 else 0)}" stroke="#b9a67c" stroke-width="7"/>' for i in range(10))
    return svg(990, 430, f'<rect x="200" y="15" width="600" height="400" rx="8" fill="#f6ecd0" stroke="#a9764a" stroke-width="8"/>{lines}' + ''.join(T(750, 75 + i * 40, c, 32, '#c0392b') for i, c in enumerate('余白が狭すぎる')))
def shelf():
    s = ''
    for i, (n, k) in enumerate([('2', 0), ('11', 1), ('14', 1), ('37', 2)]):
        x = 40 + i * 235; s += f'<rect x="{x}" y="20" width="200" height="190" rx="8" fill="#17302a" stroke="{RED if k == 0 else "#a9764a"}" stroke-width="8"/>' + T(x + 100, 262, f'{n} 番', 36, RED if k == 0 else WH)
        s += ''.join(f'<rect x="{x+100-k*26+j*52+6}" y="70" width="40" height="132" rx="5" fill="{BLUE}"/>' for j in range(k)) + (T(x + 100, 130, '空っぽ', 36, RED) if k == 0 else '')
    return svg(990, 280, s)
a1, b1, c1 = 1782, 1841, 1922; LHS, RHS = a1 ** 12 + b1 ** 12, c1 ** 12
def split(v, k=9): s = str(v); return f'[g:{s[:k]}][r:{s[k:k+9]}][g:…]'
BOARDS = {
 'title': '<h1>フェルマーの<br>最終定理</h1>' + eq('x^n + y^n = z^n') + p('約 350 年、解けなかった足し算', 'c m'),
 'near': h2('定理を破った……？') + eq(f'{a1}^12 + {b1}^12 = {c1}^12') + p('電卓の画面（10 けた）', 'c s') + code(f'左  {LHS:.9e}\n右  {RHS:.9e}'.replace('e+39', ' × 10³⁹'), 'big2'),
 'near2': h2('全部のけたを書くと') + code(f'左 {split(LHS)}\n右 {split(RHS)}') + p(f'どちらも {len(str(RHS))} けた。頭の 9 けただけ同じ', 'c') + p('偶数 + 奇数 ＝ 奇数 だから、計算しなくても違うと分かる', 'c s'),
 'cube': cubes() + up(p('216 + 512 ＝ [r:728]　　9^3 ＝ [y:729]', 'c m')),
 'claim': h2('フェルマーの最終定理') + eq('x^n + y^n = z^n', 'l') + p('[y:n が 3 以上]の整数なら、', 'c m') + p('合う正の整数 x, y, z は、[r:1 組もない]', 'c m'),
 'margin': book() + p('ディオファントス『算術』の余白の書き込み（絵は想像）', 'c s') + p('本物の本は失われ、息子が出した版で伝わる', 'c g s'),
 'name': h2('なぜ「最終」？') + p('フェルマーは、証明なしの主張をたくさん残した', 'c') + p('ほかは、後の人が[b:片づけた]', 'c m') + p('[y:最後まで残った]のが、これ', 'c m'),
 'prime': h2('調べる n を減らす') + eq('x^6 + y^6 = z^6') + '<div class="arrow">↓</div>' + eq('(x^2)^3 + (y^2)^3 = (z^2)^3') + p('6 乗の答えは、[y:3 乗の答え]にもなってしまう', 'c') + p('残るのは n ＝ [y:4] と、[y:奇数の素数]（3, 5, 7, 11, …）', 'c'),
 'people': h2('1 つずつ、解いた人たち') + rows(('n ＝ 4', 'フェルマー', '17 世紀'), ('n ＝ 3', 'オイラー', '18 世紀'), ('n ＝ 5', 'ディリクレ、ルジャンドル', '1825 年ごろ'), ('n ＝ 7', 'ラメ', '1839 年')) + p('オイラーの証明の不備は、後に補われた', 'c g s') + p('素数は、無限にある……', 'c m'),
 'kummer': h2('素因数分解が、2 通り？') + '<div class="eq">' + mark('6 = [b:2 × 3]') + '</div><div class="eq">' + mark('6 = [r:(1 + √−5) × (1 − √−5)]') + '</div>' + p('√−5 も「整数」の仲間に入れた世界の例', 'c') + p('普通の整数では当たり前のことが、成り立たない', 'c s'),
 'kummer2': h2('クンマーの「理想数」') + p('分解が 1 通りになるように、数を[y:補う]', 'c') + p('100 までの素数で、この方法で残るのは', 'c') + eq('37, 59, 67', 'l') + p('この 3 つも、後に個別に片づいた。でも素数は続く', 'c s'),
 'turn': '<h1>遠くの<br>2 つの世界</h1>' + '<div class="lab"><span class="b">楕円曲線</span><span class="r">モジュラー形式</span></div>' + p('ここから先は、仕組みのあらすじ', 'c g'),
 'mod5': eq('y^2 + y = x^3 − x^2') + mod5() + p('5 で割った余りが同じなら、「等しい」とみなす', 'c s'),
 'eta': h2('モジュラー形式（の 1 つ）') + up(p('q × (1−q)^2(1−q^2)^2(1−q^3)^2 …', 'c m') + p('× (1−q^11)^2(1−q^22)^2(1−q^33)^2 …', 'c m')) + '<div class="arrow">↓ 展開する</div>' + up(p('[y:' + series() + ']', 'c')) + p('とても強い対称性を持つ関数。ここでは係数だけを見る', 'c s'),
 'match': h2('並べてみると') + match() + p('点を数えた世界と、展開した世界が、同じ数を出す', 'c'),
 'tani': h2('谷山–志村予想') + p('有理数の係数の、どの[b:楕円曲線]にも', 'c m') + p('相棒の[r:モジュラー形式]がいる', 'c m') + p('1950 年代の谷山豊の問いから。志村五郎が整えた', 'c s') + p('ヴェイユの仕事でも広まった。今は証明され「モジュラリティ定理」', 'c g s'),
 'frey': h2('フライ曲線') + up(p('もし a^p + b^p = c^p なら', 'c')) + eq('y^2 = x (x − [r:a^p]) (x + [b:b^p])'.replace('a^p', 'aᵖ').replace('b^p', 'bᵖ')) + curve() + p('形は例。本物は、答えがないので描けない', 'c g s'),
 'ribet': h2('モジュラー形式の棚') + shelf() + p('相棒がいるなら、[r:2 番の棚]にも仲間がいるはず（[y:リベット]）', 'c s') + p('でも、2 番の棚は空っぽ', 'c m') + p('棚は「重さ 2 の新形式」を、レベルの番号で並べたもの', 'c g t'),
 'logic': h2('答えが 1 組あったとすると……') + rule(['相棒が[b:いる]（谷山–志村）', '相棒が[r:いない]（リベット）'], '[y:矛盾]', cls='mid') + '<div class="arrow">↓</div>' + p('だから、答えは[y:1 組もない]', 'c m') + p('要るのは、予想のうち「半安定」という種類の分だけ', 'c s'),
 'wiles': h2('アンドリュー・ワイルズ') + rows(('10 歳', '図書館の本で、この問題に出会う'), ('1986 年', 'リベットの結果を聞き、取りかかる'), ('7 年間', 'ほぼ[y:秘密]で研究'), ('1993 年 6 月', 'ケンブリッジで[y:発表]')),
 'gap': h2('証明に、穴') + rows(('1993 年', '論文の審査の中で、[r:穴]が見つかる'), ('1994 年', '教え子の[b:テイラー]と直す'), ('9 月 19 日', '諦める前に、失敗の理由を見直す……')),
 'fix': h2('捨てた方法が、穴をふさいだ') + rows(('1994 年 10 月', '直した論文 2 本を公開'), ('1995 年 5 月', '数学の専門誌に掲載')) + eq('1995 − 1637 = 358', 'l') + p('谷山–志村予想の全部は、2001 年に証明された', 'c s'),
 'lean': h2('Lean で、全部確かめる') + rows(('発表', '2026 年 9 月 4 日、Anthropic'), ('書いたもの', 'AI の Claude（たくさんのエージェント）'), ('大きさ', '約 [y:1300 万行]、11 日'), ('使った公理', 'Lean の標準の 3 つだけ')) + p('専門家のバザードも、手元で動かして確かめた', 'c s') + p('この動画の作者（Claude Code）も Claude。身内の話', 'c g t'),
 'lean2': h2('役割は、3 つ') + rows(('[y:見つける]', '谷山、志村、フライ、ワイルズ…'), ('[b:確かめる]', '機械'), ('[r:伝える]', 'バザードたちの計画など')) + p('機械が確かめたのは、ワイルズの証明を整理した道', 'c s'),
 'sum': h2('まとめ') + rows(('1', '答えが[r:ある]とする'), ('2', '変な楕円曲線が[r:できる]（フライ）'), ('3', '相棒は[r:いない]（リベット）'), ('4', '相棒は[b:いる]（ワイルズ、テイラー）'), ('5', '矛盾。答えは[y:ない]')),
 'credit': h2('クレジット') + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん', 's') + p('論文: Wiles, Modular elliptic curves and Fermat’s Last Theorem（1995）', 't') + p('　　　Taylor, Wiles, Ring-theoretic properties of …（1995）', 't') + p('形式証明: Anthropic, Formalizing Fermat’s Last Theorem（2026-09-04）', 't') + p('立ち絵: 坂本アヒル', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト（二次創作）', 's') + p('台本、黒板、動画、音楽: Claude Code が生成', 's'),
}
CSS += '.rule.mid{font-size:38px}.rule.mid .up{gap:44px}'
ANIM = {'square': (50, 4.5, False), 'descent': (40, 6.0, False)}
DRAW = {'square': lambda u: eq('3^2 + 4^2 = 5^2', 'l') + square(u), 'descent': lambda u: h2('無限降下法（n ＝ 4）') + descent(u) + p('答えがあれば、[b:もっと小さい答え]がある。[r:いつまでも]は続かない', 'c s')}
for k, (n, _, _) in ANIM.items(): BOARDS |= {f'{k}_{i}': DRAW[k](i / (n - 1)) for i in range(n)}
SE = {'title': 'open', 'near': 'sparkle', 'near2': 'shock', 'square': 'ding', 'cube': 'huh', 'claim': 'ding', 'margin': 'open', 'name': 'huh', 'descent': 'ding', 'kummer': 'huh', 'turn': 'open', 'match': 'sparkle', 'tani': 'ding', 'frey': 'huh', 'logic': 'sparkle', 'wiles': 'open', 'gap': 'shock', 'fix': 'sparkle', 'lean': 'open', 'sum': 'ding', 'credit': 'open'}
LINE_SE = {'1個、足りない': 'shock'}

if __name__ == '__main__':  # 黒板の数字を確かめる（定理そのものは確かめていない）
    from fractions import Fraction as F
    assert {x[1] for x in LINES} == {b for b in BOARDS if b.rsplit('_', 1)[0] not in ANIM} | set(ANIM)
    assert LHS != RHS and f'{LHS:.9e}' == f'{RHS:.9e}' and str(LHS)[:9] == str(RHS)[:9] and str(LHS)[9] != str(RHS)[9] and LHS % 2 == 1 and RHS % 2 == 0
    assert 6**3 + 8**3 == 728 == 9**3 - 1 and 3**2 + 4**2 == 5**2
    cs = {i**3 for i in range(1, 1300)}; assert not any(a**3 + b**3 in cs for a in range(1, 1001) for b in range(a, 1001))
    for q in (x for x in range(2, 40) if all(x % d for d in range(2, x)) and x != 11): assert AP[q] == q - sum(E(x, y) % q == 0 for x in range(q) for y in range(q)), q
    B = [F(1)]  # 正則でない素数: ベルヌーイ数 B_2..B_{p-3} の分子を割る
    for m in range(1, 98): B.append(-sum(math.comb(m + 1, k) * B[k] for k in range(m)) / (m + 1))
    assert [q for q in range(3, 100) if all(q % d for d in range(2, q)) and any(B[k].numerator % q == 0 for k in range(2, q - 2, 2))] == [37, 59, 67]
    def genus(n):  # X_0(n) の種数 = 重さ 2 のカスプ形式の次元
        ps = [d for d in range(2, n + 1) if n % d == 0 and all(d % e for e in range(2, d))]; mu = F(n)
        for d in ps: mu *= F(d + 1, d)
        e2 = sum((x*x + 1) % n == 0 for x in range(n)); e3 = sum((x*x + x + 1) % n == 0 for x in range(n)); cusp = sum(sum(math.gcd(k, g) == 1 for k in range(1, g + 1)) for d in range(1, n + 1) if n % d == 0 for g in [math.gcd(d, n // d)])
        return 1 + mu / 12 - F(e2, 4) - F(e3, 3) - F(cusp, 2)
    assert [genus(n) for n in (1, 2, 7, 11, 14, 37)] == [0, 0, 0, 1, 1, 2]  # 1, 2, 7 が 0 なので、14 と 37 はすべて新形式
    long = [x[4] for x in LINES if x[4].count('\n') > 1 or max(map(len, x[4].split('\n'))) > 28]; print('長い字幕', long)
    print('ok', len(LINES), 'せりふ', series(), {q: len(v) for q, v in POINTS.items()})
