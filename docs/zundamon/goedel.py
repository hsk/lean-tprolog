"""番外編: 完全性定理と不完全性定理。動画は `zundamovie goedel.py`、黒板の例の確かめは `python3 goedel.py`。"""
import math, pathlib, sys
MOVIE = pathlib.Path.home() / 'Documents/cs-history/movie'
if str(MOVIE) not in sys.path: sys.path.insert(0, str(MOVIE))
from board import *
OUT, BYE = 'goedel', 'この動画は、ここで、おしまいなのだ！'
Z, M = 'z', 'm'; N, H, W, S = 'normal', 'happy', 'wow', 'sad'
X, C, A, J, D, P, Y = 'shock', 'cry', 'angry', 'jito', 'down', 'smug', 'shy'
CAST = 'sprites'
# ---- 読み。字幕から作り、おかしい所だけ手で書く
YOMI = [('不完全性定理', 'ふかんぜんせい定理'), ('完全性定理', 'かんぜんせい定理'), ('無矛盾', 'むむじゅん'), ('1つ', 'ひとつ'), ('2つ', 'ふたつ'), ('3つ', 'みっつ'), ('1個', 'いっこ'), ('2人', 'ふたり'), ('文', 'ぶん'), ('論ぶん', '論文'), ('真', 'しん'), ('偽', 'ぎ'), ('G', 'ジー'), ('Lean', 'リーン'), ('Prolog', 'プロログ'), ('公理', 'こうり'), ('反例', 'はんれい'), ('中身', 'なかみ'), ('何でも', 'なんでも'), ('外', 'そと'), ('\n', '')]
def say(t):
    for a, b in YOMI: t = t.replace(a, b)
    return re.sub('[「」]', '', t).replace('……', '、').lstrip('、')
LINES = []
def l(who, board, me, you, text, read=None): LINES.append((who, board, me, you, text, read or say(text)))

# ======== 台本 ========
l(Z, 'title', P, N, '今日は、ゲーデルの2つの定理なのだ。\n完全性定理と、不完全性定理！')
l(M, 'title', J, N, '完全なの？ 不完全なの？\nどっちなのよ')
l(Z, 'two', H, N, 'どっちも、正しいのだ。\nしかも、どっちも、ゲーデルが証明したのだ')
l(M, 'two', A, X, '自分で自分に、反論してるじゃない！')
l(Z, 'two', N, N, '実は、「完全」の意味が、違うのだ。\n1つずつ、見ていくのだ')
# 2 つの言葉
l(Z, 'words', N, N, 'まず、言葉を2つ。「証明できる」は、\n公理から、決まった規則だけで、たどり着けること')
l(Z, 'words', N, N, '「正しい」は、世界を1つ決めて、\n見に行ったら、本当にそうなっていること')
l(M, 'words', N, N, '紙の上の話と、世界の話。\n別々のものなのね')
# 完全性定理
l(Z, 'mochi', H, N, '例なのだ。「みんなが好きなもちが、ある」なら、\n「みんなに、好きなもちがある」。正しいのだ？')
l(M, 'mochi', N, N, 'ずんだもちを、みんなが好きなら、\n誰にでも、好きなもちはあるわね。正しいわ')
l(Z, 'mochi2', N, N, 'どんな世界でも正しい。\nそして、証明も、1行で書けるのだ', 'どんな世界でも正しい。そして、証明も、いちぎょうで書けるのだ')
l(Z, 'back', P, N, 'じゃあ、逆は？ みんなに好きなもちがあるなら、\nみんなが好きなもちが、ある？')
l(M, 'back', H, W, '私はきなこ、あなたはずんだ。\nほら、反例の世界よ！', 'わたしはきなこ、あなたはずんだ。ほら、はんれいの世界よ！')
l(Z, 'comp', H, N, '証明があるか、反例の世界があるか。\n必ず、どちらかなのだ。これが、完全性定理！')
l(M, 'comp', W, H, 'どの世界でも正しいのに、\n証明だけが見つからない、ということは、ないのね')
l(Z, 'comp2', N, N, '「完全」なのは、証明の規則のほうなのだ。\n規則は、もう足さなくていいのだ')
l(Z, 'comp2', N, N, 'だから、証明があるなら、順番に探せば、\nいつか必ず見つかるのだ。Prologの先祖なのだ', 'だから、証明があるなら、順番に探せば、いつか必ず見つかるのだ。プロログの、ご先祖なのだ')
l(M, 'comp2', J, N, 'なかったら？')
l(Z, 'comp2', D, N, '……永遠に、探し続けるかもしれないのだ')
# ヒルベルト
l(Z, 'hilbert', N, N, '次は、数の世界。足し算と掛け算の公理を並べて、\n数のことを、全部証明したいのだ')
l(M, 'hilbert', N, N, '数学者のヒルベルトの、夢ね。\n「我々は、知らねばならない」', '数学者のヒルベルトの、夢ね。われわれは、知らねばならない')
l(Z, 'hilbert', P, N, '1930年9月。その有名な演説の、ほんの少し前、\n同じ町で、24歳のゲーデルが、ぼそっと言ったのだ', 'せんきゅうひゃくさんじゅうねん、くがつ。その有名な演説の、ほんの少しまえ、同じ町で、にじゅうよんさいのゲーデルが、ぼそっと言ったのだ')
l(Z, 'inc1', H, X, '「正しいのに、証明できない文が、あります」', '正しいのに、証明できないぶんが、あります')
# 証明
l(M, 'inc1', X, N, 'そんな文、どうやって作るの？')
l(Z, 'num', N, N, 'まず、文を、数にするのだ。記号に番号を付けて、\n素数の肩に乗せるのだ', 'まず、ぶんを、数にするのだ。記号に番号を付けて、そすうの肩に乗せるのだ')
l(M, 'num', N, N, '270を素因数分解すれば、\n元の文に戻せるのね', 'にひゃくななじゅうを、そいんすうぶんかいすれば、もとのぶんに戻せるのね')
l(Z, 'num2', P, N, '証明も、文の列だから、数になる。すると、\n「証明できる」が、数の計算の話になるのだ')
l(M, 'num2', W, H, '数の公理が、\n自分自身の話を、できるようになった！')
l(Z, 'quine', N, N, '次は、自分を指す文。これは、自分自身を\nそのまま印刷するプログラムと、同じ仕掛けなのだ', '次は、自分を指すぶん。これは、自分自身をそのまま印刷するプログラムと、同じ仕掛けなのだ')
l(M, 'quine', X, N, '本当に、同じものが出てる……')
l(Z, 'g', H, N, '材料は、そろったのだ。できた文が、これ。\n「この文は、証明できない」')
l(M, 'g', J, N, '「この文は嘘です」みたいな、\n屁理屈じゃないの？', 'このぶんは嘘です、みたいな、へりくつじゃないの？')
l(Z, 'liar', N, N, '「嘘です」は、真でも偽でも、困るのだ。\nでも、「証明できない」は、困らないのだ')
l(Z, 'arg', N, N, 'もし、証明できたとするのだ。すると、\n「証明できない」という嘘を、証明したことになる')
l(M, 'arg', N, N, '公理に矛盾がないなら、それは、ありえない。\nだから、証明できない')
l(M, 'arg', X, H, '……あっ。\nそれって、この文の言うとおりじゃない！', 'あっ。それって、このぶんの言うとおりじゃない！')
l(Z, 'arg', H, W, 'そうなのだ！ だから、正しい。\n正しいのに、証明できないのだ！')
# 足しても
l(M, 'add', P, N, '簡単よ。その文を、\n公理に足せばいいじゃない')
l(Z, 'add', P, N, 'すると、新しい公理で、\nまた、新しい「この文」が作れるのだ')
l(M, 'add', A, X, 'モグラたたきじゃない！')
l(Z, 'second', N, N, '2つ目の不完全性定理は、もっと厳しいのだ。\n「私に矛盾はない」を、自分では証明できないのだ', 'ふたつめの、ふかんぜんせい定理は、もっと厳しいのだ。わたしに矛盾はない、を、自分では証明できないのだ')
l(M, 'second', J, Y, '「ぼくは、つまみ食いしてないのだ」って、\n自分で言っても、証拠にならないのと同じね')
# グッドスタイン
l(M, 'good0', N, N, 'でも、「この文は」なんて、変な文だけでしょ。\n普通の数学には、関係ないわよね？')
l(Z, 'good', P, N, 'それが、あるのだ。3から始めて、\n底を1つ上げては、1を引く。すぐに0になるのだ', 'それが、あるのだ。さんから始めて、ていをひとつ上げては、いちを引く。すぐにゼロになるのだ')
l(Z, 'good4', X, N, '4から始めると、26、41、60……。\nずっと、増えていくのだ！', 'よんから始めると、にじゅうろく、よんじゅういち、ろくじゅう。ずっと、増えていくのだ！')
l(Z, 'good4', N, X, 'でも、必ず0に戻るのだ。かかる歩数は、\n書くだけで、1億2千万けたなのだ', 'でも、必ずゼロに戻るのだ。かかるほすうは、書くだけで、いちおくにせんまんけたなのだ')
l(Z, 'good4', N, N, '「どの数から始めても、0に戻る」。これは、\n正しいのに、普通の数の公理では証明できないのだ', 'どの数から始めても、ゼロに戻る。これは、正しいのに、ふつうの数のこうりでは証明できないのだ')
# 2 つの定理を合わせる
l(M, 'meet', N, N, '待って。完全性定理は、証明がないなら、\n反例の世界がある、だったわよね')
l(Z, 'meet', H, N, 'いい所に気づいたのだ！ 2つを合わせると、\nあの文が偽になる世界が、あるはずなのだ', 'いいところに気づいたのだ！ふたつを合わせると、あのぶんがぎになる世界が、あるはずなのだ')
l(Z, 'line', N, N, 'その世界では、0、1、2……と全部並んだ、\nさらに先に、別の数が住んでいるのだ', 'その世界では、ゼロ、いち、に、と全部並んだ、さらに先に、別の数が住んでいるのだ')
l(M, 'line', W, H, '同じ公理を守っているのに、\n私たちの知らない、数の世界……！', '同じこうりを守っているのに、わたしたちの知らない、数の世界！')
l(Z, 'line2', H, N, '完全性は、「全部の世界で正しいなら、証明できる」。\n不完全性は、「公理だけでは、世界が1つに決まらない」')
l(M, 'line2', H, H, 'けんかしていたんじゃなくて、\n2つで1つの話だったのね')
# 誤解
l(M, 'limit', N, N, 'つまり、「人間の理性には限界がある」\nということね？')
l(Z, 'limit', N, N, 'それは、言いすぎなのだ。条件は、3つ。\n矛盾がない、機械で確かめられる、数の計算ができる')
l(Z, 'limit', N, N, '足し算だけの数の世界なら、\n公理で、全部決まるのだ', '足し算だけの数の世界なら、こうりで、全部決まるのだ')
l(M, 'lean', N, N, 'いつも使っているLeanも、\nこの条件に、当てはまるの？')
l(Z, 'lean', Y, N, '当てはまるのだ。でも、その Leanで、\n2つの定理は、もう証明されているのだ'.replace('その Lean', 'そのLean'))
l(M, 'lean', H, H, '自分の限界を、\n自分で証明できるなんて、えらいわ')
# まとめ
l(Z, 'sum', H, H, 'まとめなのだ。規則は、完全。\nでも、公理は、どれだけ足しても、不完全！')
l(Z, 'sum', P, N, 'だから、宿題が終わっていないことは、\nぼくには、証明できないのだ')
l(M, 'sum', A, X, 'それは、反例を見れば分かるわよ！\n白紙じゃない！', 'それは、はんれいを見ればわかるわよ！はくしじゃない！')
l(Z, 'credit', H, H, 'この動画は、ここで、おしまいなのだ！')

# ======== 図 ========
WH, RED, BLUE, YEL, DIM = '#f7f5ea', '#ff9d8f', '#8fd0ff', '#ffe066', '#a8bdb3'
T = lambda x, y, t, fs=36, c=WH, a='middle': f'<text x="{x:.1f}" y="{y:.1f}" font-size="{fs}" fill="{c}" text-anchor="{a}" font-family="Hiragino Sans" font-weight="700">{t}</text>'
svg = lambda w, h, s: f'<svg style="align-self:center;flex:none" width="{w}" height="{h}" viewBox="0 0 {w} {h}">{s}</svg>'
h2 = lambda s: f'<h2>{mark(s)}</h2>'
rows = lambda *r: '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in x) + '</tr>' for x in r) + '</table>'
say_box = lambda s, c='y': f'<div class="say {c}">{mark(s)}</div>'
CSS = 'td{white-space:nowrap}h2{font-size:46px}sup{font-size:.62em;line-height:0}.say{align-self:center;border:6px solid #ffe066;border-radius:24px;padding:22px 44px;font-size:56px;color:#ffe066}.say.r{border-color:#ff9d8f;color:#ff9d8f}.say.b{border-color:#8fd0ff;color:#8fd0ff}.say.sm{font-size:40px;padding:14px 30px}.eq{font:700 60px/1.4 "Times New Roman","Hiragino Sans",serif;text-align:center}.num td{text-align:center}'
up = lambda s: re.sub(r'\^(\w+)', r'<sup>\1</sup>', s)
def world(x, name, people, mochi, likes, c):  # 左に人、右にもち。線は「好き」
    s = f'<rect x="{x}" y="10" width="440" height="300" rx="20" fill="#17302a" stroke="{c}" stroke-width="5"/>' + T(x + 220, 352, name, 32, c)
    Yp = lambda i: 105 + i * 110
    for i, j in likes: s += f'<path d="M{x+190} {Yp(i)}L{x+290} {Yp(j)}" stroke="{YEL}" stroke-width="7" stroke-linecap="round"/>'
    for i, n in enumerate(people): s += T(x + 95, Yp(i) + 12, n, 32)
    for j, n in enumerate(mochi): s += T(x + 365, Yp(j) + 12, n, 32, '#b9dc93' if n == 'ずんだ' else '#f0c9a0')
    return s
PEOPLE, MOCHI = ('ずんだもん', 'めたん'), ('ずんだ', 'きなこ')
SAME, DIFF = [(0, 0), (1, 0)], [(0, 0), (1, 1)]
def one_for_all(r, n, m): return any(all((h, k) in r for h in range(n)) for k in range(m))
def all_have(r, n, m): return all(any((h, k) in r for k in range(m)) for h in range(n))
# ゲーデル数（記号の番号はこの動画で決めた例）
SYM = {'0': 1, 'S': 2, '=': 3, '+': 4, '×': 5}; PR = [2, 3, 5, 7, 11, 13]
def goedel(s): return math.prod(p ** SYM[c] for p, c in zip(PR, s))
def decode(n):
    s = ''
    for q in PR:
        k = 0
        while n % q == 0: n //= q; k += 1
        if k: s += {v: c for c, v in SYM.items()}[k]
    return s
QUINE = "s = 's = %r\\nprint(s %% s)'\nprint(s % s)"
# グッドスタイン列: 底 b で（肩の数も）書き、b を b+1 に替えて 1 を引く
def bump(n, b): return sum(d * (b + 1) ** bump(k, b) for k, d in enumerate(digits(n, b)) if d) if n else 0
def digits(n, b):
    out = []
    while n: out.append(n % b); n //= b
    return out
def goodstein(n, k):
    out, b = [n], 2
    while len(out) < k and out[-1]: out.append(bump(out[-1], b) - 1); b += 1
    return out
G3, G4 = goodstein(3, 20), goodstein(4, 8)
STEPS = int(402653211 * math.log10(2) + math.log10(3)) + 1  # 3·2^402653211 − 2 のけた数
def line(u):  # 普通の数は右へ行くほど詰まる。その先に、両側に続く数が現れる
    X0 = lambda n: 50 + 430 * (1 - .78 ** n); s = f'<path d="M50 150H490" stroke="{WH}" stroke-width="5"/>'; k = min(1, u / .5); v = max(0, (u - .5) / .5)
    for n in range(int(28 * k) + 1): s += f'<path d="M{X0(n):.1f} 128V172" stroke="{YEL}" stroke-width="{max(1.5, 7 * .9 ** n):.1f}"/>' + (T(X0(n), 215, str(n), max(18, 36 - 3 * n)) if n < 6 else '')
    s += T(265, 90, '普通の数', 36, YEL)
    if v > 0:
        t = f'<path d="M560 150H940" stroke="{WH}" stroke-width="5" stroke-dasharray="4 12"/>'
        for i, n in enumerate(('c−2', 'c−1', 'c', 'c+1', 'c+2')): x = 600 + i * 75; t += f'<path d="M{x} 128V172" stroke="{RED}" stroke-width="7"/>' + T(x, 215, n, 28, RED)
        s += f'<g opacity="{v:.2f}">{t}' + T(750, 90, 'どの普通の数より、大きい', 32, RED) + T(525, 162, '…', 40, DIM) + '</g>'
    return svg(980, 250, s)
BOARDS = {
 'title': '<h1>完全性定理と<br>不完全性定理</h1>' + p('ゲーデルの、2 つの定理', 'c m') + p('「完全」なのに「不完全」？', 'c'),
 'two': h2('どちらも、ゲーデル') + rows(('1929 年', '[b:完全性定理]', '博士論文'), ('1931 年', '[r:不完全性定理]', '論文が出る')) + p('矛盾しているように、見えるけれど……', 'c m'),
 'words': h2('別々の、2 つの言葉') + rows(('[b:証明できる]', '公理から、規則だけで、たどり着く'), ('[y:正しい]', 'その世界を見ると、そうなっている')) + p('公理：初めに認める決まり', 'c s') + p('世界：公理を全部守っている物の集まり（モデル）', 'c s'),
 'mochi': svg(990, 370, world(275, '例の世界', PEOPLE, MOCHI, SAME, BLUE)) + p('[b:みんなが好きなもちが、ある]', 'c m') + p('⇒ [y:みんなに、好きなもちがある]', 'c m'),
 'mochi2': h2('どの世界でも正しい。証明もある') + code('theorem iki :\n  (∃ m, ∀ h, suki h m) → (∀ h, ∃ m, suki h m)\n  := [y:fun ⟨m, p⟩ h => ⟨m, p h⟩]', 'md') + p('「そのもち m を、そのまま答えればよい」', 'c') + p('Lean で確かめた（goedel.lean）', 'c g s'),
 'back': svg(990, 370, world(275, '反例の世界', PEOPLE, MOCHI, DIFF, RED)) + p('みんなに、好きなもちは[y:ある]', 'c m') + p('みんなが好きなもちは、[r:ない]', 'c m'),
 'comp': h2('完全性定理') + say_box('どの世界でも正しいなら、証明できる', 'b sm') + p('言いかえると、どんな文にも', 'c') + p('[b:証明がある]　か　[r:反例の世界がある]', 'c m') + p('∀ と ∃ で書く、普通の論理（一階述語論理）の話', 'c g s'),
 'comp2': h2('完全なのは、証明の規則') + rows(('証明が[b:ある]', '順番に探せば、いつか見つかる'), ('証明が[r:ない]', '止まらないことがある')) + p('導出原理（1965 年）が、この探し方を速くして、', 'c s') + p('そこから Prolog が生まれた', 'c s'),
 'hilbert': h2('ヒルベルトの夢') + p('数のことを、公理から[y:全部]証明したい', 'c') + say_box('我々は知らねばならない。<br>我々は知るであろう。'.replace('<br>', '\n'), 'sm pre') + p('1930 年 9 月、ケーニヒスベルク', 'c s') + p('その直前、同じ町の会議の討論で、ゲーデルが発言', 'c s'),
 'inc1': h2('（第 1）不完全性定理') + p('数の計算ができる公理（機械で確かめられるもの）は、', 'c s') + p('矛盾がない限り', 'c s') + say_box('証明も、否定の証明も、\nできない文がある', 'r sm pre') + p('正しいのに証明できない文が、必ず残る', 'c m'),
 'num': h2('文を、数にする') + rows(('記号', '　'.join(SYM)), ('番号', '　'.join(map(str, SYM.values())))) + '<div class="eq">' + up(mark('0 = 0　→　[b:2]^1 × [b:3]^3 × [b:5]^1 = [y:%d]' % goedel('0=0'))).replace('</i>^1', '</i><sup>1</sup>').replace('</i>^3', '</i><sup>3</sup>') + '</div>' + p('1 番目の記号は 2 の肩、2 番目は 3 の肩、…', 'c s') + p('番号の付け方は、この動画で決めた例', 'c g s'),
 'num2': h2('証明も、数になる') + rows(('文', '記号の列', '→ 数'), ('証明', '文の列', '→ 数'), ('「x は y の証明」', '計算で確かめられる', '→ [y:数の性質]')) + p('「[y:証明できる]」が、数についての文になる', 'c'),
 'quine': h2('自分自身を印刷するプログラム') + code(QUINE) + '<div class="arrow">↓ 動かす（Python）</div>' + code('[y:' + QUINE + ']') + p('自分の「型紙」に、型紙そのものをはめ込む', 'c s'),
 'g': h2('ゲーデルの文 G') + say_box('この文は、証明できない') + p('中身は、足し算と掛け算だけの、長い長い数の式', 'c') + p('「この」は、自分の番号（ゲーデル数）で指す', 'c s'),
 'liar': h2('似ているけれど、違う') + rows(('「この文は[r:嘘]です」', '真でも偽でも', '[r:困る]'), ('「この文は[b:証明できない]」', '正しいだけ', '[b:困らない]')) + p('「正しい」と「証明できる」が、別だから', 'c'),
 'arg': h2('G ＝「G は、証明できない」') + rows(('1', 'G が[r:証明できた]とする'), ('2', '「証明できない」は、[r:嘘]だったことになる'), ('3', '嘘を証明した。矛盾がないなら、ありえない'), ('4', 'だから G は[b:証明できない]'), ('5', 'それは G の言うとおり。G は[y:正しい]')) + p('否定も証明できないことまで、1936 年のロッサーの文なら', 'c g t') + p('「矛盾がない」だけから言える（ゲーデルは少し強い条件を使った）', 'c g t'),
 'add': h2('公理に足しても、終わらない') + rows(('公理', '証明できない文 [r:G]'), ('公理 + G', '証明できない文 [r:G′]'), ('公理 + G + G′', '証明できない文 [r:G″]'), ('…', '…')) + p('足し方が機械的に決まる限り、いつまでも', 'c'),
 'second': h2('第 2 不完全性定理') + say_box('自分に矛盾がないことを、\n自分では証明できない', 'r sm pre') + p('もっと強い公理からなら、証明できる', 'c') + p('でも、その強い公理の無矛盾は……？', 'c'),
 'good0': '<h1>普通の数学にも、<br>あるの？</h1>',
 'good': h2('グッドスタイン列') + rows(('底', *map(str, range(2, 2 + len(G3)))), ('数', *(f'[y:{x}]' for x in G3))).replace('<table>', '<table class="num">') + code('3 = 2 + 1  →  3 + 1  →  1 を引いて 3\n3 = 3      →  4      →  1 を引いて 3\n3（底は 4）→  3      →  1 を引いて 2', 'md') + p('底 b で書いて、b を b+1 に替え、1 を引く', 'c s'),
 'good4': h2('4 から始めると') + p('　'.join(map(str, G4)) + '　…', 'c') + up(p('4 ＝ 2^2　→　3^3 − 1 ＝ 26', 'c m')) + p(f'0 に戻るまでの歩数は、約 {STEPS / 1e8:.1f} 億[y:けた]の数', 'c') + p('必ず 0 に戻る: グッドスタイン（1944 年）', 'c s') + p('普通の数の公理（ペアノ算術）では証明できない: カービーとパリス（1982 年）', 'c t'),
 'meet': h2('2 つを、合わせると') + rule(['G は証明できない（[r:不完全性]）', '証明か反例の世界（[b:完全性]）'], '[y:G が偽になる世界がある]', cls='mid') + p('私たちの普通の数では、G は正しい', 'c') + p('では、G が偽の世界って、どんな世界？', 'c'),
 'line2': h2('2 つの「完全」') + rows(('[b:完全性]', '規則の話', '全部の世界で正しい → 証明できる'), ('[r:不完全性]', '公理の話', '公理だけでは、世界が絞れない')) + p('普通の数だけで正しい文は、証明できるとは限らない', 'c'),
 'limit': h2('不完全性定理の、3 つの条件') + rows(('1', '矛盾が[y:ない]'), ('2', '証明かどうか、[y:機械で確かめられる]'), ('3', '[y:足し算と掛け算]で、数の計算ができる')) + p('足し算だけの自然数は、完全に決まる（プレスバーガー、1929 年）', 't c') + p('実数の足し算・掛け算・大小も、そう（タルスキ）', 't c'),
 'lean': h2('Lean と、ゲーデル') + rows(('Lean は……', '自分の無矛盾を証明できない（無矛盾なら）'), ('Lean で……', '[b:完全性定理]も、[r:不完全性定理]も証明済み')).replace('<table>', '<table style="font-size:33px">') + p('証明のライブラリ: FormalizedFormalLogic / Foundation', 'c s') + p('「Lean に矛盾がない」と「定理を証明できる」は、別の話', 'c s'),
 'sum': h2('まとめ') + rows(('[b:完全性]', '全部の世界で正しいなら、証明がある'), ('[r:不完全性]', '証明も反証もできない文が、必ず残る'), ('[y:合わせると]', '公理の守れる世界は、1 つではない')) + p('「正しい」と「証明できる」を、分けて考える', 'c'),
 'credit': h2('クレジット') + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん', 's') + p('もとの論文: Gödel（1930, 1931）、Rosser（1936）、Goodstein（1944）、', 't') + p('　　　Kirby, Paris（1982）', 't') + p('Lean の証明: github.com/FormalizedFormalLogic/Foundation', 't') + p('立ち絵: 坂本アヒル', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト（二次創作）', 's') + p('台本、黒板、動画、音楽: Claude Code が生成', 's'),
}
CSS += '.rule.mid{font-size:34px}.rule.mid .up{gap:36px}.rule.mid .dn{font-size:46px}pre.md{font-size:31px}.pre{white-space:pre;text-align:center}'
ANIM = {'line': (40, 4.5, False)}
DRAW = {'line': lambda u: h2('G が偽になる、数の世界') + line(u) + p('普通の数の公理は、全部[y:守っている]', 'c m') + p('でも、どこまで数えても届かない数がいる（超準モデル）', 'c s')}
for k, (n, _, _) in ANIM.items(): BOARDS |= {f'{k}_{i}': DRAW[k](i / (n - 1)) for i in range(n)}
SE = {'title': 'open', 'two': 'huh', 'words': 'ding', 'mochi': 'pop', 'back': 'quiz', 'comp': 'sparkle', 'hilbert': 'open', 'inc1': 'shock', 'quine': 'ding', 'g': 'sparkle', 'liar': 'huh', 'second': 'ding', 'good0': 'huh', 'good4': 'shock', 'meet': 'ding', 'line': 'sparkle', 'limit': 'huh', 'lean': 'ding', 'sum': 'sparkle', 'credit': 'open'}
LINE_SE = {'そうなのだ！ だから': 'sparkle'}

if __name__ == '__main__':  # 黒板の例を確かめる（ゲーデルの定理そのものは確かめていない）
    import itertools, subprocess
    here = pathlib.Path(__file__).resolve().parent
    assert {x[1] for x in LINES} == {b for b in BOARDS if b.rsplit('_', 1)[0] not in ANIM} | set(ANIM)
    for n, m in itertools.product((1, 2, 3), repeat=2):  # 小さい世界を全部: 行きは必ず成り立つ
        cells = list(itertools.product(range(n), range(m)))
        for bits in itertools.product((0, 1), repeat=len(cells)):
            r = {c for c, b in zip(cells, bits) if b}; assert not one_for_all(r, n, m) or all_have(r, n, m)
    assert one_for_all(SAME, 2, 2) and all_have(DIFF, 2, 2) and not one_for_all(DIFF, 2, 2)
    assert goedel('0=0') == 270 and decode(270) == '0=0'
    assert subprocess.run([sys.executable, '-c', QUINE], capture_output=True, text=True).stdout == QUINE + '\n'
    assert G3 == [3, 3, 3, 2, 1, 0] and G4[:4] == [4, 26, 41, 60] and round(STEPS / 1e7) == 12, (G3, G4, STEPS)
    r = subprocess.run(['lake', 'env', 'lean', str(here / 'goedel.lean')], cwd=here.parents[1] / 'lean-union-dependent', capture_output=True, text=True); assert r.returncode == 0 and 'does not depend on any axioms' in r.stdout, r.stdout + r.stderr
    assert 'fun ⟨m, p⟩ h => ⟨m, p h⟩' in (here / 'goedel.lean').read_text()
    print('長い字幕', [x[4] for x in LINES if x[4].count('\n') > 1 or max(map(len, x[4].split('\n'))) > 28]); print('ok', len(LINES), 'せりふ', G4, STEPS)
