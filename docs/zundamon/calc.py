"""番外編: Lean で電卓を作る。動画は `zundamovie calc.py`、黒板のコードと答えの確かめは `python3 calc.py`。"""
import pathlib, re, sys
MOVIE = pathlib.Path.home() / 'Documents/cs-history/movie'
if str(MOVIE) not in sys.path: sys.path.insert(0, str(MOVIE))
from board import *
OUT, BYE, CAST = 'calc', '式は、木なのだ！', 'sprites'
Z, M = 'z', 'm'
N, H, W, S, X, C, A, J, Q, D, P, Y = 'normal', 'happy', 'wow', 'sad', 'shock', 'cry', 'angry', 'jito', 'huh', 'down', 'smug', 'shy'
YOMI = [('1+2×3', 'いち足すに掛けるさん'), ('1+2*3', 'いち足すに掛けるさん'), ('10-3-2', '10引くさん引くに'), ('1/0', 'いち割るゼロ'), ('1つ', 'ひとつ'), ('2つ', 'ふたつ'), ('3つ', 'みっつ'), ('4つ', 'よっつ'), ('5行', 'ごぎょう'), ('eval', 'イーバル'), ('none', 'ノン'), ('何でも', 'なんでも'), ('some', 'サム'), ('Lean', 'リーン'), ('中身', 'なかみ'), ('0', 'ゼロ'), ('1ゼロ', '10'), ('\n', '')]
def say(t):
    for a, b in YOMI: t = t.replace(a, b)
    return re.sub(r'[「」]', '', t).replace('……', '、').lstrip('、')
LINES = []
def l(who, board, me, you, text, read=None): LINES.append((who, board, me, you, text, read or say(text)))

# ======== 台本 ========
l(Z, 'title', H, N, '今日は、電卓を作るのだ！')
l(M, 'title', J, N, '電卓なら、スマホに入ってるわよ')
l(Z, 'title', P, J, '自分で作ると、えらい気分になれるのだ')
l(M, 'quiz', N, N, 'まず問題ね。1+2×3は、いくつ？')
l(Z, 'quiz', P, N, '左から順番に、1足す2で、3。\n3掛ける3で、9なのだ！', '左から順番に、いち足すにで、さん。さん掛けるさんで、きゅうなのだ！')
l(M, 'seven', A, X, '掛け算が先！ 答えは、7よ！', '掛け算が先！答えは、ななよ！')
l(Z, 'seven', Y, N, '……この間違いを、しない電卓を作るのだ', 'このまちがいを、しない電卓を作るのだ')
l(Z, 'lean', N, N, '使うのは、Leanという言語なのだ。\nプログラムも書けて、証明もできるのだ')
l(M, 'lean', Q, N, '電卓に、証明？')
l(Z, 'lean', P, N, 'それは、最後のお楽しみなのだ')
# 木
l(Z, 'tree', N, N, 'まず、式を、木の形に書くのだ。\n先に計算する所を、下に置くのだ')
l(M, 'tree', N, N, '2掛ける3が下で、\n1足す、が上ね', 'に掛けるさんが下で、いち足す、が上ね')
l(Z, 'tree2', H, N, '下から計算すると、6。\nそれから、1を足して……', '下から計算すると、ろく。それから、いちを足して')
l(M, 'tree3', W, H, '7だわ！ 木にしたら、\n順番を間違えようがないのね', 'ななだわ！木にしたら、順番をまちがえようがないのね')
l(Z, 'two', N, N, 'かっこを付けた式は、別の木になるのだ。\nかっこの代わりに、形が順番を覚えているのだ')
l(Z, 'expr', N, N, 'これを、Leanで書くのだ。\n式とは、数か、足す、引く、掛ける、割る')
l(M, 'expr', N, N, 'aとbの所にも、また式が入るのね。\nだから、木がいくらでも大きくなる', 'エーとビーの所にも、また式が入るのね。だから、木がいくらでも大きくなる')
# 計算
l(Z, 'eval', N, N, '計算する係は、eval。たったの5行なのだ', '計算する係は、イーバル。たったの、ごぎょうなのだ')
l(M, 'eval', N, N, '数なら、そのまま。足すの木なら、\n左と右を計算して、足すのね')
l(Z, 'eval', H, N, 'それだけなのだ。\n下の木は、自分自身に頼むのだ')
l(M, 'run1', W, H, '7！ ちゃんと、出たわ', 'なな！ちゃんと、出たわ')
# 文字を読む
l(M, 'read', J, N, 'でも、電卓に木を打ち込む人は、いないわよ')
l(Z, 'read', N, N, 'そこで、文字を読んで、\n木にする係がいるのだ。3人で、分担するのだ', 'そこで、文字を読んで、木にする係がいるのだ。さんにんで、分担するのだ')
l(Z, 'team', N, N, '足し算係は、自分では読まないで、\n掛け算係に頼む。掛け算係は、数の係に頼むのだ')
l(M, 'team', J, N, '丸投げの、丸投げじゃない')
l(Z, 'team2', P, N, 'それがいいのだ。足し算係に届いた時、\n2掛ける3は、もう1つの固まりなのだ', 'それがいいのだ。足し算係に届いた時、に掛けるさんは、もうひとつの固まりなのだ')
l(M, 'team2', W, H, 'だから、掛け算が先になるのね！')
l(Z, 'paren', N, N, 'かっこが来たら、数の係は、\n中を、足し算係に頼むのだ')
l(M, 'paren', H, N, '一番右が、一番左に頼むの？\nぐるっと、回るのね')
l(Z, 'code', N, N, 'これが、足し算係の仕事なのだ。\n「+」を見たら、続きをもらって、木を大きくする', 'これが、足し算係の仕事なのだ。足すの記号を見たら、続きをもらって、木を大きくする')
l(M, 'code', N, N, '記号がなくなったら、\nできた木と、残りの文字を返すのね')
l(Z, 'minus', N, N, 'ここで、もう1問。10-3-2は？')
l(M, 'minus', P, N, '5よ。簡単じゃない', 'ごよ。簡単じゃない')
l(Z, 'minus2', N, N, '木の作り方を間違えると、\n10引く、3引く2で、9になるのだ', '木の作り方をまちがえると、10引く、さん引くにで、きゅうになるのだ')
l(M, 'minus2', W, N, '引き算は、左から固めないと、\nだめなのね')
l(Z, 'minus2', H, N, 'さっきのコードは、左から木を育てるから、\n大丈夫なのだ')
# 0 で割る
l(Z, 'run2', P, N, '完成なのだ！ 何でも、打ち込むのだ')
l(M, 'zero', P, N, 'じゃあ、1/0は？')
l(Z, 'zero', N, N, '答えは、0なのだ', '答えは、ゼロなのだ')
l(M, 'zero', A, X, '違うわよ！ 0で割ったら、\n答えは、ないの！')
l(Z, 'why0', S, N, 'Leanの割り算は、0で割ると、\n0を返す決まりなのだ', 'リーンの割り算は、ゼロで割ると、ゼロを返す決まりなのだ')
l(M, 'why0', N, N, '黙って間違えるのが、\n一番困るのよね', '黙ってまちがえるのが、一番困るのよね')
l(Z, 'opt', N, N, 'だから、答えに「ない」も足すのだ。\n答えがあればsome、なければnone')
l(Z, 'opt', N, N, '割る数が0なら、none。\nそうでなければ、割るのだ')
l(M, 'run3', H, H, '今度は、ちゃんと断ったわ！')
# 証明
l(Z, 'thm', P, N, '最後のお楽しみ、証明なのだ。\n「0を足しても、答えは変わらない」')
l(M, 'thm', Q, N, '当たり前じゃない？\n何回か、試せばいいでしょ')
l(Z, 'thm', N, N, '試せるのは、いくつかの式だけ。\n証明すれば、どんな式でも、なのだ')
l(M, 'mul', H, N, 'じゃあ、これも証明して。\n「0を掛けたら、答えは0」', 'じゃあ、これも証明して。ゼロを掛けたら、答えはゼロ')
l(Z, 'mul', P, N, 'そんなの、簡単なのだ……。あれ？', 'そんなの、簡単なのだ。あれ？')
l(Z, 'fail', X, N, 'Leanが、通してくれないのだ！')
l(M, 'fail', Q, D, 'おかしいわね。0を掛けたら、0でしょ？')
l(M, 'think', N, N, '0を掛けても、0にならない式……。\nそんなの、ある？')
l(Z, 'why', W, N, 'あったのだ！ 掛ける前の式が、1/0なら？')
l(M, 'why', W, H, '答えが、ない！ 答えがない物に、\n0を掛けても、答えはないわ！')
l(Z, 'why', N, N, '「0を掛けたら、計算しないで0」と、\n近道をしたら、そこが間違いになるのだ')
l(M, 'why', N, N, '試しただけなら、見落としてたわね')
l(Z, 'fix', H, H, '「答えが出る式なら」と付けたら、\nちゃんと、通ったのだ！')
l(M, 'sum', H, H, '式は、木。下から計算する。\n読む時は、強い記号を、先に固める')
l(Z, 'sum', P, N, 'ぼくは、もう、電卓より賢いのだ！')
l(M, 'sum', A, X, 'さっき、1+2×3を、9って言ったでしょ！', 'さっき、いち足すに掛けるさんを、きゅうって言ったでしょ！')
l(Z, 'home', N, N, 'おまけの問題なのだ。\n「2の3乗」の係は、どこに入ればいい？', 'おまけの問題なのだ。にのさんじょうの係は、どこに入ればいい？')
l(M, 'home', H, H, '掛け算より強いから……。\nやってみてね！')
l(Z, 'credit', H, H, '式は、木なのだ！')

# ======== 黒板 ========
def rows(*rs): return '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in r) + '</tr>' for r in rs) + '</table>'
def tree(t, w=560, h=400, hot=()):  # 木の絵。t は（記号, 左, 右）か葉。hot の道（'', 'l', 'r', 'rl' ...）を黄色にする
    pos, n = {}, [0]
    def walk(t, path):
        if isinstance(t, tuple):
            walk(t[1], path + 'l'); me = n[0]; n[0] += 1; walk(t[2], path + 'r'); pos[path] = (me, t[0], True)
        else: pos[path] = (n[0], t, False); n[0] += 1
    walk(t, ''); dep = max(map(len, pos)) or 1; gx = w / (n[0] + .2); gy = (h - 110) / dep
    at = lambda p: (gx * (pos[p][0] + .6), 55 + gy * len(p)); s = ''
    for p in pos:
        if p: (a, b), (c, d) = at(p[:-1]), at(p); s += f'<path d="M{a:.0f} {b:.0f}L{c:.0f} {d:.0f}" stroke="#f7f5ea" stroke-width="6"/>'
    for p, (_, v, op) in pos.items():
        x, y = at(p); c = '#ffe066' if p in hot else '#8fd0ff' if op else '#f7f5ea'
        s += f'<circle cx="{x:.0f}" cy="{y:.0f}" r="44" fill="#17302a" stroke="{c}" stroke-width="6"/><text x="{x:.0f}" y="{y+17:.0f}" text-anchor="middle" font-size="48" font-weight="700" fill="{c}">{v}</text>'
    return f'<svg width="{w}" height="{h}" viewBox="0 0 {w} {h}" style="align-self:center">{s}</svg>'
def side(*xs): return '<div class="side">' + ''.join(f'<div>{x}</div>' for x in xs) + '</div>'
def chain(*on):  # 3 人の係
    who = [('足し算係', '+ −'), ('掛け算係', '× ÷'), ('数の係', '1 2 3')]
    return '<div class="chain">' + '<b>→</b>'.join(f'<div class="{"on" if i in on else ""}"><span>{a}</span><br><i class="g">{b}</i></div>' for i, (a, b) in enumerate(who)) + '</div>'
CSS = 'td{white-space:nowrap}.side{display:flex;justify-content:space-around;align-items:center;text-align:center}.side svg{display:block}.chain{display:flex;align-items:center;justify-content:center;gap:16px}.chain div{border:5px solid #5c8073;border-radius:18px;padding:16px 24px;text-align:center;font-size:42px}.chain .on{border-color:#ffe066;color:#ffe066}.chain b{font-size:56px;color:#ffe066}.chain i{font-size:34px}pre.mid{font-size:31px}pre.sm{font-size:28px}.huge{font-size:110px;text-align:center;line-height:1.2}'
T7, T9 = ('+', 1, ('×', 2, 3)), ('×', ('+', 1, 2), 3)
EXPR = 'inductive Expr where\n  | num (n : Int)\n  | add (a b : Expr)\n  | sub (a b : Expr)\n  | mul (a b : Expr)\n  | div (a b : Expr)'
EVAL = '  | .num n   => n\n  | .add a b => eval a + eval b\n  | .sub a b => eval a - eval b\n  | .mul a b => eval a * eval b\n  | .div a b => eval a / eval b'
RUN1 = 'eval (.add (.num 1)\n           (.mul (.num 2) (.num 3)))'
REST = "  | '+' :: s => do\n    let (b, s) ← product s\n    sumRest (.add a b) s\n  | '-' :: s => do\n    let (b, s) ← product s\n    sumRest (.sub a b) s\n  | s => some (a, s)"
DIV = '  | .div a b => do\n    let x ← eval a\n    let y ← eval b\n    if [y:y = 0] then [r:none] else return x / y'
ADD0 = 'theorem add_zero (a : Expr) :\n    eval (.add a (.num 0)) = eval a'
MUL0 = 'theorem mul_zero (a : Expr) :\n    eval (.mul a (.num 0)) = some 0'
MULOK = 'theorem mul_zero (a : Expr) (n : Int)\n    [y:(h : eval a = some n)] :\n    eval (.mul a (.num 0)) = some 0'
Q7 = '<p class="huge">1 + 2 × 3</p>'
BOARDS = {
 'title': '<h1>Lean で、<br>電卓を作る</h1>' + p('番外編: 四則演算の処理系', 'c m') + p('lean-tprolog', 'c g'),
 'quiz': '<h2>問題</h2>' + Q7 + p('いくつ？', 'c m'),
 'seven': '<h2>掛け算が先</h2>' + Q7 + rows(('左から順番に', '3 × 3', '[r:9]'), ('掛け算が先', '1 + 6', '[y:7]')),
 'lean': '<h2>Lean（リーン）</h2>' + rows(('プログラム', '書いて、動かせる'), ('証明', '正しいかを、機械が確かめる')) + p('知らなくても、大丈夫', 'c m'),
 'tree': '<h2>式を、木にする</h2>' + p('1 + 2 × 3', 'c m') + tree(T7, hot=('r',)) + p('[y:先に計算する所]が、下', 'c'),
 'tree2': '<h2>下から計算する</h2>' + p('1 + [y:6]', 'c m') + tree(('+', 1, 6), h=330, hot=('r',)) + p('2 × 3 が、6 になった', 'c'),
 'tree3': '<h2>下から計算する</h2>' + '<p class="huge y">7</p>' + p('木の形が、順番を決める', 'c m'),
 'two': '<h2>かっこは、木の形になる</h2>' + side(p('1 + 2 × 3') + tree(T7, 460, 360) + p('[y:7]', 'm'), p('(1 + 2) × 3') + tree(T9, 460, 360) + p('[y:9]', 'm')),
 'expr': '<h2>式とは、何か</h2>' + code(EXPR) + rows(('num', '数'), ('add sub mul div', '足す 引く 掛ける 割る')),
 'eval': '<h2>計算係 eval</h2>' + code('def eval : Expr → Int\n' + EVAL) + p('左を計算、右を計算、それから合わせる', 'c'),
 'run1': '<h2>動かす</h2>' + code('#eval ' + RUN1, 'mid') + '<p class="huge y">7</p>',
 'read': '<h2>文字を、木にする</h2>' + side(code('"1+2*3"'), '<p class="m y">→</p>', tree(T7, 420, 340)) + p('ここを作る', 'c m'),
 'team': '<h2>3 人で分担</h2>' + chain() + p('左の係は、右の係に頼む', 'c m') + p('強い記号ほど、数の近くで働く', 'c'),
 'team2': '<h2>足し算係に見えるもの</h2>' + chain(0) + '<p class="huge">1 + <i class="y">[2×3]</i></p>' + p('[y:2 × 3] は、もう固まっている', 'c m'),
 'paren': '<h2>かっこが来たら</h2>' + chain(0, 2) + '<p class="huge">( 1 + 2 ) × 3</p>' + p('数の係 → 足し算係に、中を頼む', 'c m'),
 'code': '<h2>足し算係の仕事</h2>' + code(REST) + rows(('product', '掛け算係に頼む'), ('a', 'ここまでにできた木')),
 'minus': '<h2>もう 1 問</h2>' + '<p class="huge">10 − 3 − 2</p>' + p('いくつ？', 'c m'),
 'minus2': '<h2>どちらから固めるか</h2>' + side(p('左から [y:○]') + tree(('−', ('−', 10, 3), 2), 460, 360) + p('[y:5]', 'm'), p('右から [r:×]') + tree(('−', 10, ('−', 3, 2)), 460, 360) + p('[r:9]', 'm')),
 'run2': '<h2>電卓、完成</h2>' + rows(('1+2*3', '[y:7]'), ('(1+2)*3', '[y:9]'), ('10-3-2', '[y:5]'), ('7/2', '[y:3]')) + p('* は ×、/ は ÷ のこと。割り算の余りは、捨てる', 'c s'),
 'zero': '<h2>いじわるな式</h2>' + '<p class="huge">1 ÷ 0</p>' + p('答えは……？', 'c m'),
 'why0': '<h2>Lean の割り算</h2>' + code('#eval 1 / 0', 'mid') + '<p class="huge r">0</p>' + p('エラーにならない', 'c m'),
 'opt': '<h2>「答えがない」を足す</h2>' + code('def eval : Expr → [y:Option] Int', 'mid') + code(DIV, 'mid') + rows(('some 7', '答えは 7'), ('none', '[r:答えがない]')),
 'run3': '<h2>もう一度</h2>' + rows(('1+2*3', '[y:7]'), ('1/0', '[y:0 では割れない]'), ('1+', '[y:読めない]')),
 'thm': '<h2>0 を足しても、変わらない</h2>' + code(ADD0, 'mid') + p('a は、[y:どんな式でもよい]', 'c m') + p('Lean: [y:通った]', 'c m'),
 'mul': '<h2>0 を掛けたら、0</h2>' + code(MUL0, 'mid') + p('これも、当たり前……？', 'c m'),
 'fail': '<h2>0 を掛けたら、0</h2>' + code(MUL0, 'mid') + p('error: unsolved goals', 'c m r') + p('「まだ、示せていない所がある」', 'c'),
 'think': '<h2>考える時間</h2>' + '<p class="huge"><i class="y">？</i> × 0</p>' + p('[y:？] に何を入れたら、0 にならない？', 'c m'),
 'why': '<h2>見つけた</h2>' + '<p class="huge"><i class="r">(1 ÷ 0)</i> × 0</p>' + rows(('1 ÷ 0', '[r:答えがない]'), ('(1 ÷ 0) × 0', '[r:やっぱり、答えがない]')),
 'fix': '<h2>条件を付ける</h2>' + code(MULOK, 'mid') + p('[y:a の答えが、n と出るなら]', 'c m') + p('Lean: [y:通った]', 'c m'),
 'sum': '<h2>まとめ</h2>' + rows(('1', '式は、[y:木]'), ('2', '計算は、[y:下から]'), ('3', '読む時は、[y:強い記号を先に固める]'), ('4', '証明は、[y:見落としを見つける]')),
 'home': '<h2>おまけの問題</h2>' + '<p class="huge">2 ^ 3 = 8</p>' + chain() + p('^ の係は、どこに入る？', 'c m'),
 'credit': '<h2>クレジット</h2>' + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん') + p('コード: lean-tprolog の docs/zundamon/calc.lean', 's') + p('立ち絵: 坂本アヒル', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト', 's') + p('台本、黒板、動画、音楽: Claude Code が生成', 's'),
}
ANIM = {}
SE = {'title': 'open', 'quiz': 'quiz', 'tree': 'ding', 'tree3': 'sparkle', 'run1': 'sparkle', 'team2': 'ding', 'minus': 'quiz', 'run2': 'sparkle', 'zero': 'huh', 'run3': 'ding', 'thm': 'open', 'fail': 'shock', 'think': 'quiz', 'why': 'sparkle', 'fix': 'ding', 'sum': 'ding', 'home': 'quiz', 'credit': 'open'}
LINE_SE = {}
if __name__ == '__main__':  # 黒板のコードが calc.lean にあり、答えが黒板のとおりになることを確かめる
    import subprocess, tempfile
    f = pathlib.Path(__file__).with_name('calc.lean'); src = f.read_text()
    bare = lambda s: re.sub(r'\[[rbyg]:([^\[\]]*)\]', r'\1', s); sq = lambda s: re.sub(r'\s+', '', bare(s))
    for c in (EXPR, EVAL, REST, DIV, ADD0, MULOK): assert sq(c) in sq(src), c
    assert set(BOARDS) == {x[1] for x in LINES}, set(BOARDS) ^ {x[1] for x in LINES}
    lean = lambda *a, **k: subprocess.run(['lean', *a], capture_output=True, text=True, timeout=100, **k)
    r = lean(str(f)); assert (r.returncode, r.stdout) == (0, ''), r.stdout
    ask = {'1+2*3': '7', '(1+2)*3': '9', '10-3-2': '5', '10-(3-2)': '9', '7/2': '3', '1/0': '0 では割れない', '(1/0)*0': '0 では割れない', '1+': '読めない'}
    got = lean('--run', str(f), input=''.join(q + '\n' for q in ask)).stdout.split('\n')[:-1]; assert got == list(ask.values()), got
    for q in ('1+2*3', '(1+2)*3', '10-3-2', '7/2'): assert f'<td>{q}</td><td><i class="y">{ask[q]}</i></td>' in BOARDS['run2'], q
    for q in ('1+2*3', '1/0', '1+'): assert f'<td>{q}</td><td><i class="y">{ask[q]}</i></td>' in BOARDS['run3'], q
    with tempfile.TemporaryDirectory() as d:
        t = pathlib.Path(d) / 'a.lean'; t.write_text(src + f'\n#eval First.{RUN1}\n#eval 1 / 0\n' + MUL0.replace('mul_zero', 'bad') + ' := by\n  simp [eval]\n'); o = lean(str(t)).stdout
    assert o.startswith('7\n0\n') and 'error: unsolved goals' in o and o.count('error') == 1, o
    print('ok', len(LINES), 'せりふ', len(BOARDS), '枚')
