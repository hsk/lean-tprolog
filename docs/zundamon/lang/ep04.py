"""第4話 電卓を、もう一度。動画は `zundamovie ep04.py`、確かめは `python3 ep04.py`。"""
import pathlib, sys; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from kit import *
OUT, BYE, CAST, ANIM, LINE_SE = 'ep04', '当たり前を、並べるのだ！', 'sprites', {}, {}
F, M3 = Mf('04-calc.mf'), Mf('03-add.mf')
def count(s, skip): return sum(1 for x in s.split('\n') if x.strip() and not re.match(skip, x.strip()))
OLD = (HERE.parent / 'calc.lean').read_text(); a, b = OLD.index('/-- 直した計算係'), OLD.index('/-- 文字を全部読めた'); OLD = count(re.search(r'(?s)inductive Expr.*?\n\n', OLD)[0] + OLD[a:b], r'--|/-')
NEW = count(F.src[:F.src.index('\n?- ')], r'-- |\?-')
LINES = lines('''
@title
z H 今日は、1話の電卓を、作り直すのだ！
m Q もう、動いてるのに？
@prev
z N その前に、前回の答え。「2と何かで、1」は、「いいえ」なのだ | その前に、前回の答え。に、と何かで、いち、は、いいえ、なのだ
m N ゼロより小さい数は、作ってないものね
@old
z N 1話の電卓は、読む係が3人と、計算する係が1人だったのだ
m S 掛け算係に丸投げしたり、かっこで、ぐるっと回ったり……
z P 今日は、あれが、驚くほど短くなるのだ
@op
z N まず、新しい記号を、1つ作るのだ。下線は、穴なのだ
m W 記号って、自分で作っていいの！？
@op2
z N 左に式、右に答え。「1足す2の答えは、3」と読むのだ
m H 図の記号って、誰かが決めた言い方なだけなのね
@num
z N 規則を書くのだ。もし、Nが整数なら。Nの答えは、N
m N 数は、そのまま答え。上が「もし」、下が「なら」ね
@add
z N 次は、足し算。Aの答えがXで、Bの答えがYで……
m N VがX足すYなら、A足すBの答えは、V！ 読めたわ！
z N 「is」は、「右を計算したもの」という意味なのだ | イズは、右を計算したもの、という意味なのだ
@muls
m N 引き算と掛け算は、記号が違うだけね
z H そうなのだ。では、動かすのだ！
@run
m W 7と、9と、5！ 全部合ってる！ 掛け算も、ちゃんと先だわ
@count
z P 1話は、OLD行。今日は、NEW行なのだ
m Q ちょっと待って。文字を読む係は、どこへ行ったの？
@where
z N lean-prologの中に、いるのだ。記号の形と強さを教えると、木にしてくれるのだ
m J ずるい……けど、便利だわ
z N 一度作れば、次の言語でも使えるのだ。だから、規則だけを書けばいいのだ
@strong
z N 記号は、日本語でもいいのだ。数字は、記号の強さ
m N 大きい方が、先に固まるのね
@jp
m H 「1 たす 2 かける 3」で、7！ 日本語の電卓だわ
@swap
z P では、この数字を、入れ替えると？
m Q え？ たす、の方が、強くなるから……
@swap9
z H 9なのだ！ 1話のぼくは、正しかったのだ！
m A/X その言語でだけね！！
z Y でも、決めているのは、この数字だけなのだ
@zero
m P じゃあ、1/0は？ 1話では、「答えがない」を作って、付けたわよね | じゃあ、いちわるゼロは？いちわでは、答えがない、を作って、付けたわよね
z N 割り算の規則に、「Yが0と違うなら」を、1つ足すだけなのだ
@zeroq
m W 「いいえ」だわ。「答えがない」は、どこにも書いてないのに
z P 使える規則がなければ、答えはない。それだけなのだ
@mul0
m P 1割る0に、0を掛けても？ | いちわるゼロに、ゼロを掛けても？
z N やっぱり、ないのだ。1話で証明に失敗した、あの式なのだ
m H 今度は、何も考えなくても、正しい方になったわ
@sum
m N 記号を作って、当たり前の規則を並べたら、電卓になった
z P もう、電卓は飽きたのだ
m J さっき、答えを間違えてた人がね
@home
z N おまけの問題なのだ。割り算の「余り」の規則を書くなら、どうなる？
m N 余りは、パーセントの記号ね。割り算の規則と、見比べてみて
@next
z P 次は、「xは3」と、名前を付けられるようにするのだ | 次は、エックスわさん、と、名前を付けられるようにするのだ
m W それは、もう、プログラミング言語じゃない！
@credit
z H 当たり前を、並べるのだ！
'''.replace('OLD', str(OLD)).replace('NEW', str(NEW)))
SWAP = F.src.replace('65 left _たす_', '@').replace('70 left _かける_', '65 left _かける_').replace('@', '70 left _たす_')
OPS = '#op 65 left _たす_\n#op 70 left _かける_'; assert OPS in F.src and '#op 5 none _⇓_' in F.src
def short(i, v):  # 表の 1 行。答えは本物
    got = lp(F.src)[i][1]; assert got == [f'V = {v}'], got; return (F.ask[i][3:].replace(' ⇓ V', ''), f'[y:{v}]')
BOARDS = {
 'title': title(4, '電卓を、もう一度'),
 'prev': h2('前回のおまけの答え') + M3.q(5, rows=3, cls='mid', want='~いいえ') + p('ゼロより小さい数は、作っていない', 'c m'),
 'old': h2('1 話の電卓') + '<div class="chain"><div>足し算係<br><i class="g">+ −</i></div><b>→</b><div>掛け算係<br><i class="g">× ÷</i></div><b>→</b><div>数の係<br><i class="g">1 2 3</i></div></div>' + '<div class="chain"><div>計算する係 eval</div></div>' + p('Lean で、4 人がかり', 'c m'),
 'op': h2('記号を作る') + code('#op 5 none [y:_]⇓[y:_]') + p('[y:_] は穴。ここに、何かが入る', 'c m') + p('5 は記号の強さ。none は、今は読めなくていい', 'c g'),
 'op2': h2('記号を作る') + big('1 + 2  [y:⇓]  3') + rows(('左', '式'), ('右', '答え')) + p('「1 + 2 の答えは、3」', 'c m'),
 'num': h2('規則その 1: 数') + F.rule('数', 'l') + p('もし N が整数なら、N の答えは、N', 'c m'),
 'add': h2('規則その 2: 足す') + F.rule('足す', y=['V']) + rows((hl('A ⇓ X'), 'A の答えは、X'), (hl('B ⇓ Y'), 'B の答えは、Y'), (hl('V is X + Y', y='V'), '[y:V] は、X + Y を計算したもの')),
 'muls': h2('引く、掛ける') + F.rule('引く', y='-') + F.rule('掛ける', y='*') + p('* は、× のこと', 'c g'),
 'run': h2('動かす') + F.q(0, want='V = 7') + F.q(1, want='V = 9') + F.q(2, want='V = 5'),
 'count': h2('長さを比べる') + rows(('1 話（Lean）', f'[r:{OLD} 行]'), ('今日（規則）', f'[y:{NEW} 行]')) + p('式の形、読む係、計算する係の行数', 'c') + p('（動かす部分と、証明は、数えていない）', 'c g'),
 'where': h2('読む係は、どこへ？') + side(code('1 + 2 * 3'), '<p class="m y">→</p>', tree(('+', 1, ('*', 2, 3)), 400, 330)) + p('記号の[y:形と強さ]から、木にしてくれる', 'c m') + code('#use prolog') + p('+ や * の強さは、この 1 行で読み込んでいる', 'c g'),
 'strong': h2('日本語の記号') + code(hl(OPS, y=['65', '70'])) + F.rule('たす') + p('[y:数字が大きい]ほど、先に固まる', 'c m'),
 'jp': h2('日本語の電卓') + F.q(5, want='V = 7') + big('7', 'y'),
 'swap': h2('数字を入れ替える') + code('#op [r:70] left _たす_\n#op [r:65] left _かける_') + F.new('1 たす 2 かける 3 ⇓ V', src=re.sub(r'(?m)^\?-.*\n?', '', SWAP) + '\n', want=...),
 'swap9': h2('数字を入れ替える') + code('#op [r:70] left _たす_\n#op [r:65] left _かける_') + F.new('1 たす 2 かける 3 ⇓ V', src=re.sub(r'(?m)^\?-.*\n?', '', SWAP) + '\n', want='V = 9') + p('順番を決めているのは、[r:この数字だけ]', 'c m'),
 'zero': h2('割り算') + F.rule('割る', 's', y='Y != 0') + p('[y:0 と違うなら]、を足すだけ', 'c m'),
 'zeroq': h2('0 で割る') + F.q(3, want='~いいえ', cls='mid') + p('使える規則がない ＝ 答えがない', 'c m y'),
 'mul0': h2('1 話の、あの式') + F.q(4, want='~いいえ', cls='mid'),
 'sum': h2('まとめ') + rows(('1', '[y:#op] で、記号を作る'), ('2', '当たり前の[y:規則]を並べる'), ('3', '規則がなければ、[y:答えもない]')),
 'home': h2('おまけの問題') + code('7 % 3 ⇓ 1') + F.rule('割る', 's') + p('「余り」の規則を、書いてみよう', 'c m'),
 'next': h2('次の話') + big('let x be 3 in') + big('x * x + 1', 'y'),
 'credit': credit('04-calc.mf'),
}
CSS += '.chain{display:flex;align-items:center;justify-content:center;gap:16px}.chain div{border:5px solid #5c8073;border-radius:18px;padding:14px 24px;text-align:center;font-size:40px}.chain b{font-size:56px;color:#ffe066}'
SE = SE0 | {'op': 'ding', 'run': 'sparkle', 'count': 'ding', 'jp': 'sparkle', 'swap': 'quiz', 'swap9': 'shock', 'zero': 'huh', 'zeroq': 'ding', 'mul0': 'ding'}
if __name__ == '__main__': main(globals()); print('1 話', OLD, '行、今日', NEW, '行')
