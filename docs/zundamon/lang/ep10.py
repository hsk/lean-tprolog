"""第10話 lean-prolog の中をのぞく。動画は `zundamovie ep10.py`、確かめは `python3 ep10.py`。"""
import pathlib, sys; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from kit import *
OUT, BYE, CAST, ANIM, LINE_SE = 'ep10', '次は、きみの言語なのだ！', 'sprites', {}, {}
F, M9 = Mf('10-inside.mf'), Mf('09-type.mf')
TL, SL = ((ROOT / 'lean-prolog/Prolog' / f).read_text() for f in ('Term.lean', 'Solve.lean'))
PROOF = (ROOT / 'lean-prolog/PrologProofs/Sound.lean').read_text()
NT = TL.rstrip('\n').count('\n') + 1
def real(src, *ls):  # 本物のソースにある行だけを出す
    for s in ls: assert s.strip() in src, s
    return '\n'.join(ls)
LINES = lines('''
@title
z H 最終回は、lean-prologの中を、のぞくのだ！
m S 言語を作る言語の中身……。今度こそ、難しいんでしょう？
z P 中にあるのは、木と、場合分けだけなのだ
@prev
z N まず、前回の答えなのだ。「整数を渡すと、何かが返る関数」を、渡すのだ
m N その「何か」が、そのまま、答えの型になるのね
@expr
z N 1話を、思い出すのだ。電卓の式は、木だったのだ
m N 数か、足す、引く、掛ける、割る、ね
@term
z N lean-prologの中身も、木なのだ。種類は、たった2つ
m N 変数か、札と子どもの付いた、節。……1話より、少ないじゃない！ | 変数か、ふだと子どもの付いた、ふし。いちわより、少ないじゃない！
@tree
z N もちも、足し算も、全部この形なのだ
m W 角かっこの中身は、木の子どもだったのね！
@unify
z N 一番大事な仕事は、「重ねる」なのだ。2つの木を、同じにする
m Q 変数の所に、何を入れたら、同じになるか？
@unify2
z N そうなのだ。fのXにa、Yにbを入れれば、ぴったりなのだ | そうなのだ。エフのエックスにエー、ワイにビーを入れれば、ぴったりなのだ
m N でも、札が違えば、何を入れても、重ならないわね | でも、ふだが違えば、何を入れても、重ならないわね
@cases
z N 場合分けは、3つだけ。変数なら、入れる。札が同じなら、子ども同士を重ねる | 場合分けは、みっつだけ。変数なら、入れる。ふだが同じなら、子ども同士を重ねる
m H 札が違えば、失敗。それだけ！ | ふだが違えば、失敗。それだけ！
@src
z P これが、本物のLeanのコードなのだ
m W 本当に、その通りに書いてあるわ。1話と同じ、縦棒の場合分けね
@occ
m P じゃあ、これは？ Xと、sのX | じゃあ、これは？エックスと、エスのエックス
z N Xに、sのXを入れると、その中にまたXがあって、終わらないのだ | エックスに、エスのエックスを入れると、そのなかにまたエックスがあって、終わらないのだ
@occ2
z P だから、1行で、断っているのだ。中に自分がいたら、失敗
m W 前回、自分に自分を渡す関数を、断ったのも……
z H この1行なのだ！
@machine
m N 重ねるのは分かったわ。じゃあ、答えは、どうやって探すの？
z N やることの一覧を、1枚持つだけなのだ
@steps
z N 先頭を取る。規則の下と、重ねる。重なったら、上を、一覧に足す
m N 「もし」の所を、新しい仕事にするのね
z N 一覧が空になったら、答えなのだ！
@trace
z N 本当に動いている所を、見せるのだ。「1と何かで、2」
m N 1回目で、sが1つずつはがれて、2回目で、ゼロの規則に重なった！ | いっかい目で、エスがひとつずつはがれて、にかい目で、ゼロの規則に重なった！
m W これで、引き算になってたのね
@mark
m Q もし、重なる規則が、2つあったら？
z N しおりを、はさむのだ。だめだったら、しおりまで戻って、次を試すのだ
m H もちの謎の「1つ戻る」は、それだったのね！
@size
z P 木と、重ねる所は、全部でSIZE行なのだ
m X 言語を作る言語の、心臓が、それだけ！？
@proof
z N しかも、証明が付いているのだ。「出した答えは、規則から、必ず導ける」
m N つまり、うその答えは、出さない。……1話の、証明ね！
z N 否定や、途中で規則を書き換える時のことは、まだ証明していないのだ。そこも、ちゃんと書いてあるのだ
@all
m N 電卓、もち、足し算。変数、if、関数、再帰。そして、型
z N 全部、木と、規則だったのだ
@loop
m W Leanで、lean-prologを作って。その上で、自分の言語を作ったのね
z P ぼくは、もう、言語の神様なのだ！
m A/X 1話で、1+2×3を、9って言ってたでしょ！ | いちわで、いち足すに掛けるさんを、きゅうって言ってたでしょ！
z Y ……神様にも、始まりは、あるのだ | 神様にも、はじまりは、あるのだ
@yours
z N 最後の、おまけの問題なのだ。きみの言語には、何を足す？
m H 文字？ リスト？ 繰り返し？ 規則を書けば、動くわよ
z N もっと大きい言語が見たい人は、番外編の、DOTへ行くのだ | もっと大きい言語が見たい人は、ばんがいへんの、ドットへ行くのだ
@bye
m H ここまで見てくれて、ありがとう！
z H 次は、きみの言語なのだ！
@credit
z H 書いたら、聞くのだ！
'''.replace('SIZE', str(NT)))
UNI = real(TL, '  match s, t with', '  | .var x, u => bind x u', '  | u, .var x => bind x u', "  | .node _ l as, .node _ l' bs =>", "    if l = l' ∧ as.length = bs.length") + '\n    then unifyList fuel (as.zip bs ++ eqs)\n    else .fail'
assert sq(UNI.split('\n', 5)[4] + UNI.split('\n', 5)[5]) in sq(TL)
OCC = real(TL, 'if u.occurs x then .fail')
TR = lp(F.src, '-t')[4][1]; assert TR == ['| s[z] と G0 で s[s[z]]', '| z と G2 で s[z]', 'X = s[z]'], TR
TERM = real(TL, 'inductive Term where', '  | var (n : Nat)') + '\n  | node [g:(sp : Option Span)] (label : Label)\n         (args : List Term)'
assert sq('| node (sp : Option Span) (label : Label) (args : List Term)') in sq(TL)
real(PROOF, 'theorem solve_sound (P : Program)', '/-- データベースを書き換えずに出た答えは、節と組み込みから導ける。 -/', 'Derives P q := by')
BOARDS = {
 'title': title(10, 'lean-prolog の<br>中をのぞく'),
 'prev': h2('前回のおまけの答え') + M9.q(7, want='T = (整数 → G9) → G9', y='G9') + p('[y:G9] は、まだ決まっていない型', 'c m'),
 'expr': h2('1 話の木') + code('inductive Expr where\n  | num (n : Int)\n  | add (a b : Expr)\n  | sub (a b : Expr)\n  | mul (a b : Expr)\n  | div (a b : Expr)'),
 'term': h2('lean-prolog の木') + code(TERM) + rows(('var', '[y:変数]'), ('node', '[y:札]（label）と、[y:子ども]（args）')) + p('sp は、エラーの時に使う、場所のメモ', 'c g'),
 'tree': h2('全部、この形') + side(p('もち«ずんだ»') + ntree(('もち', 'ずんだ'), 300, 260), p('s«z» と X で s«s«z»»') + ntree(('_と_で_', ('s', 'z'), 'X', ('s', ('s', 'z'))), 560, 360, hot=('1',))) + p('« » の中が、木の子ども', 'c m'),
 'unify': h2('重ねる') + F.q(0, want=...) + side(ntree(('s', 'X'), 240, 250, hot=('0',)), '<p class="m y">＝</p>', ntree(('s', 'z'), 240, 250)),
 'unify2': h2('重ねる') + F.q(1, want='X = a, Y = b', cls='mid') + F.q(2, want='~いいえ', rows=1, cls='mid') + side(ntree(('f', 'X', 'b'), 320, 200, hot=('0',)), '<p class="m y">＝</p>', ntree(('f', 'a', 'Y'), 320, 200, hot=('1',))),
 'cases': h2('重ねる時の、場合分け') + rows(('変数と、何か', '変数に、[y:入れる]'), ('札が同じ', '[y:子ども同士]を、重ねる'), ('札が違う', '[r:失敗]')) + p('「単一化」という名前が付いている', 'c g'),
 'src': h2('本物のコード') + code(UNI, 'mid') + rows(('bind x u', '変数 x に、u を入れる'), ('.fail', '失敗')),
 'occ': h2('意地悪な問題') + F.q(3, want=...) + p('s«s«s«s« …… »»»»', 'c m r'),
 'occ2': h2('1 行で断る') + F.q(3, want='~いいえ', rows=1) + code(OCC) + p('u の中に x がいたら、失敗', 'c m') + p('x $ x の型を断ったのも、これ', 'c m y'),
 'machine': h2('答えの探し方') + side(memo('答え[Z, M, T]', name='やることの一覧', hot=0)) + p('はじめは、聞かれたことが 1 つ', 'c m'),
 'steps': h2('くり返すこと') + rows(('1', '一覧の先頭を、取る'), ('2', '規則の[r:下]と、重ねる'), ('3', '規則の[b:上]を、一覧に足す')) + p('一覧が[y:空]になったら、答え', 'c m'),
 'trace': h2('動いている所') + code('?- s«z» と X で s«s«z»»', 'ask') + code(esc('\n'.join(TR))) + F.lines('z と N') + F.rule('1つ増やす', 's') + p('G0、G2 は、「まだ決まっていない」の番号', 'c g'),
 'mark': h2('しおり') + rows(('ずんだ', '[r:×] だめなら'), ('あんこ', '[r:×] しおりに戻って'), ('きなこ', '[y:○] 次を試す')) + p('まだ試していない規則を、覚えておく', 'c m'),
 'size': h2('Prolog/Term.lean') + big(f'{NT} 行', 'y') + p('木、変数に入れる、重ねる', 'c m') + p('（探す機械は別のファイル。読む係は lean-mixfix）', 'c g'),
 'proof': h2('証明: solve_sound') + code('/-- データベースを書き換えずに出た答えは、\n    節と組み込みから導ける。 -/', 'mid') + rows(('[y:証明した]', '出した答えは、規則から導ける'), ('[r:まだ]', '否定や、規則の書き換えなど'), ('[r:言えない]', '答えがあれば、必ず見つかる')),
 'all': h2('10 話で作ったもの') + '<div class="tight">' + rows(('1', '電卓', '式は、木'), ('2、3', 'もち、足し算', '書いて、聞く'), ('4、5', '電卓、変数', '規則と、メモ'), ('6', 'if', '規則を、選ぶ'), ('7、8', '関数、再帰', 'メモ付きの包み'), ('9', '型', '計算と、そっくり'), ('10', '中身', '[y:やっぱり、木と規則]')) + '</div>',
 'loop': h2('積み重ね') + '<div class="stackup"><div class="y">きみの言語</div><div>lean-prolog</div><div>Lean</div></div>' + p('どの段も、[y:木と規則]', 'c m'),
 'yours': h2('最後のおまけ') + big('何を足す？', 'y') + rows(('文字、リスト、くり返し ……', '規則を書けば、動く'), ('番外編: DOT', 'Scala 3 の核を動かす')),
 'bye': '<h1>ありがとう<br>ございました</h1>' + p('次は、きみの言語', 'c m'),
 'credit': credit('10-inside.mf'),
}
CSS += '.tight td{padding:7px 14px;font-size:34px}.tight table{width:100%}.stackup{align-self:center;text-align:center;font-size:52px}.stackup div{border:5px solid #5c8073;border-radius:14px;padding:12px 90px;margin:10px 0}.stackup .y{border-color:#ffe066}'
SE = SE0 | {'term': 'ding', 'tree': 'pop', 'unify': 'quiz', 'unify2': 'ding', 'src': 'pop', 'occ': 'quiz', 'occ2': 'sparkle', 'trace': 'ding', 'mark': 'pop', 'size': 'shock', 'proof': 'sparkle', 'all': 'ding', 'yours': 'quiz', 'bye': 'sparkle'}
del SE['sum'], SE['home']
if __name__ == '__main__': main(globals())
