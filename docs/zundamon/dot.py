"""番外編: DOT（Scala 3 の核）を動かす。動画は `zundamovie dot.py`、黒板のコードと答えの確かめは `python3 dot.py`。"""
import pathlib, sys
MOVIE = pathlib.Path.home() / 'Documents/cs-history/movie'
if str(MOVIE) not in sys.path: sys.path.insert(0, str(MOVIE))
from board import *
OUT, BYE = 'dot', '隠した型は、守られるのだ！'
Z, M = 'z', 'm'
def rows(*rs): return '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in r) + '</tr>' for r in rs) + '</table>'
# (話す人, 黒板, 自分の顔, 相手の顔, 字幕, 読み（字幕と違う時）)
LINES = [
 (Z, 'title', 'happy', 'normal', '今日は、DOTを動かすのだ！\nScala 3の核になっている、小さな計算なのだ', '今日は、ドットを動かすのだ！スカラスリーのかくになっている、小さな計算なのだ'),
 (M, 'title', 'normal', 'normal', 'ドット？ 点のこと？', 'ドット？てんのこと？'),
 (Z, 'name', 'normal', 'normal', '依存オブジェクト型、の頭文字なのだ', 'いぞんオブジェクトがた、の頭文字なのだ'),
 (M, 'name', 'sad', 'normal', '名前だけで、帰りたくなったわ'),
 (Z, 'name', 'happy', 'normal', '要点は、1つだけなのだ。\nオブジェクトが、値だけでなく、型も持つのだ', '要点は、ひとつだけなのだ。オブジェクトが、あたいだけでなく、かたも持つのだ'),
 (M, 'box', 'normal', 'normal', '数や関数を持つのは、分かるけど。\n型を持つって、どういうこと？', '数や関数を持つのは、分かるけど。かたを持つって、どういうこと？'),
 (Z, 'box', 'normal', 'normal', '箱の中に、ゼロと、1足す関数と、\n「Rep」という型が、並んで入っているのだ', '箱の中に、ゼロと、いち足す関数と、レップというかたが、並んで入っているのだ'),
 (Z, 'path', 'normal', 'normal', 'それを「x.Rep」と書いて、取り出すのだ。\n「xの中の、型Rep」なのだ', 'それを、エックス、ドット、レップと書いて、取り出すのだ。エックスの中の、かた、レップなのだ'),
 (M, 'path', 'wow', 'happy', '箱が変われば、型も変わる。\n型が、値の名前で決まるのね！', '箱が変われば、かたも変わる。かたが、あたいの名前で決まるのね！'),
 (Z, 'path', 'happy', 'happy', 'だから「依存」なのだ', 'だから、いぞん、なのだ'),
 (Z, 'counter', 'normal', 'normal', '例は、カウンターなのだ。\nゼロと、1足すのと、数を読むのがあるのだ', '例は、カウンターなのだ。ゼロと、いち足すのと、数を読むのがあるのだ'),
 (M, 'counter', 'normal', 'normal', 'あら。「type Rep」の所、\n中身が書いてないわよ', 'あら。タイプレップのところ、中身が書いてないわよ'),
 (Z, 'counter', 'happy', 'normal', 'わざと、隠しているのだ。\n使う側には「何かの型」としか、教えないのだ', 'わざと、隠しているのだ。使うがわには、何かのかた、としか、教えないのだ'),
 (M, 'client', 'normal', 'normal', '使う側は、ゼロから始めて、\n2回足して、読む。答えは2ね', '使うがわは、ゼロから始めて、にかい足して、読む。答えは、に、ね'),
 (Z, 'impl', 'normal', 'normal', '中身は、2通り作ったのだ。Repが、ただの整数のものと、\n整数を入れたオブジェクトのもの', '中身は、ふたとおり作ったのだ。レップが、ただのせいすうのものと、せいすうを入れたオブジェクトのもの'),
 (M, 'impl', 'normal', 'normal', '中身を替えたら、\n使う側も、書き直すのよね？', '中身を替えたら、使うがわも、書き直すのよね？'),
 (Z, 'run', 'happy', 'normal', '1文字も、変えないのだ。動かすのだ！', 'いちもじも、変えないのだ。動かすのだ！'),
 (M, 'run', 'wow', 'happy', 'どっちも2！\n中身を知らないから、差し替えても平気なのね', 'どっちも、に！中身を知らないから、差し替えても平気なのね'),
 (Z, 'quiz', 'normal', 'normal', 'ここで、問題なのだ。中身のRepは、整数。\nでは、使う側が、整数の3を渡したら？', 'ここで、問題なのだ。中身のレップは、せいすう。では、使うがわが、せいすうのさんを渡したら？'),
 (M, 'quiz', 'happy', 'normal', '整数の所に、整数でしょ？\n通るに決まってるわ', 'せいすうのところに、せいすうでしょ？通るに決まってるわ'),
 (Z, 'no', 'happy', 'sad', '答えは、「いいえ」なのだ！', '答えは、いいえ、なのだ！'),
 (M, 'no', 'wow', 'normal', 'なんでよ！ 中身は、整数なのに！', 'なんでよ！中身は、せいすうなのに！'),
 (Z, 'no', 'normal', 'normal', '使う側に見えるのは「type Rep」だけなのだ。\n整数かどうか分からないから、断るのだ', '使うがわに見えるのは、タイプレップだけなのだ。せいすうかどうか分からないから、断るのだ'),
 (M, 'open', 'normal', 'normal', 'じゃあ、「Repは整数」と、\n見せておいたら？', 'じゃあ、レップはせいすう、と、見せておいたら？'),
 (Z, 'open', 'happy', 'happy', '同じ式が、通るのだ。\n隠せば守られて、見せれば使えるのだ', '同じ式が、通るのだ。隠せば守られて、見せれば使えるのだ'),
 (Z, 'bounds', 'normal', 'normal', '仕組みは、下限と上限なのだ。\n型のメンバーは、「この間のどれか」と書くのだ', '仕組みは、かげんと、じょうげんなのだ。かたのメンバーは、このあいだのどれか、と書くのだ'),
 (M, 'bounds', 'normal', 'normal', '隠した型は、いちばん下から、いちばん上まで。\nつまり、何も分からないのね', '隠したかたは、いちばん下から、いちばん上まで。つまり、何も分からないのね'),
 (Z, 'rule', 'normal', 'normal', '規則の図だと、こうなのだ。xのAの下限がSなら、\nSは、x.Aとして使ってよい', '規則の図だと、こうなのだ。エックスのエーの、かげんがエスなら、エスは、エックスドットエーとして使ってよい'),
 (M, 'rule', 'happy', 'happy', '隠したRepの下限は、Nothing。\n整数はそれより上だから、断られたんだわ！', '隠したレップのかげんは、ナッシング。せいすうはそれより上だから、断られたんだわ！'),
 (M, 'trans', 'normal', 'normal', 'この図をそのまま打ち込めば、\n検査が動くの？'),
 (Z, 'trans', 'sad', 'normal', 'それが、止まらなくなるのだ。\n犯人は、この推移律なのだ', 'それが、止まらなくなるのだ。犯人は、この、すいいりつなのだ'),
 (M, 'trans', 'wow', 'normal', '間に挟むTを、自分で思いつかないといけない。\n候補は、無限にあるわ', 'あいだに挟むティーを、自分で思いつかないといけない。候補は、無限にあるわ'),
 (Z, 'two', 'normal', 'normal', 'だから、動かすための規則を、別に書いたのだ。\n間のTを、変数の型からたどって見つけるのだ', 'だから、動かすための規則を、別に書いたのだ。あいだのティーを、変数のかたからたどって見つけるのだ'),
 (M, 'two', 'normal', 'normal', '待って。別の規則にしたら、\nもう、論文のDOTじゃないでしょ？', '待って。別の規則にしたら、もう、論文のドットじゃないでしょ？'),
 (Z, 'proof', 'happy', 'normal', 'いい質問なのだ。だから、証明したのだ。\n「動かす規則で通れば、論文の規則でも型が付く」', 'いい質問なのだ。だから、証明したのだ。動かす規則で通れば、論文の規則でも、かたが付く'),
 (M, 'proof', 'normal', 'normal', '逆は？ 論文で型が付くものは、\n全部、見つかるの？', '逆は？論文で、かたが付くものは、全部、見つかるの？'),
 (Z, 'proof', 'sad', 'normal', '……見つからないことも、あるのだ', '見つからないことも、あるのだ'),
 (M, 'proof', 'happy', 'sad', '急に小声になったわね。\nでも、通したものは、信じていいのね', '急に小声になったわね。でも、通したものは、信じていいのね'),
 (Z, 'bad', 'normal', 'normal', '最後に、DOTのこわい所なのだ。\n下限と上限が、逆さまの型があったら？', '最後に、ドットのこわいところなのだ。かげんと、じょうげんが、逆さまのかたがあったら？'),
 (Z, 'bad2', 'normal', 'normal', '全部の型は、x.Aの下。x.Aは、空っぽの型の下。\nさっきの推移律で、つながってしまうのだ', '全部のかたは、エックスドットエーのした。エックスドットエーは、からっぽのかたのした。さっきのすいいりつで、つながってしまうのだ'),
 (M, 'bad2', 'wow', 'sad', 'どの型も、どの型の代わりにもなる！？\n型検査の意味が、なくなるわ！', 'どのかたも、どのかたの代わりにもなる？かた検査の意味が、なくなるわ！'),
 (Z, 'safe', 'normal', 'normal', 'そういう箱は、実際には作れないから、大丈夫なのだ。\nでも、安全性の証明は、これで難しくなるのだ', 'そういう箱は、実際には作れないから、大丈夫なのだ。でも、安全性の証明は、これで難しくなるのだ'),
 (M, 'safe', 'normal', 'normal', 'その証明も、したの？'),
 (Z, 'safe', 'normal', 'normal', 'それは、していないのだ。\n論文に、Coqの証明があるのだ', 'それは、していないのだ。論文に、コックの証明があるのだ'),
 (M, 'sum', 'happy', 'happy', '箱は、型も持てる。隠すと、守られる。\n動かす規則と論文は、証明でつなぐ', '箱は、かたも持てる。隠すと、守られる。動かす規則と論文は、証明でつなぐ'),
 (Z, 'sum', 'happy', 'happy', '図を書いたら、動いて、証明もできる。\nこれが、楽しいのだ！'),
 (M, 'home', 'normal', 'normal', '3つ目の中身を作っても、\n使う側は、そのままかしら', 'みっつめの中身を作っても、使うがわは、そのままかしら'),
 (Z, 'home', 'happy', 'happy', 'それが、宿題なのだ！\n自分で作って、動かしてみるのだ'),
 (Z, 'credit', 'happy', 'happy', '隠した型は、守られるのだ！', '隠したかたは、守られるのだ！'),
]
COUNTER = '{ c =>\n  [y:type Rep]\n  val zero: c.Rep\n  def inc(p: c.Rep): c.Rep\n  def get(q: c.Rep): Int }'
CLIENT = '(m: Counter) =>\n  m.get(m.inc(m.inc(m.zero)))'
I1 = '[y:type Rep = Int]\nval zero: i.Rep = 0\ndef inc(p: i.Rep): i.Rep = p + 1\ndef get(q: i.Rep): Int = q'
I2 = '[y:type Rep = { val n: Int }]\nval zero: i.Rep = new { r => val n: Int = 0 }\ndef inc(p: i.Rep): i.Rep =\n  new { r => val n: Int = p.n + 1 }\ndef get(q: i.Rep): Int = q.n'
BADUSE = '(m: Counter) => m.get(3)'
OPENUSE = '(m: Open) => m.get(3)'
OPEN = '{ c =>\n  [y:type Rep = Int]\n  def get(q: c.Rep): Int }'
THM = 'checkOk :: D : G |= E ⇐ T\n        -> G ⊩ E ∈ T'
CSS = 'td{white-space:nowrap}pre.xs{font-size:27px}pre.mid{font-size:31px}.rule{font-size:54px}.rule.sub{font-size:42px}'
BOARDS = {
 'title': '<h1>オブジェクトが、<br>型を持つ？</h1>' + p('番外編: DOT を動かす', 'c m') + p('lean-tprolog', 'c g'),
 'name': '<h2>DOT</h2>' + rows(('[y:D]ependent', '依存'), ('[y:O]bject', 'オブジェクト'), ('[y:T]ypes', '型')) + p('Scala 3 の核になる計算', 'c'),
 'box': '<h2>箱（オブジェクト）の中身</h2>' + rows(('[b:値]', 'zero', '0'), ('[b:関数]', 'inc', '1 足す'), ('[y:型]', '[y:Rep]', '[y:Int]')) + p('[y:型]も、メンバーの 1 つ', 'c m'),
 'path': '<h2>箱の中の型を、取り出す</h2>' + code('[b:x].[y:Rep]', 'xl').replace('<pre class="xl">', '<pre class="xl" style="align-self:center">') + p('[b:x] の中の、[y:型 Rep]', 'c m') + p('[b:x] が変われば、型も変わる', 'c m'),
 'counter': '<h2>カウンターの約束</h2>' + code(COUNTER) + p('[y:Rep] が何かは、書いていない', 'c m'),
 'client': '<h2>使う側</h2>' + code(CLIENT) + p('ゼロ → 1 足す → 1 足す → 読む', 'c m') + p('[y:Rep] が何かは、知らない', 'c'),
 'impl': '<h2>中身を、2 通り</h2>' + p('実装 1: ただの整数') + code(I1, 'xs') + p('実装 2: 整数を入れたオブジェクト') + code(I2, 'xs'),
 'run': '<h2>動かす</h2>' + code(CLIENT, 'mid') + '<table>' + ''.join(f'<tr><td>{a}</td><td>{b}</td><td class="y" style="font-size:56px">2</td></tr>' for a, b in (('実装 1', 'Rep = Int'), ('実装 2', 'Rep = { val n: Int }'))) + '</table>' + p('使う側は、[y:1 文字も変えていない]', 'c m'),
 'quiz': '<h2>問題</h2>' + p('実装 1 の Rep は [y:Int]', 'c m') + code(BADUSE) + p('使う側が 3 を渡す。[y:型は付く？]', 'c m'),
 'no': '<h2>答え</h2>' + code(BADUSE) + p('[r:いいえ]', 'c q') + rows(('中身', 'type Rep = Int'), ('使う側に見えるもの', '[y:type Rep]')),
 'open': '<h2>隠さなければ</h2>' + code('Open = ' + OPEN, 'mid') + code(OPENUSE, 'mid') + p('[y:型が付く]', 'c m') + rows(('[b:隠す]', '守られる'), ('[y:見せる]', '使える')),
 'bounds': '<h2>型のメンバー ＝ 下限と上限</h2>' + rows(('', '[b:下限]', '[r:上限]'), ('type Rep', '[b:Nothing]', '[r:Any]'), ('type Rep = Int', '[b:Int]', '[r:Int]')) + p('Nothing: いちばん下の型（値がない）', 's') + p('Any: いちばん上の型（何でも入る）', 's'),
 'rule': rule(['G ⊢ x : { type A >: [b:S] <: U }'], 'G ⊢ [b:S] <: [r:x.A]', cls='sub') + p('上が言えたら、下が言える', 'c') + p('<: は「代わりに使ってよい」', 'c') + rows(('隠した Rep の下限', '[b:Nothing]'), ('Int <: Nothing ？', '[r:いいえ]')),
 'trans': '<h2>推移律</h2>' + rule(['S <: [y:T]', '[y:T] <: U'], 'S <: U') + p('下には、[y:T] が出てこない', 'c m') + p('下から上へ調べると、[y:T] を思いつく必要がある', 'c'),
 'two': '<h2>規則を、2 組書く</h2>' + rows(('', '論文の規則', '動かす規則'), ('推移律', '[r:ある]', '[y:ない]'), ('間の型', '自分で思いつく', '変数からたどる'), ('そのまま探すと', '[r:止まらない]', '[y:例は全部止まる]')),
 'proof': '<h2>2 組を、証明でつなぐ</h2>' + code(THM) + rows(('動かす規則 → 論文の規則', '[y:証明した]'), ('論文の規則 → 動かす規則', '[r:成り立たない]')) + p('通したものは正しい。見逃しはある', 'c'),
 'bad': '<h2>逆さまの型</h2>' + code('{ type A >: [b:Any] <: [r:Nothing] }') + rows(('[b:下限]', 'Any（いちばん上）'), ('[r:上限]', 'Nothing（いちばん下）')) + p('こんな x があったら……？', 'c m'),
 'bad2': '<h2>つながってしまう</h2>' + code('S <: [b:Any] <: [y:x.A] <: [r:Nothing] <: T', 'mid') + p('どんな S も、どんな T の代わりになる', 'c m') + p('（関数を、整数として使えてしまう）', 'c g s') + p('これも、定理として証明した: badBounds', 'c s'),
 'safe': '<h2>どこまで、確かか</h2>' + rows(('動かす規則 → 論文の規則', '[y:証明した]'), ('逆さまの型で何でも通る', '[y:証明した]'), ('DOT の型の安全性', '[r:していない]')) + p('安全性は、論文に Coq の証明がある', 'c') + p('安全性: 型が付けば、変な所で止まらない', 'c g s'),
 'sum': '<h2>まとめ</h2>' + rows(('1', 'オブジェクトは、[y:型も持てる]'), ('2', '隠した型は、[y:守られる]'), ('3', '動かす規則と論文を、[y:証明でつなぐ]')),
 'home': '<h2>宿題: 実装 3</h2>' + code('type Rep = [y:？？？]\nval zero: i.Rep = [y:？？？]\ndef inc(p: i.Rep): i.Rep = [y:？？？]\ndef get(q: i.Rep): Int = [y:？？？]', 'mid') + code('lake env lean examples/dot.lean', 'sm ask') + p('何も出なければ、合格', 'c'),
 'credit': '<h2>クレジット</h2>' + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん') + p('もとの論文: Amin, Grütter, Odersky, Rompf, Stucki, The Essence of Dependent Object Types（2016）', 's') + p('コード: lean-tprolog の examples/dot.mf と dot.lean', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト（二次創作）', 's') + p('台本、絵、動画、音楽: Claude Code が生成', 's'),
}
ANIM = {}
SE = {'title': 'open', 'box': 'huh', 'path': 'ding', 'counter': 'pop', 'run': 'sparkle', 'quiz': 'quiz', 'no': 'shock', 'open': 'ding', 'rule': 'ding', 'trans': 'huh', 'proof': 'sparkle', 'bad': 'huh', 'bad2': 'shock', 'sum': 'ding', 'home': 'quiz', 'credit': 'open'}
LINE_SE = {}
if __name__ == '__main__':  # 黒板のコードが例のファイルにあり、答えが黒板のとおりになることを確かめる
    import subprocess
    U = pathlib.Path(__file__).resolve().parents[2] / 'lean-union-dependent'; lean, mf = ((U / 'examples' / f).read_text() for f in ('dot.lean', 'dot.mf'))
    sq = lambda s: re.sub(r'\s+', '', re.sub(r'\[[rbyg]:([^\[\]]*)\]', r'\1', s))
    for c in (COUNTER, CLIENT, I1, I2, BADUSE, OPENUSE, OPEN, '{ type A >: Any <: Nothing }'): assert sq(c) in sq(lean), c
    assert sq(THM) in sq(mf) and set(BOARDS) == {l[1] for l in LINES}
    r = subprocess.run(['lake', 'env', 'lean', 'examples/dot.lean'], cwd=U, capture_output=True, text=True, timeout=200); assert (r.returncode, r.stdout) == (0, ''), r.stdout
    o = subprocess.run(['lake', 'exe', 'ludep', 'examples/dot.mf'], cwd=U, capture_output=True, text=True, timeout=200).stdout
    qs = [q.split('\n', 1)[1] for q in o.split('\n?- ')[1:]]; got = [(set(re.findall(r'^  V = ([^,]*),', q, re.M)), 'いいえ' in q) for q in qs]; print(got)
    assert got == [({'lit[3]'}, False), ({'lit[2]'}, False), ({'lit[2]'}, False), (set(), True), (set(), False), (set(), True)]
    for n in ('checkOk', 'badBounds'): assert f'証明できた（核が確かめた）: {n} ' in o
    print('ok', len(LINES), 'せりふ')
