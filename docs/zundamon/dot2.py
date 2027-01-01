"""番外編 2: DOT の規則を全部読む。動画は `zundamovie dot2.py`、確かめは `python3 dot2.py`。
規則の図は examples/dot2.mf から読んで描く。黒板に出ていない規則があると失敗する。"""
import html, pathlib, sys
MOVIE = pathlib.Path.home() / 'Documents/cs-history/movie'
if str(MOVIE) not in sys.path: sys.path.insert(0, str(MOVIE))
from board import *
OUT, BYE = 'dot2', '規則は、1つずつ読めば、怖くないのだ！'
Z, M = 'z', 'm'; N, H, W, S = 'normal', 'happy', 'wow', 'sad'
X, C, A, J, D, P, Y = 'shock', 'cry', 'angry', 'jito', 'down', 'smug', 'shy'  # 立ち絵だけにある顔
CAST = 'sprites'
U = pathlib.Path(__file__).resolve().parents[2] / 'lean-union-dependent'
SRC = (U / 'examples/dot2.mf').read_text()

# ---- 規則を読む: 名前 → (前提, 結論)
RULES, USED = {}, set()
for m in re.finditer(r'((?:^(?!-).+\n)*)^-{4,} (\w+)\n(.+)\n', SRC, re.M):
    RULES[m[2]] = ([x for l in m[1].splitlines() for x in re.split(r' {3,}', l.strip()) if x], m[3])
def paint(s, col):
    s = html.escape(s, quote=False)
    for c, ws in col.items():
        for w in ws.split(): s = re.sub(rf'(?<![\w<>/"]){re.escape(w)}(?![\w"])', f'<i class="{c}">{w}</i>', s)
    return s
def R(name, **col):  # 規則 1 つの図。y='T' のように、色を付ける変数を書く
    USED.add(name); ups, dn = RULES[name]
    up = ''.join(f'<span>{paint(u, col)}</span>' for u in ups) or '&nbsp;'
    return f'<div class="ru"><div class="nm">{name}</div><div class="up">{up}</div><div class="bar"></div><div class="dn">{paint(dn, col)}</div></div>'
def grid(size, cols, *rs): return f'<div class="grid" style="font-size:{size}px;grid-template-columns:repeat({cols},auto)">' + ''.join(rs) + '</div>'
def seen(s): USED.update(s.split()); return ''
def rows(*rs): return '<table>' + ''.join('<tr>' + ''.join(f'<td>{mark(c)}</td>' for c in r) + '</tr>' for r in rs) + '</table>'
h2 = lambda s: f'<h2>{mark(s)}</h2>'
CSS = '''td{white-space:nowrap}h2{font-size:44px}.board{gap:16px}table{font-size:34px}td{padding:10px 14px}
.grid{display:grid;gap:20px 34px;justify-content:center;align-items:end;justify-items:center;font-family:"Times New Roman","Hiragino Mincho ProN",serif;font-weight:500;line-height:1.35}
.ru{text-align:center;position:relative}.ru .up{display:flex;flex-wrap:wrap;justify-content:center;gap:0 1.1em;padding:0 .4em;max-width:980px}.ru .bar{height:3px;margin:4px 0}.ru .dn{white-space:nowrap}.ru .nm{color:#a8bdb3;font:500 .68em/1.2 Menlo,monospace;text-align:left}
pre.xs{font-size:25px}pre.mid{font-size:30px}'''

# ---- 読み。字幕から自動で作り、おかしい所だけ手で書く
YOMI = [('間違い', 'まちがい'), ('前の版', 'まえのばん'), ('四角い記号', 'しかくい、きごう'), ('という札', 'というふだ'), ('ための札', 'ためのふだ'), ('仲間', 'なかま'), ('時間', 'じかん'), ('下がって', 'さがって'), ('上がる', 'あがる'), ('下げ', 'さげ'), ('型は、', 'かたわ、'), ('部分型', 'ぶぶんがた'), ('型検査', 'かた検査'), ('型付け', 'かたつけ'), ('上限', 'じょうげん'), ('下限', 'かげん'), ('型', 'かた'), ('側', 'がわ'), ('値', 'あたい'), ('整数', 'せいすう'), ('DOT', 'ドット'), ('Scala 3', 'スカラスリー'), ('x.A', 'エックスのエー'), ('n.Rep', 'エヌのレップ'), ('Rep', 'レップ'), ('Any', 'エニー'), ('any', 'エニー'), ('Nothing', 'ナッシング'), ('nothing', 'ナッシング'), ('Int', 'イント'), ('let', 'レット'), ('view', 'ビュー'), ('up', 'アップ'), ('down', 'ダウン'), ('null', 'ヌル'), ('Lean', 'リーン'), ('ren', 'レン'), ('推移律', 'すいいりつ'), ('中身', 'なかみ'), ('間', 'あいだ'), ('1つ', 'ひとつ'), ('2つ', 'ふたつ'), ('3つ', 'みっつ'), ('4つ', 'よっつ'), ('5つ', 'いつつ'), ('1個', 'いっこ'), ('2通り', 'ふたとおり'), ('右上', 'みぎうえ'), ('上', 'うえ'), ('下', 'した'), ('辺', 'へん'), ('\n', '')]
def say(t):
    for a, b in YOMI: t = t.replace(a, b)
    return re.sub(r'[「」]', '', t).replace('……', '、').lstrip('、')
LINES = []
def l(who, board, me, you, text, read=None): LINES.append((who, board, me, you, text, read or say(text)))

# ======== 台本 ========
l(Z, 'title', P, N, '今日は、DOTの規則を、\n全部読むのだ！')
l(M, 'title', N, N, '全部って、いくつあるの？')
l(Z, 'map', H, N, '163個なのだ', '163こ、なのだ')
l(M, 'map', A, X, '多いわ！ 動画1本で、\n出していい数じゃないわよ！', '多いわ！動画いっぽんで、出していい数じゃないわよ！')
l(Z, 'map', N, J, '仲間に分ければ、怖くないのだ。論文の規則、\n動かす規則、計算。それと、裏方なのだ')
l(Z, 'read', N, N, '図は、横線の上が全部言えたら、下が言える。\n左上の小さい字が、規則の名前なのだ', '図は、横線のうえが全部言えたら、したが言える。左うえの小さい字が、規則の名前なのだ')
l(M, 'read', N, N, 'これは「2つ言えたら、つなげてよい」ね。\n普通のことしか、言ってないわ')
l(Z, 'types', N, N, '型は、9種類。xの中の型、というのが、\nDOTの主役なのだ', 'かたわ、きゅうしゅるい。エックスの中のかた、というのが、ドットの主役なのだ')
l(M, 'types', N, N, 'recは「自分を指す型」、\nallは「引数の名前を使える関数の型」ね', 'レックは、自分を指すかた、オールは、引数の名前を使える関数のかた、ね')
l(Z, 'terms', N, N, '項は、8種類。途中の値には、\nletで、必ず名前を付けるのだ', 'こうは、はっしゅるい。途中のあたいには、レットで、必ず名前を付けるのだ')
l(M, 'terms', J, N, '面倒くさがりのあなたが、\n全部に名前を？', '面倒くさがりのあなたが、全部に名前を？')
l(Z, 'terms', S, N, '名前がないと、「xの中の型」と言えないのだ。\n仕方なく、なのだ', '名前がないと、エックスの中のかた、と言えないのだ。仕方なく、なのだ')
# 論文の部分型
l(Z, 'p1', P, N, '第1部、論文の部分型。「SはTの部分型」とは、\n「Tの所に、Sを使ってよい」なのだ', '第一部、論文のぶぶんがた。エスはティーのぶぶんがた、とは、ティーの所に、エスを使ってよい、なのだ')
l(Z, 'pA', H, N, 'anyは、いちばん上。nothingは、いちばん下。\nそして、ずんだもちは、ずんだもちなのだ')
l(M, 'pA', A, X, '最後だけ、急に食べ物！\n「自分は自分の代わりになる」でしょ！', '最後だけ、急に食べ物！自分は自分の代わりになる、でしょ！')
l(Z, 'pB', N, N, '「かつ」の型は、どちらか片方として使える。\n逆に、両方に合えば、「かつ」に合うのだ', '、かつ、のかたは、どちらか片方として使える。逆に、両方に合えば、かつ、に合うのだ')
l(Z, 'pC', N, N, '値のメンバーは、中の型が狭ければ、全体も狭い。\n型のメンバーは、下限だけ、向きが逆なのだ')
l(M, 'pC', N, H, '下限が下がって、上限が上がると、幅が広がる。\nゆるい約束になるから、上の型なのね')
l(Z, 'pD', W, N, 'そして、DOTの心臓なのだ。\n下限は、x.Aの下。x.Aは、上限の下')
l(M, 'pD', X, N, '待って。部分型を調べるのに、\n上の段で、xの型を調べてるわ', '待って。ぶぶんがたを調べるのに、うえの段で、エックスのかたを調べてるわ')
l(Z, 'pD', P, N, 'それが「依存」なのだ。部分型と型付けが、\nお互いを呼び合うのだ', 'それが、依存、なのだ。ぶぶんがたと、かたつけが、お互いを呼び合うのだ')
l(M, 'pD', J, S, '呼び合って、終わらない予感がするわ', '呼び合って、終わらない予感がするわ')
l(Z, 'pE', N, N, '関数は、引数が逆向き、結果はそのままの向き。\nrenは、引数の名前をそろえているのだ')
l(M, 'pE', N, N, '結果を比べる時は、\n「xは、狭いほうのS2」と思って比べるのね', '結果を比べる時は、エックスは、狭いほうの、エスツー、と思って比べるのね')
# 論文の型付け
l(Z, 't1', P, N, '次は、論文の型付け。\n数は、数なのだ', '次は、論文のかたつけ。数は、数なのだ')
l(M, 't1', A, X, 'それ、説明になってないわよ！', 'それ、説明になってないわよ！')
l(Z, 't1', S, N, '変数の型は、環境Gを見る。\n数の型は、num。1足しても、numなのだ', '変数のかたわ、環境ジーを見る。数のかたわ、ナム。いち足しても、ナムなのだ')
l(Z, 't2', N, N, '関数を作る時は、引数を環境に足して、中を見る。\n使う時は、結果の型に、引数の名前を入れるのだ')
l(M, 't2', W, H, 'Tの中のZを、Yに替えたら、R。\nここで、型が値の名前を持つのね！', 'ティーの中のゼットを、ワイに替えたら、アール。ここで、かたがあたいの名前を持つのね')
l(Z, 't3', P, N, 'オブジェクトを作る時は、\n「自分は、もうT」と、先に決めつけるのだ', 'オブジェクトを作る時は、自分は、もうティー、と、先に決めつけるのだ')
l(M, 't3', J, N, '「ぼくは、もう天才なのだ」と、\n同じ理屈じゃない？', 'ぼくは、もう天才なのだ、と、同じ理屈じゃない？')
l(Z, 't3', N, N, 'その後で、中の定義を、本当にTか調べるのだ。\nだから、ずるではないのだ')
l(M, 't3', D, C, 'じゃあ、天才のほうは、\n調べたら、落ちるわね', 'じゃあ、天才のほうは、調べたら、落ちるわね')
l(Z, 't4', C, N, '……気を取り直して、recの箱。xに付いている時だけ、\n自分の名前を、xに読み替えて、開けられるのだ', '気を取り直して、レックの箱。エックスに付いている時だけ、自分の名前を、エックスに読み替えて、開けられるのだ')
l(M, 't4', N, N, '開けるのと、閉めるのが、\n1つずつあるのね')
l(Z, 't5', N, N, 'letは、中の型Uに、xが残っていたら、だめ。\n外からは、xが見えないからなのだ', 'レットは、中のかたユーに、エックスが残っていたら、だめ。外からは、エックスが見えないからなのだ')
l(M, 't5', J, N, 'absentの所ね。……これ、\n後で、もめるやつでしょう', 'アブセントの所ね。これ、あとで、もめるやつでしょう')
l(Z, 't5', Y, J, '……先を、急ぐのだ', '先を、急ぐのだ')
l(Z, 't6', N, N, 'pSubは「付いた型は、いつでも、上の型に直せる」。\npAndIは、変数にだけ使えるのだ', 'したのは、付いたかたわ、いつでも、うえのかたに直せる。うえのは、変数にだけ使えるのだ')
l(Z, 't7', N, N, '最後は、定義の並び。型の定義は、下限も上限もT。\n名前は、重なってはいけないのだ', '最後は、定義の並び。かたの定義は、かげんもじょうげんもティー。名前は、重なってはいけないのだ')
# なぜ動かないか
l(M, 'why', H, N, 'これで論文は全部ね。\nじゃあ、このまま動かしましょう！')
l(Z, 'why', D, X, '……止まらないのだ', '止まらないのだ')
l(M, 'why', A, D, '論文どおりに書いて、\n止まらないって、どういうこと！', '論文どおりに書いて、止まらないって、どういうこと！')
l(Z, 'why', S, N, 'pTransは、間のTを、思いつかないといけないのだ。\npSubは、何度でも使えて、終わりがないのだ', 'すいいりつは、あいだのティーを、思いつかないといけないのだ。もうひとつは、何度でも使えて、終わりがないのだ')
l(M, 'why', N, N, '論文は「正しいか」の話で、\n「どう探すか」は、書いてないのね')
l(Z, 'plan', H, N, 'そのとおりなのだ！ だから、3つの作戦なのだ。\nたどる、向きを決める、使う所を決める')
# 下ごしらえ
l(Z, 'h1', N, N, '先に、裏方なのだ。名前が違うことを言うために、\n全部の名前に、番号を振ったのだ')
l(M, 'h1', X, S, '「aとbは違う」を言うのに、\nここまでするの！？', 'エーとビーは違う、を言うのに、ここまでするの？')
l(Z, 'h1', Y, N, 'この言語の規則には、「違う」が、ないのだ……。\nLean版では、1行なのだ', 'この言語の規則には、違う、が、ないのだ。リーン版では、いちぎょうなのだ')
l(Z, 'h2', N, N, 'lookは、環境を、前から探す。\nfreshは、「まだ使っていない名前」なのだ', 'ルックは、環境を、前から探す。フレッシュは、まだ使っていない名前、なのだ')
l(Z, 'h3', N, N, 'absentは、「Tの中に、xが出てこない」。\n型の形ごとに、1つずつなのだ', 'アブセントは、ティーの中に、エックスが出てこない。かたの形ごとに、ひとつずつなのだ')
l(Z, 'h4', N, N, 'renは、名前の付け替え。XをYに替えるのだ。\nこれも、形ごとに1つ', 'レンは、名前の付け替え。エックスをワイに替えるのだ。これも、形ごとにひとつ')
l(M, 'h4b', N, N, 'rRecとrAllだけ、条件が付いてるわ', '自分を指すかたと、関数のかただけ、条件が付いてるわ')
l(Z, 'h4b', P, N, '中で使う名前と、ぶつかった時は……、\n規則がないのだ！', '中で使う名前と、ぶつかった時は、規則がないのだ！')
l(M, 'h4b', A, X, '堂々と、あきらめないの！', '堂々と、あきらめないの！')
l(Z, 'h4b', S, N, '断るだけだから、間違いにはならないのだ。\n別の名前を使えば、通るのだ')
l(Z, 'h5', N, N, '裏方の最後。定義の名前が、重ならないこと。\n値の名前と、型の名前を、別々に見るのだ')
# view
l(Z, 'v1', P, N, '作戦その1、「たどる」。viewは、\nxの型から分かることを、全部ほどくのだ')
l(Z, 'v1', N, N, 'そのまま。「かつ」の左と右。\nrecなら、箱を開けるのだ', 'そのまま。かつ、の左と右。レックなら、箱を開けるのだ')
l(Z, 'v2', N, N, 'もし、xの型が「yの中の型」だったら？\nyをたどって、上限に替えるのだ', 'もし、エックスのかたが、ワイの中のかた、だったら？ワイをたどって、じょうげんに替えるのだ')
l(M, 'v2', W, H, '論文だと、思いつかないといけない所ね。\n道順が、決まったわ！')
# ⊑
l(Z, 'u1', N, N, '次は、動かす部分型。四角い記号で書くのだ。\nこの3つは、論文と同じなのだ')
l(Z, 'u2', N, N, '「かつ」が左にある時は、左か右の、\nどちらかが合えばよい。両方、試すのだ', '、かつ、が左にある時は、左か右の、どちらかが合えばよい。両方、試すのだ')
l(Z, 'u3', N, N, 'メンバーの2つは、論文と同じ形なのだ')
l(Z, 'u4', W, N, 'ここが、推移律の代わりなのだ！\n左がx.Aなら、上限を調べて、Tと比べる', 'ここが、すいいりつの代わりなのだ！左がエックスのエーなら、じょうげんを調べて、ティーと比べる')
l(M, 'u4', W, H, '右がx.Aなら、下限を調べて、Sと比べる。\n間の型が、勝手に見つかるわ！', '右がエックスのエーなら、かげんを調べて、エスと比べる。あいだのかたが、勝手に見つかるわ！')
l(Z, 'u5', N, N, '関数も、論文と同じ形。\nこれで、動かす部分型は、全部なのだ', '関数も、論文と同じ形。これで、動かす、ぶぶんがたわ、全部なのだ')
l(M, 'u5', N, N, 'あの、止まらないpTransは？', 'あの、止まらない、すいいりつは？')
l(Z, 'u5', P, N, 'クビにしたのだ', 'クビにしたのだ')
l(M, 'u5', J, S, '言い方……。\n仕事は、uHighとuLowに引き継いだのね', '言いかた。仕事は、じょうげんの規則と、かげんの規則に、引き継いだのね')
# ⇒
l(Z, 's0', P, N, '作戦その2、「向きを決める」。\n型を求めるのと、型に合うか調べるのを、分けるのだ')
l(Z, 's1', N, N, '右向きの矢印は、「求める」。\n変数は、環境のとおり。数は……', '右向きの矢印は、求める。変数は、環境のとおり。数は')
l(M, 's1', J, Y, '「数なのだ」は、もういいわよ', '数なのだ、は、もういいわよ')
l(Z, 's2', N, N, 'メンバーを読む時も、関数を呼ぶ時も、\nviewで、必要な形が出てくるまで、ほどくのだ')
l(M, 's2', N, N, '引数Yのほうは、左向き。\n「Sに合うか」を調べるのね', '引数ワイのほうは、左向き。エスに合うか、を調べるのね')
l(Z, 's3', N, N, '関数とオブジェクトは、論文と同じ。\n自分に名前を付けて、中を見るのだ')
l(Z, 's4', N, N, '定義の並びも、3つとも同じ形。\n中身は「求める」ではなく、「合うか」で調べるのだ')
# ⇐
l(Z, 'c1', P, N, '作戦その3、「使う所を決める」。\n変数なら、ほどいてから比べるのだ')
l(Z, 'c2', N, N, '「かつ」に合うかは、両方に合うか。\nrecに合うかは、開けた中身に合うか', '、かつ、に合うかは、両方に合うか。レックに合うかは、開けたなかみに合うか')
l(Z, 'c3', N, N, '関数とletは、合うかどうかを、\n中に持っていくのだ')
l(Z, 'c4', N, N, 'そして、cSub。求めた型と、ほしい型を比べるのは、\nここだけなのだ', 'そして、これ。求めたかたと、ほしいかたを比べるのは、ここだけなのだ')
l(M, 'c4', N, N, '論文のpSubは、使い放題。\nこっちは、1回きりね', '論文のほうは、使い放題。こっちは、いっかいきりね')
l(Z, 'c5', N, N, 'directは、変数とlet以外の項、という札なのだ。\nその2つは、専用の規則があるのだ', 'ダイレクトは、変数とレット以外のこう、というふだなのだ。そのふたつは、専用の規則があるのだ')
# 名前を消す
l(M, 'gap1', H, N, 'あら？ 「求める」のletが、\nまだ、出てきてないわよ', 'あら？求めるほうの、レットが、まだ、出てきてないわよ')
l(Z, 'gap1', Y, N, '……ばれたのだ', 'ばれたのだ')
l(M, 'gap1', A, X, 'やっぱり、もめるやつじゃない！', 'やっぱり、もめるやつじゃない！')
l(Z, 'gap1', S, N, '中の型は、n.Rep。でも、nは外から見えない。\n前の版は、ここで、断っていたのだ')
l(M, 'gap1', N, N, 'でも、n.Repって、\n整数のことでしょう？')
l(Z, 'avoid', W, H, 'それなのだ！ 見えなくなる前に、\n見える型に直して、外に出すのだ')
l(Z, 'slet', H, N, 'これが、新しいlet。absentの代わりに、\nupが、Uから名前を消して、Rにするのだ', 'これが、新しいレット。アブセントの代わりに、アップが、ユーから名前を消して、アールにするのだ')
l(Z, 'o1', N, N, 'upは、上に広げる。xがなければ、そのまま。\nx.Aなら、上限に置き換えるのだ')
l(Z, 'o2', N, N, '値のメンバーと「かつ」は、中を広げるだけなのだ')
l(Z, 'o3', N, N, '型のメンバーは、下限だけ、downに変わる。\n下に狭めるのだ')
l(M, 'o3', P, H, 'さっきの「下限は逆向き」ね。幅を広げるには、\n下限は、下げないといけないもの')
l(Z, 'o4', P, N, '関数も、引数は逆向きだから、down。\nrecの中に残ったら……、全部anyにするのだ！', '関数も、引数は逆向きだから、ダウン。レックの中に残ったら、全部エニーにするのだ')
l(M, 'o4', A, X, '雑！ 中身が、分からなくなるじゃない！', '雑！中身が、分からなくなるじゃない！')
l(Z, 'o4', S, J, 'anyは、いちばん上だから、うそではないのだ。\nここは、Scala 3のほうが、ていねいなのだ')
l(Z, 'w1', N, N, 'downは、upの鏡写し。x.Aなら下限に、\nrecならnothingに、置き換えるのだ', 'ダウンは、アップの鏡写し。エックスのエーならかげんに、レックならナッシングに、置き換えるのだ')
l(Z, 'w2', N, N, '型のメンバーと関数では、\n今度は、upに戻るのだ')
l(M, 'w2', N, N, '逆の逆は、元の向き。\n2つが、お互いを呼び合うのね')
l(Z, 'q1', N, N, 'hasは「xが出てくる」。absentの反対なのだ。\n同じ答えを、何度も出さないための札なのだ', 'ハズは、エックスが出てくる。アブセントの反対なのだ。同じ答えを、何度も出さないためのふだなのだ')
l(Z, 'run2', H, W, '動かすと、答えは1。\n前の版で断られた式が、通ったのだ！', '動かすと、答えは、いち。まえのばんで断られた式が、通ったのだ！')
l(M, 'run2', J, H, 'これだけ規則を足して、\n出てきたのが、1', 'これだけ規則を足して、出てきたのが、いち')
l(Z, 'run2', A, X, '尊い1なのだ！', 'とうとい、いち、なのだ！')
# 計算
l(Z, 'e0', P, N, '第3部、計算。値は、数と、関数と、オブジェクト。\n関数は、生まれた時の環境を、持ち歩くのだ', '第三部、計算。あたいは、数と、関数と、オブジェクト。関数は、生まれた時の環境を、持ち歩くのだ')
l(Z, 'e1', N, N, '変数は、環境を引く。数は、そのまま。\nsucは、1を足すのだ', '変数は、環境を引く。数は、そのまま。サックは、いちを足すのだ')
l(Z, 'e2', N, N, '関数とオブジェクトは、\n環境と一緒に包むだけ。中は、まだ動かさないのだ')
l(Z, 'e3', N, N, '呼ぶ時は、包んだ環境に、引数を足して、\n中を動かすのだ')
l(Z, 'e4', N, N, 'メンバーを読む時は、自分自身を環境に足すのだ。\nletは、順番に動かすだけ')
l(M, 'e4', X, N, 'あれだけ苦労した型が、\nどこにも出てこないわ', 'あれだけ苦労したかたが、どこにも出てこないわ')
l(Z, 'e5', H, N, '型を見るのは、最初だけ。\n検査を通してから、動かす。これが最後の規則なのだ！')
# 定理
l(M, 'th1', J, N, 'でも、勝手に作り直した規則でしょ。\n信じていいの？')
l(Z, 'th1', P, N, '動かす規則を、1つずつ、論文の規則に直せるのだ。\nそれを、機械に確かめてもらったのだ')
l(Z, 'th2', N, N, '新しいupも、2つ証明したのだ。\n本当に上の型であること。名前が、残っていないこと')
l(M, 'th2', H, H, 'だから、letを変えても、\n健全なままなのね')
l(Z, 'inc', S, N, 'でも、完全ではないのだ。\nこの3つが並んでいたら、どうなるのだ？')
l(M, 'inc', P, N, '簡単よ。p.Sはx.Aの下、x.Aはp.Tの下。\nつなげれば、p.Sは、p.Tの下', '簡単よ。ピーのエスは、エックスのエーのした。エックスのエーは、ピーのティーのした。つなげれば、ピーのエスは、ピーのティーのした')
l(Z, 'inc', D, X, '検査は、それを、断るのだ', '検査は、それを、断るのだ')
l(M, 'inc', A, D, 'なんでよ！ 一直線じゃない！', 'なんでよ！一直線じゃない！')
l(Z, 'inc', S, N, '見ているのは、p.Sとp.Tだけ。x.Aは、\nどちらにも書いてないから、思いつけないのだ', '見ているのは、ピーのエスと、ピーのティーだけ。エックスのエーは、どちらにも書いてないから、思いつけないのだ')
l(M, 'inc', N, N, 'ああ、つなぐ係を、\nクビにしたから……', 'ああ、つなぐ係を、クビにしたから')
l(Z, 'inc', C, J, 'どれだけ時間をかけても断ることまで、\nLeanで証明してしまったのだ')
l(M, 'scala', N, N, '本物のScala 3は、どうなの？')
l(Z, 'scala', H, N, '試したのだ。つなげるほうは、Scala 3も断る。\n名前を消すほうは、通るのだ')
l(M, 'scala', N, N, '間の型を、人が書いてあげれば、\n両方とも、通るのね')
l(Z, 'scala2', N, N, 'コンパイラの中を読むと、x.Aの比べ方は、ほぼ同じ。\n名前を消す仕事は、avoidという関数だったのだ', 'コンパイラの中を読むと、エックスのエーの比べかたは、ほぼ同じ。名前を消す仕事は、アボイドという関数だったのだ')
l(M, 'scala2', W, P, '同じことを、していたのね！')
l(Z, 'null', S, N, 'おまけに、逆さまの型をnullで渡すと、\nScala 3は、検査を通って、実行時に落ちたのだ')
l(M, 'null', D, N, '箱は作れないのに、\n「箱がない」は、渡せるのね……', '箱は作れないのに、箱がない、は、渡せるのね')
l(Z, 'sum', H, H, 'まとめなのだ。論文の規則は、正しさの基準。\n動かす規則は、探し方を決めたもの')
l(M, 'sum', N, H, '断りすぎることはある。\nでも、通したものは、論文でも正しい')
l(Z, 'sum', P, N, '163個、全部読んだのだ。\nぼくは、もう天才なのだ！', '163こ、全部読んだのだ。ぼくは、もう天才なのだ！')
l(M, 'sum', A, X, 'そこは、まだ検査を通ってないわよ！', 'そこは、まだ検査を通ってないわよ！')
l(Z, 'credit', H, H, '規則は、1つずつ読めば、怖くないのだ！')

# ======== 黒板 ========
F1 = 'let[f, lam[a, num,\n    let[[b:n], new[i, .. rep == num and zero := lit[0]],\n      [b:n] dot zero]],            [g:-- 型は] [r:n ∙ rep]\n  let[o, lit[1], let[r, f app o, suc[r]]]]'
LET = 'val f = (z: Int) =>\n  { val [b:n] = new { type Rep = Int; val zero = 0 }\n    [b:n].zero }          [g:// 型は] [r:n.Rep]\nf(1) + 1'
GAP = 'p [is] { type S; type T }\nx [is] { type A >: p.S <: p.T }'.replace('[is]', ':')
BOARDS = {
 'title': '<h1>DOT の規則、<br>全部読む</h1>' + p('番外編 2: 論文の規則と、動かす規則', 'c m') + p('lean-tprolog の examples/dot2.mf', 'c g'),
 'map': h2('今日の地図') + rows(('第1部', '[b:論文の規則]', '正しさの基準。そのままでは動かない'), ('第2部', '[y:動かす規則]', 'たどる、求める、調べる、名前を消す'), ('第3部', '[r:計算]', '値を出す'), ('裏方', '[g:名前]', '比べる、探す、付け替える')) + p('最後に、1 と 2 を[y:証明でつなぐ]', 'c'),
 'read': h2('図の読み方') + grid(58, 1, R('pTrans', y='T')) + p('上（前提）が全部言えたら、下（結論）が言える', 'c') + p('G は環境: どの変数が、どの型か', 'c s') + p('大文字は、何が入ってもよい', 'c g s'),
 'types': h2('型') + rows(('any / nothing / num', '全部 / 空っぽ / 数（Int）'), ('[y:x ∙ A]', '[y:x の中の型 A（Scala の x.A）]'), ('a ∷ T', 'val a: T'), ('A in S to U', 'type A >: S <: U（間のどれか）'), ('S ∧ T', 'S & T（両方に合う）'), ('rec«z, T»', '自分を z と呼べる型'), ('all«x, S, T»', '(x: S) => T。T に x が出てよい')) + p('「a ∷ T」の a は、メンバーの名前', 'c g t'),
 'terms': h2('項') + rows(('x / lit«3» / suc«x»', '変数 / 数 / 1 足す'), ('x dot a', 'x のメンバー a を読む'), ('x app y', 'x(y)'), ('lam«x, S, E»', '(x: S) => E'), ('new«x, T, D»', 'オブジェクト。自分の名前は x'), ('[y:let«x, E, F»]', '[y:val x = E; F]')) + p('定義 D: a := E（値）、A == T（型）、and（並べる）', 'c s'),
 'p1': h2('第1部: 論文の規則') + rows(('G ⊢ S <: T', '[b:S は T の部分型]'), ('G ⊩ E ∈ T', '[b:項 E は型 T を持つ]'), ('defsHave«G, D, T»', '[b:定義 D は型 T のとおり]')) + p('S <: T は、「T の所に、S を使ってよい」', 'c m'),
 'pA': h2('いちばん上、いちばん下、自分、つなぐ') + grid(42, 2, R('pTop', r='any'), R('pBot', b='nothing'), R('pRefl'), R('pTrans', y='T')),
 'pB': h2('「かつ」の型') + grid(44, 2, R('pAnd1', b='S'), R('pAnd2', r='T')) + grid(44, 1, R('pSubAnd', b='T', r='U')),
 'pC': h2('メンバー') + grid(46, 1, R('pFld', b='S T'), R('pTyp', r='S1 S2', b='U1 U2')) + p('[r:下限]は逆向き、[b:上限]はそのままの向き', 'c m'),
 'pD': h2('DOT の心臓: x の中の型') + grid(48, 1, R('pSelLow', b='S', y='X'), R('pSelHigh', r='U', y='X')) + p('[b:下限] <: x.A <: [r:上限]', 'c m'),
 'pE': h2('関数の型') + grid(36, 1, R('pAllSub', r='S1 S2', b='T1 T3')) + p('[r:引数]は逆向き、[b:結果]はそのままの向き', 'c m') + p('fresh: x はまだ使っていない名前', 'c s') + p('ren«Y, X, T2, T3»: T2 の中の Y を X に替えると T3', 'c s') + p('&&: 環境に 1 つ足す', 'c s'),
 't1': h2('変数と数') + grid(46, 1, R('pVar', y='X', b='T')) + grid(46, 2, R('pLit'), R('pSuc')),
 't2': h2('関数を作る、使う') + grid(42, 1, R('pAllI', y='X'), R('pAllE', y='Y', r='R')) + p('T の中の Z を、[y:引数の名前 Y] に替えたのが [r:R]', 'c'),
 't3': h2('オブジェクトを作る、読む') + grid(44, 1, R('pObjI', y='X', b='T'), R('pObjE', b='T')) + p('「[y:自分] は、もう [b:T] だ」と仮定して、中を見る', 'c'),
 't4': h2('自分を指す型を、閉める、開ける') + grid(46, 1, R('pRecI', y='X', b='Z'), R('pRecE', y='X', b='Z')) + p('[b:Z] を [y:X] に読み替える', 'c m'),
 't5': h2('let') + grid(40, 1, R('pLet', y='X', b='U')) + p('[b:U] に [y:X] が残っていたら、だめ', 'c m') + p('（外からは、X が見えない）', 'c s'),
 't6': h2('「かつ」にする、上の型に直す') + grid(46, 1, R('pAndI', y='X'), R('pSub', b='S', r='T')) + p('X : nm は、「X は変数の名前」', 'c s'),
 't7': h2('定義の並び') + grid(35, 2, R('pDefVal'), R('pDefType', y='T')) + grid(38, 1, R('pDefAnd')) + p('disjoint: 名前が重ならない', 'c s'),
 'why': h2('そのまま動かすと、止まらない') + grid(38, 2, R('pTrans', r='T'), R('pSub', r='S')) + p('下にない[r:赤い型]を、思いつく必要がある', 'c m') + p('何度でも使えるので、終わりがない', 'c'),
 'plan': h2('第2部: 動かす規則') + rows(('1', '[y:たどる]', '間の型は、変数の型から見つける'), ('2', '[y:向きを決める]', '型を求める ⇒ と、合うか調べる ⇐'), ('3', '[y:使う所を決める]', '型を比べるのは、決まった所だけ')) + p('先に、裏方を見ておく', 'c g s'),
 'h1': h2('裏方 1: 名前が違う') + grid(31, 3, R('dZS'), R('dSZ'), R('dSS')) + grid(34, 1, R('unl', y='I J')) + grid(31, 4, R('n0'), R('n1'), R('n2'), R('n14')) + p('変数は a から r まで、番号 0〜14（n0〜n14）', 'c s') + grid(28, 6, R('l0'), R('l1'), R('l2'), R('l3'), R('t0'), R('t1')) + p('値のメンバー（l）と、型のメンバー（t）にも番号', 'c s') + seen('n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13'),
 'h2': h2('裏方 2: 環境を探す') + grid(38, 1, R('lHere', y='X'), R('lNext', y='X')) + grid(38, 2, R('fNone', y='X'), R('fMore', y='X')) + p('look: X の型は T　　fresh: X は、まだない', 'c s'),
 'h3': h2('裏方 3: 型に X が出てこない') + grid(31, 3, R('aAny'), R('aNothing'), R('aNum'), R('aSel'), R('aVal'), R('aRec')) + grid(31, 2, R('aMem'), R('aAnd')) + grid(31, 1, R('aAll')),
 'h4': h2('裏方 4: 型の中の X を Y に替える') + grid(29, 2, R('nSame'), R('nOther')) + grid(29, 3, R('rAny'), R('rNothing'), R('rNum')) + grid(29, 2, R('rSel'), R('rVal')) + grid(29, 1, R('rMem'), R('rAnd')),
 'h4b': h2('裏方 4 の続き: 中で名前を使う型') + grid(31, 1, R('rRecSame'), R('rRec', y='Z'), R('rAllSame'), R('rAll', y='Z')) + p('中の名前が X と同じなら、中の X は別物なので、そのまま', 'c s'),
 'h5': h2('裏方 5: 定義の名前が、重ならない') + grid(28, 3, R('kVal'), R('kType'), R('kAnd'), R('hType'), R('hVal'), R('hAnd'), R('jVal'), R('jType'), R('jAnd')) + p('lacksL: 値の名前 L がない　lacksT: 型の名前 A がない', 'c s'),
 'v1': h2('たどる: view') + p('view«G, X, S, T»: X が S を持つなら、T も持つ', 'c') + grid(40, 1, R('vHere', y='T')) + grid(40, 2, R('vLeft', y='S'), R('vRight', y='T')) + grid(40, 1, R('vRec', y='R')),
 'v2': h2('型が「Y の中の型」なら、上限に替える') + grid(37, 1, R('vSel', y='Y', r='H')) + rows(('1', 'Y の型を、環境で調べる'), ('2', 'それをほどいて、A の[r:上限 H] を見つける'), ('3', '[r:H] を、さらにほどく')),
 'u1': h2('動かす部分型 1') + p('G |- S ⊑ T', 'c m') + grid(46, 3, R('uAny', r='any'), R('uNothing', b='nothing'), R('uRefl')),
 'u2': h2('動かす部分型 2: 「かつ」') + grid(44, 1, R('uAnd', b='T', r='U')) + grid(44, 2, R('uLeft', y='S'), R('uRight', y='T')) + p('左と右は、[y:両方とも試す]', 'c m'),
 'u3': h2('動かす部分型 3: メンバー') + grid(46, 1, R('uVal', b='S T'), R('uMem', r='S1 S2', b='U1 U2')),
 'u4': h2('動かす部分型 4: 推移律の代わり') + grid(39, 1, R('uHigh', r='H'), R('uLow', b='L')) + p('間の型は、[y:X の型から見つかる]', 'c m') + p('x.A <: [r:H] <: T　　　S <: [b:L] <: x.A', 'c'),
 'u5': h2('動かす部分型 5: 関数') + grid(36, 1, R('uAll', r='S1 S2', b='T1 T3')) + rows(('論文にあって、ここにない規則', '[r:pTrans]'), ('左右の形で、使える規則がしぼれる', '[y:探せる]')),
 's0': h2('向きを決める') + rows(('G ||- E [y:⇒] T', '[y:求める]', 'E から、T を出す'), ('G |= E [b:⇐] T', '[b:調べる]', 'E と T をもらって、合うか見る')) + p('論文の ∈ を、2 つに分けた', 'c m'),
 's1': h2('求める 1: 変数と数') + grid(46, 1, R('sVar', b='T')) + grid(46, 2, R('sLit'), R('sSuc')),
 's2': h2('求める 2: 読む、呼ぶ') + grid(40, 1, R('sField', y='T'), R('sApp', b='S', y='Y')) + p('view で、[y:必要な形]が出てくるまでほどく', 'c m'),
 's3': h2('求める 3: 関数、オブジェクト') + grid(44, 1, R('sLam', y='X'), R('sNew', y='X')),
 's4': h2('定義の並びを調べる') + grid(33, 2, R('eVal'), R('eType')) + grid(37, 1, R('eAnd')) + p('T は new に書いてあるので、[b:⇐] で調べられる', 'c s'),
 'c1': h2('調べる 1: 変数') + grid(44, 1, R('cView', y='S')) + p('変数の型をほどいて、[y:S] を取り出し、T と比べる', 'c'),
 'c2': h2('調べる 2: 「かつ」と、自分を指す型') + grid(44, 1, R('cAnd', b='S', r='T'), R('cRec', y='R')) + p('look は、「X は変数」の印', 'c s'),
 'c3': h2('調べる 3: 関数と let') + grid(40, 1, R('cLam', b='T'), R('cLet', b='U')) + p('[b:ほしい型]を、そのまま中に渡す', 'c m'),
 'c4': h2('調べる 4: 求めてから、比べる') + grid(48, 1, R('cSub', y='S', b='T')) + p('論文の pSub は、いつでも使えた', 'c') + p('こちらは、[y:求めた後の 1 回だけ]', 'c m'),
 'c5': h2('direct: 求めてから比べる項') + grid(42, 2, R('iLit'), R('iSuc'), R('iField'), R('iApp'), R('iLam'), R('iNew')) + p('変数と let は、ない（cView と cLet の仕事）', 'c'),
 'gap1': h2('前の版が、断っていた式（Scala 風）') + code(LET, 'mid') + rows(('求めた型', '[r:n.Rep]'), ('外から見えるか', '[r:n が見えない]')),
 'avoid': h2('見える型に直して、外に出す') + p('[r:n.Rep]　→　[y:Int]', 'c q') + p('n.Rep <: Int なので、Int と言っても、うそではない', 'c') + p('「名前を消す」と呼ぶことにする', 'c g s'),
 'slet': h2('新しい let') + grid(37, 1, R('sLet', r='U', y='R')) + p('up: [r:U] から X を消して、[y:R] に広げる', 'c m') + p('前の版は、ここが absent«X, U»', 'c s'),
 'o1': h2('up 1: 上に広げる') + grid(42, 1, R('oKeep'), R('oSel', r='H', y='R')) + p('x.A を、[r:上限 H] に替える。H の中の X も消す', 'c'),
 'o2': h2('up 2: 値のメンバー、「かつ」') + grid(42, 1, R('oVal', y='R'), R('oAnd', y='P Q')),
 'o3': h2('up 3: 型のメンバー') + grid(37, 1, R('oMem', b='S P', r='U Q')) + rows(('[b:下限]', '[b:down で、下げる]'), ('[r:上限]', '[r:up で、上げる]')) + p('間の幅が広がる ＝ 上の型', 'c m'),
 'o4': h2('up 4: 関数、自分を指す型') + grid(36, 1, R('oAll', b='S P', r='T Q'), R('oRec', y='any')) + p('ren«Z, Z, Q, Q»: 名前がぶつかっていないことの確認', 'c s') + p('any にすると、中身は分からなくなる（安全だが、損）', 'c s'),
 'w1': h2('down 1: 下に狭める') + grid(36, 2, R('wKeep'), R('wRec', y='nothing')) + grid(36, 1, R('wSel', b='L', y='R'), R('wVal', y='R')) + p('x.A を、[b:下限 L] に替える', 'c'),
 'w2': h2('down 2: 組み合わせ') + grid(35, 1, R('wAnd', y='P Q'), R('wMem', r='S P', b='U Q'), R('wAll', r='S P', b='T Q')) + p('[r:赤]は up、[b:青]は down', 'c'),
 'q1': h2('has: X が出てくる') + grid(33, 3, R('qSel'), R('qVal'), R('qRec'), R('qMem1'), R('qAnd1'), R('qAll1')) + grid(33, 2, R('qMem2'), R('qAnd2')) + grid(33, 1, R('qAll2')) + p('2 がつく規則は、「左にはなくて、右にある」', 'c s'),
 'run2': h2('動かす') + code(F1, 'xs') + rows(('dot.mf（前の版）', '[r:いいえ]'), ('dot2.mf（今の版）', '[y:V = lit«1»]')) + p('f の型は、all«a, num, [y:num]»'.replace('[y:num]»', 'num»'), 'c m'),
 'e0': h2('第3部: 計算') + rows(('lit«N»', '数'), ('fun«[y:H], X, E»', '関数と、[y:生まれた時の環境]'), ('obj«[y:H], X, D»', 'オブジェクトと、[y:その環境]')) + grid(36, 1, R('atHere'), R('atNext')) + p('at: 環境 H で、X の値は V　　H ⇓ E gives V: E の値は V', 'c s'),
 'e1': h2('計算 1: 変数と数') + grid(46, 2, R('gVar'), R('gLit')) + grid(46, 1, R('gSuc', y='N')),
 'e2': h2('計算 2: 包むだけ') + grid(44, 1, R('gLam', y='H'), R('gNew', y='H')) + p('型 T は、捨てる', 'c m'),
 'e3': h2('計算 3: 呼ぶ') + grid(38, 1, R('gApp', y='H2', b='W')) + p('[y:包んだ環境]に、[b:引数の値]を足して、中を動かす', 'c'),
 'e4': h2('計算 4: メンバーを読む、let') + grid(36, 1, R('gField', y='Z')) + grid(30, 3, R('mVal'), R('mLeft'), R('mRight')) + grid(38, 1, R('gLet', b='W')),
 'e5': h2('検査を通してから、動かす') + grid(50, 1, R('program')) + p('none も empty も、空っぽの環境', 'c s') + p('これで、[y:全部の規則]を読んだ', 'c m'),
 'th1': h2('動かす規則 → 論文の規則') + rows(('動かす規則', '論文の規則'), ('uHigh', '[b:pSelHigh と pTrans]'), ('uLeft', '[b:pAnd1 と pTrans]'), ('vSel', '[b:pSelHigh と pSub]'), ('cSub', '[b:pSub]')) + code('checkOk :: D : G |= E ⇐ T\n        -> G ⊩ E ∈ T', 'mid') + p('1 つずつ直せる ＝ [y:健全]', 'c m'),
 'th2': h2('新しい規則の、2 つの証明') + code('upOk :: D : up[G, X, T, T2]\n     -> G ⊢ T <: T2', 'mid') + p('消した型は、元の型の[y:上にある]', 'c') + code('upAbsent :: D : up[G, X, T, T2]\n         -> absent[X, T2]', 'mid') + p('X は、[y:残っていない]', 'c'),
 'inc': h2('健全だが、完全ではない') + code(GAP, 'mid') + p('p.S <: [y:x.A] <: p.T', 'c q') + rows(('論文の規則', '[b:p.S <: p.T が導ける]'), ('動かす規則', '[r:断る。x.A を思いつけない]')),
 'scala': h2('Scala 3.10.1 で試す') + rows(('', '論文', 'dot2', 'Scala 3'), ('名前を消す', '[y:通る]', '[y:通る]', '[y:通る]'), ('間をつなぐ', '[y:通る]', '[r:断る]', '[r:断る]'), ('間の型を人が書く', '[y:通る]', '[y:通る]', '[y:通る]')) + code('def f(x: X)(s: x.p.S): x.p.T = s          [g:// 断る]\ndef g(x: X)(s: x.p.S): x.p.T = (s: [y:x.A])   [g:// 通る]', 'xs'),
 'scala2': h2('コンパイラの中') + rows(('dot2.mf', 'Scala 3 のソース'), ('uLow', 'TypeComparer の thirdTryNamed'), ('uHigh', 'TypeComparer の fourthTry'), ('up、down', 'TypeOps の [y:avoid]')) + p('（読んだのは 3.10.1。Scala 3 には、ほかにも多くの規則がある）', 'c g t'),
 'null': h2('おまけ: 逆さまの型と null') + code('trait Lo { type A >: [b:Any] }\ntrait Hi { type A <: [r:Nothing] }\ndef cast(x: Lo & Hi)(n: Int): String = (n: x.A)\ncast([y:null])(3)', 'mid') + rows(('型検査', '[y:通る]'), ('実行', '[r:ClassCastException]')) + p('そういう箱は作れない。でも、null は渡せる', 'c'),
 'sum': h2('まとめ') + rows(('[b:論文の規則]', '正しさの基準'), ('[y:動かす規則]', '探し方を決めたもの'), ('証明', '通したものは正しい（[y:健全]）'), ('残り', '正しくても断ることがある（[r:完全ではない]）')) + p('DOT の型の安全性の証明は、論文のほうにある', 'c g s'),
 'credit': '<h2>クレジット</h2>' + p('VOICEVOX:ずんだもん　VOICEVOX:四国めたん') + p('もとの論文: Amin, Grütter, Odersky, Rompf, Stucki, The Essence of Dependent Object Types（2016）', 's') + p('コード: lean-tprolog の examples/dot2.mf と dot2.lean', 's') + p('Scala 3.10.1 のソース: github.com/scala/scala3', 's') + p('立ち絵: 坂本アヒル', 's') + p('キャラクター: 東北ずん子・ずんだもんプロジェクト', 's') + p('台本、黒板、動画、音楽: Claude Code が生成', 's'),
}
TOTAL = len(RULES)
BOARDS['sum'] = BOARDS['sum'].replace('まとめ', f'まとめ（規則 {TOTAL} 個）'); BOARDS['map'] = BOARDS['map'].replace('今日の地図', f'今日の地図（規則 {TOTAL} 個）')
ANIM = {}
SE = {'title': 'open', 'p1': 'open', 'pD': 'sparkle', 'why': 'shock', 'plan': 'ding', 'v1': 'ding', 'u4': 'sparkle', 's0': 'ding', 'c1': 'ding', 'gap1': 'huh', 'avoid': 'sparkle', 'run2': 'sparkle', 'e0': 'open', 'th1': 'ding', 'inc': 'huh', 'scala': 'quiz', 'null': 'shock', 'sum': 'sparkle', 'credit': 'open'}
LINE_SE = {}
if __name__ == '__main__':
    import shutil, subprocess
    from concurrent.futures import ThreadPoolExecutor
    assert len(RULES) == len(re.findall(r'^-{4,} \w+$', SRC, re.M)), '読めない規則がある'
    assert not (d := set(RULES) - USED), f'黒板にない規則 {sorted(d)}'
    assert set(BOARDS) == {x[1] for x in LINES}, set(BOARDS) ^ {x[1] for x in LINES}
    alts = lambda k: len(re.split(r' \| ', re.search(rf'^{k} ::= (.+)$', SRC, re.M)[1]))
    assert (alts('ty'), alts('tm')) == (9, 8) and any('9種類' in x[4] for x in LINES), (alts('ty'), alts('tm'))
    assert all(f'{TOTAL}' in x[4] for x in LINES if '個なのだ' in x[4] or '個、全部' in x[4])
    def run(*c, cwd=U): r = subprocess.run(c, cwd=cwd, capture_output=True, text=True, timeout=110); return r.returncode, r.stdout + r.stderr
    SC = pathlib.Path(__file__).resolve().parent / 'dot2_scala'; sc = shutil.which('scala-cli')
    jobs = [('lake', 'exe', 'ludep', 'examples/dot2.mf'), ('lake', 'env', 'lean', 'examples/dot2.lean')] + [(sc, 'run', '--server=false', '--color', 'never', str(SC / f'{n}.scala')) for n in ('gap', 'avoid', 'null') if sc]
    with ThreadPoolExecutor(3) as ex: (_, mf), lean, *s3 = ex.map(lambda c: run(*c), jobs)
    assert lean == (0, ''), lean
    for n in ('viewOk', 'subOk', 'upOk', 'downOk', 'upAbsent', 'downAbsent', 'synthOk', 'checkOk', 'runsOk'): assert f'証明できた（核が確かめた）: {n} ' in mf, n
    qs = mf.split('\n?- ')[1:]; assert len(qs) == 11 and '\n  V = lit[1],' in qs[6] and '\n  いいえ' in qs[10], len(qs)
    if s3:
        gap, avoid, null = s3
        assert gap[0] and gap[1].count('Type Mismatch') == 1 and 'gap.scala:5' in gap[1], gap
        assert avoid[0] == 0 and avoid[1].split()[-1] == '1', avoid
        assert null[0] and 'ClassCastException' in null[1], null
    print('ok', len(LINES), 'せりふ', TOTAL, '規則', 'Scala も確かめた' if s3 else 'scala-cli がないので Scala は見ていない')
