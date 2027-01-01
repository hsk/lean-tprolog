"""YouTube に載せる物を ../youtube/ に並べる。動画の名前が、そのまま題になる。説明文は youtube.md。"""
import os, pathlib
D = pathlib.Path(__file__).resolve().parent
O = D.parent / 'youtube'
E = [
 ('Lean で電卓を作る', '式は木。掛け算を読んで、計算して、「0 を掛けたら 0」を Lean に断られるまで。'),
 ('もちの謎', '知っていることを書いて、聞くだけ。解き方を書いていないのに、犯人がわかります。'),
 ('足し算を規則で', '横線の図の読み方。足し算の規則を 2 つ書いたら、引き算もできました。'),
 ('電卓をもう一度', '1 話で 48 行だった電卓が、規則で書くと 17 行になります。'),
 ('変数（let）', '変数を覚えるのは、メモを上に貼るだけです。'),
 ('if', '条件分岐は、規則を選ぶだけ。選ばなかった方に 1/0 があっても動きます。'),
 ('関数', '答えは 100 ではなく 11。関数は、作った時のメモを持ち歩きます。'),
 ('再帰', '規則 15 個で階乗が動いて、自分の言語が完成します。'),
 ('型検査', '検査しか書いていないのに、型を当ててくれます。'),
 ('中をのぞく', '言語を作る言語の中身も、木と規則でした。'),
]
CODE = ['calc.lean'] + ['lang/' + next(D.glob(f'{i:02}-*.mf')).name for i in range(2, 11)]
O.mkdir(exist_ok=True)
md = ['# YouTube の題と説明文', '', '`python3 lang/youtube.py` で作る。動画と字幕は `youtube/` に、題の名前で並ぶ。', '']
for i, (t, d) in enumerate(E, 1):
    name = f'言語を作る 第{i}話 {t}【ずんだもん・四国めたん解説】'
    src = D.parent / 'calc' if i == 1 else D / f'ep{i:02}'
    for x in ('.mp4', '.srt'):
        to = O / (f'{i:02} ' * (x == '.srt') + name + x)
        to.unlink(missing_ok=True)
        os.link(str(src) + x, to)
    md += [f'## 第{i}話', '', '```text', name, '```', '', '```text', d, '',
      'プログラミングを少しだけしたことがある人に向けた、言語作りの連載です（全 10 話）。', '',
      'コード: https://github.com/hsk/lean-tprolog/blob/main/docs/zundamon/' + CODE[i - 1], '',
      '音声: VOICEVOX:ずんだもん、VOICEVOX:四国めたん', '立ち絵: 坂本アヒル',
      'キャラクター: 東北ずん子・ずんだもんプロジェクト', '台本、黒板、動画、音楽: Claude Code が生成', '',
      '#ずんだもん #四国めたん #プログラミング', '```', '']
(D / 'youtube.md').write_text('\n'.join(md))
