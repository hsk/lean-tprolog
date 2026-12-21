# アラン・ケイのオブジェクト指向: 記事とスライド

規則は [examples/kay.mf](../../lean-union-dependent/examples/kay.mf)。

| ファイル | 内容 |
| --- | --- |
| [article.md](article.md) | 記事の下書き |
| `slides.html` | スライド。ブラウザで開くと全部並ぶ。`?p=3` で 1 枚だけ |
| `script.md` | 読み上げの台本。見出し 1 つがスライド 1 枚 |
| `speak.mjs` | 台本を [chibi-tts](https://github.com/simulacra-inc/chibi-tts) で読み上げる |

動画 `kay.mp4` は git に入れない。作り方（このフォルダで。macOS、Chrome、ffmpeg、Node.js 22 以降が要る）:

```sh
npm install --ignore-scripts
python3 ../../lean-mixfix/docs/presentation/build.py . --voice chibi:yamato --out kay.mp4   # もう 1 つの声は chibi:mio
```

作る途中で読みがカタカナで出る。読み間違いは、台本の言い方を変えて直す。
