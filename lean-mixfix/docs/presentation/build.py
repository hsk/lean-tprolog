#!/usr/bin/env python3
"""slides.html と script.md から動画を作る。macOS の say、Chrome、ffmpeg を使う。

    python3 build.py [資料のディレクトリ] [--voice 声] [--out 名前.mp4]

省略すると、このファイルのある場所。動画の名前は段の名前（lean-prolog なら prolog.mp4）。
声は say の声（既定は Kyoko）か、`chibi:yamato`、`chibi:mio`（資料のディレクトリの speak.mjs で chibi-tts を使う）。
"""
import argparse, concurrent.futures, json, pathlib, re, subprocess, tempfile

ARGS = argparse.ArgumentParser()
ARGS.add_argument("dir", nargs="?", default=pathlib.Path(__file__).parent)
ARGS.add_argument("--voice", default="Kyoko")
ARGS.add_argument("--out")
ARGS = ARGS.parse_args()
HERE = pathlib.Path(ARGS.dir).resolve()
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
VOICE = ARGS.voice
PAUSE = 1.0  # 1 枚ごとの終わりの間（秒）


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def speak(texts, tmp):
    """1 枚ごとの声のファイルを作り、その場所を返す。"""
    if VOICE.startswith("chibi:"):
        outs = [tmp / f"{n}.wav" for n in range(1, len(texts) + 1)]
        jobs = json.dumps([{"text": t, "out": str(o)} for t, o in zip(texts, outs)])
        print(subprocess.run(["node", "speak.mjs", VOICE.removeprefix("chibi:")], cwd=HERE, input=jobs,
                             check=True, stdout=subprocess.PIPE, text=True).stdout)
        return outs
    outs = [tmp / f"{n}.aiff" for n in range(1, len(texts) + 1)]
    for text, out in zip(texts, outs):
        run("say", "-v", VOICE, "-o", str(out), text)
    return outs


def main():
    script = (HERE / "script.md").read_text(encoding="utf-8")
    texts = [part.split("\n", 1)[1].strip() for part in re.split(r"(?m)^## ", script)[1:]]
    slides = len(re.findall(r"(?m)^<section", (HERE / "slides.html").read_text(encoding="utf-8")))
    if slides != len(texts):
        raise SystemExit(f"スライドは {slides} 枚、台本は {len(texts)} 個で、数が合いません")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        voices = speak(texts, tmp)

        def build(n):
            png, voice, part = tmp / f"{n}.png", voices[n - 1], tmp / f"{n}.mp4"
            run(CHROME, "--headless", "--disable-gpu", "--hide-scrollbars", "--force-device-scale-factor=1",
                f"--user-data-dir={tmp / f'chrome{n}'}",
                "--window-size=1920,1080", f"--screenshot={png}", f"{(HERE / 'slides.html').as_uri()}?p={n}")
            length = float(run("ffprobe", "-v", "error", "-show_entries", "format=duration",
                               "-of", "csv=p=0", str(voice))) + PAUSE
            run("ffmpeg", "-y", "-loop", "1", "-framerate", "30", "-i", str(png), "-i", str(voice),
                "-af", "apad", "-t", f"{length:.2f}", "-c:v", "libx264", "-tune", "stillimage",
                "-pix_fmt", "yuv420p", "-c:a", "aac", "-ar", "44100", "-ac", "2", str(part))
            print(f"{n}/{len(texts)}  {length:.1f} 秒", flush=True)
            return part

        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            parts = list(pool.map(build, range(1, len(texts) + 1)))
        listing = tmp / "list.txt"
        listing.write_text("".join(f"file '{p}'\n" for p in parts))
        out = HERE / (ARGS.out or f"{HERE.parents[1].name.removeprefix('lean-')}.mp4")
        run("ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(listing), "-c", "copy",
            "-movflags", "+faststart", str(out))
        print(out)


if __name__ == "__main__":
    main()
