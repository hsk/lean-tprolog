#!/usr/bin/env python3
"""slides.html と script.md から動画を作る。macOS の say、Chrome、ffmpeg を使う。

    python3 build.py [資料のディレクトリ]

省略すると、このファイルのある場所。動画の名前は段の名前（lean-prolog なら prolog.mp4）。
"""
import pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).parent).resolve()
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
VOICE = "Kyoko"
PAUSE = 1.0  # 1 枚ごとの終わりの間（秒）


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def main():
    script = (HERE / "script.md").read_text(encoding="utf-8")
    texts = [part.split("\n", 1)[1].strip() for part in re.split(r"(?m)^## ", script)[1:]]
    slides = len(re.findall(r"(?m)^<section", (HERE / "slides.html").read_text(encoding="utf-8")))
    if slides != len(texts):
        raise SystemExit(f"スライドは {slides} 枚、台本は {len(texts)} 個で、数が合いません")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        parts = []
        for n, text in enumerate(texts, 1):
            png, voice, part = tmp / f"{n}.png", tmp / f"{n}.aiff", tmp / f"{n}.mp4"
            run(CHROME, "--headless", "--disable-gpu", "--hide-scrollbars", "--force-device-scale-factor=1",
                "--window-size=1920,1080", f"--screenshot={png}", f"{(HERE / 'slides.html').as_uri()}?p={n}")
            run("say", "-v", VOICE, "-o", str(voice), text)
            length = float(run("ffprobe", "-v", "error", "-show_entries", "format=duration",
                               "-of", "csv=p=0", str(voice))) + PAUSE
            run("ffmpeg", "-y", "-loop", "1", "-framerate", "30", "-i", str(png), "-i", str(voice),
                "-af", "apad", "-t", f"{length:.2f}", "-c:v", "libx264", "-tune", "stillimage",
                "-pix_fmt", "yuv420p", "-c:a", "aac", "-ar", "44100", "-ac", "2", str(part))
            parts.append(part)
            print(f"{n}/{len(texts)}  {length:.1f} 秒")
        listing = tmp / "list.txt"
        listing.write_text("".join(f"file '{p}'\n" for p in parts))
        out = HERE / f"{HERE.parents[1].name.removeprefix('lean-')}.mp4"
        run("ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(listing), "-c", "copy",
            "-movflags", "+faststart", str(out))
        print(out)


if __name__ == "__main__":
    main()
