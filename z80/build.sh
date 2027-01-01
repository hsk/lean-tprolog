#!/bin/bash
# 規則から実行ファイル build/z80 を作る
set -e
cd "$(dirname "$0")"
lake build z80gen > build.log 2>&1 || { cat build.log; exit 1; }
rm -f build.log
mkdir -p build
.lake/build/bin/z80gen main.mf build/gen.c
cc -O2 -w -Ibuild -o build/z80 front.c -lpthread
echo "build/z80 ができました"
