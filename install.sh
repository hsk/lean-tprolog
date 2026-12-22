#!/bin/bash
# コマンドをビルドして、リンクを置く。
#   ./install.sh           ~/.local/bin に置く
#   ./install.sh フォルダ   そのフォルダに置く
# リンクなので、このリポジトリは消さずに残す。
set -e
cd "$(dirname "$0")"
root=$PWD
bin=${1:-$HOME/.local/bin}
mkdir -p "$bin"
bin=$(cd "$bin" && pwd)
# lprolog は速い実行系の版（答えは lean-prolog の版と同じ）
for x in lean-prolog-fast-mercury:lprolog lean-union:lunion lean-union-poly:lpoly \
         lean-union-poly-prover:ldep lean-union-dependent:ludep \
         lean-union-dependent-fp:lfp; do
  dir=${x%%:*} name=${x##*:}
  to=$root/$dir/.lake/build/bin/$name
  # ほかのものと同じ名前なら、上書きしない
  if [ -e "$bin/$name" ] || [ -L "$bin/$name" ]; then
    if [ "$(readlink "$bin/$name")" != "$to" ]; then
      echo "$bin/$name がすでにあるので、置きません" >&2; exit 1
    fi
  fi
  (cd "$dir" && lake build "$name")
  ln -sf "$to" "$bin/$name"
  echo "✓ $bin/$name"
done
case ":$PATH:" in
  *":$bin:"*) ;;
  *) echo "PATH に $bin を足してください" ;;
esac
