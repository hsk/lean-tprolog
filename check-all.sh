#!/bin/bash
# 全部のフォルダのビルド、証明、テスト、チュートリアルの例を確かめる。
#   ./check-all.sh         ふだんの確認
#   ./check-all.sh --full  乱数の往復テスト、仕様との総当たり、実行系の比較も（1〜2 分）
# JOBS=2 のように、同時に走らせるテストの数を変えられる（既定は 4）。
cd "$(dirname "$0")" || exit 2
root=$PWD
jobs=${JOBS:-4}
full=0
case "${1:-}" in
  "") ;;
  --full) full=1 ;;
  *) echo "使い方: ./check-all.sh [--full]"; exit 2 ;;
esac
logs=$(mktemp -d "${TMPDIR:-/tmp}/lean-tprolog-check.XXXXXX") || exit 2
export root logs

# 1 つ実行して、結果を 1 行で出す。引数: 名前 期待（ok か ng） フォルダ コマンド...
run() {
  local name=$1 want=$2 dir=$3; shift 3
  local log="$logs/$(echo "$name" | tr '/ ' '__').log" start=$SECONDS got=ok
  (cd "$root/$dir" && "$@") > "$log" 2>&1 || got=ng
  # `sorry` は警告にしかならないので、ここで失敗にする
  if grep -q "declaration uses .*sorry" "$log"; then got=sorry; fi
  if [ "$got" = "$want" ]; then echo "✓ ${name}（$((SECONDS - start)) 秒）"
  else echo "✗ ${name}  → $log"; tail -5 "$log" | sed 's/^/    /'; echo "$name" >> "$logs/failed"; fi
}
export -f run

# ビルドは順に行う（フォルダどうしが同じ依存をビルドするため、同時に走らせない）
echo "== ビルドと証明"
run lean-mixfix ok lean-mixfix lake build Mixfix mixfix test fuzz stdtest speccheck Proofs
run lean-mixfix-schema ok lean-mixfix-schema lake build MixfixSchema MixfixTransform mixfix-check test speccheck SchemaProofs
run lean-prolog ok lean-prolog lake build Prolog lprolog test PrologProofs
run lean-prolog-fast ok lean-prolog-fast lake build PrologFast test
run lean-prolog-fast-mercury ok lean-prolog-fast-mercury lake build PrologMercury lprolog test vsbench MercuryProofs
run lean-prolog-trecon ok lean-prolog-trecon lake build Trecon ltrecon trbench test
run lean-union ok lean-union lake build Union lunion test UnionProofs
run lean-union-poly ok lean-union-poly lake build Poly lpoly test PolyProofs
run lean-union-poly-prover ok lean-union-poly-prover lake build Dep ldep test DepProofs
run lean-twelf ok lean-twelf lake build Twelf ltwelf test
run lean-union-dependent ok lean-union-dependent lake build UDep ludep test mercbench mercgen UDepProofs
run lean-union-dependent-fp ok lean-union-dependent-fp lake build Fp lfp test FpProofs
run lean-union-dependent-fast-mercury ok lean-union-dependent-fast-mercury lake build
run z80 ok z80 ./build.sh

# ビルドした実行ファイルを直接走らせるので、同時に走らせてよい
echo "== テストと例（同時に $jobs 本）"
bin=.lake/build/bin
{
  # 長いものから先に始める
  if [ $full = 1 ]; then
    for k in 0 1 2 3; do echo "lean-mixfix/speccheck-$k ok lean-mixfix $bin/speccheck 3000 $k 4"; done
    for x in fuzz stdtest; do echo "lean-mixfix/$x ok lean-mixfix $bin/$x"; done
    echo "lean-mixfix-schema/speccheck ok lean-mixfix-schema $bin/speccheck"
    for f in lean-union-dependent/examples/*.mf lean-union-dependent/examples/copl/*.mf; do
      f=${f#lean-union-dependent/}
      echo "mercbench/$f ok lean-union-dependent $bin/mercbench $f"
    done
  fi
  for d in lean-mixfix lean-mixfix-schema lean-prolog lean-prolog-fast lean-prolog-fast-mercury lean-prolog-trecon lean-union \
           lean-union-poly lean-union-poly-prover lean-twelf lean-union-dependent lean-union-dependent-fp; do
    echo "$d/test ok $d $bin/test"
  done
  echo "z80/test ok z80 python3 test.py"
  t=../docs/tutorial
  for f in add1 add2 hello calc; do echo "tutorial/$f ok lean-prolog $bin/lprolog $t/$f.mf"; done
  # ほかのフォルダから呼んでも `lib` が見つかること
  echo "どこからでも/lprolog ok docs/tutorial ../../lean-prolog/$bin/lprolog add1.mf"
  echo "どこからでも/lunion ok docs/tutorial ../../lean-union/$bin/lunion add3.mf"
  echo "どこからでも/lpoly ok docs/tutorial ../../lean-union-poly/$bin/lpoly hello-typed.mf"
  echo "どこからでも/ldep ok docs/tutorial ../../lean-union-poly-prover/$bin/ldep add4.mf"
  echo "どこからでも/ltwelf ok . lean-twelf/$bin/ltwelf lean-twelf/examples/nat.mf"
  echo "どこからでも/ludep ok . lean-union-dependent/$bin/ludep lean-union-dependent/examples/copl/ml1.mf"
  echo "どこからでも/lfp ok . lean-union-dependent-fp/$bin/lfp lean-union-dependent-fp/examples/nat.mf"
  echo "どこからでも/mixfix ok . lean-mixfix/$bin/mixfix lean-mixfix/examples/operand.mf"
  echo "tutorial/add3 ok lean-union $bin/lunion $t/add3.mf"
  echo "tutorial/add3-bad ng lean-union $bin/lunion $t/add3-bad.mf"
  echo "tutorial/hello-typed ok lean-union-poly $bin/lpoly $t/hello-typed.mf"
  echo "tutorial/add4 ok lean-union-poly-prover $bin/ldep $t/add4.mf"
  echo "tutorial/add4-bad ng lean-union-poly-prover $bin/ldep $t/add4-bad.mf"
} | xargs -P "$jobs" -L 1 bash -c 'run "$@"' _

if [ -s "$logs/failed" ]; then
  echo; echo "失敗: $(wc -l < "$logs/failed" | tr -d ' ') 件（記録は ${logs}）"; exit 1
fi
rm -r "$logs"
echo; echo "すべて通りました（$SECONDS 秒）"
