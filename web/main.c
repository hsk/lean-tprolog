// 5 つのコマンドを 1 つの wasm に入れる。最初の引数がコマンドの名前。
#include <string.h>
#include <lean/lean.h>

// 実行ファイルの場所（`#use` のファイルを探すのに使う）。ランタイムのものは Node.js でしか動かない
LEAN_EXPORT lean_object *lean_io_app_path(void) {
  return lean_io_result_mk_ok(lean_mk_string("/web/.lake/build/bin/tprolog"));
}

#define TOOLS X(lprolog) X(lunion) X(lpoly) X(ldep) X(ludep)
#define X(t) int main_##t(int argc, char **argv);
TOOLS
#undef X

int main(int argc, char **argv) {
#define X(t) if (argc > 1 && !strcmp(argv[1], #t)) return main_##t(argc - 1, argv + 1);
  TOOLS
  return 2;
}
