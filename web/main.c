// 5 つのコマンドを 1 つの wasm に入れる。最初の引数がコマンドの名前。
#include <string.h>
#include <stdlib.h>
#include <emscripten.h>
#include <lean/lean.h>

// 実行ファイルの場所（`#use` のファイルを探すのに使う）。ランタイムのものは Node.js でしか動かない
LEAN_EXPORT lean_object *lean_io_app_path(void) {
  return lean_io_result_mk_ok(lean_mk_string("/web/.lake/build/bin/tprolog"));
}

// `ludep --native`: Lean が書いた WebAssembly のモジュール（`PrologMercury/EmitWasm.lean`）を実行し、
// C の版の `run` と同じ形の出力を作る（`Q 番号`、`A 値…`、終わりは `E`、打ち切りは `X`。値は `PrologMercury/EmitC.lean`）。
// 答えの行では、値の前に、中のセルを子から順に並べる。
EM_JS_DEPS(ltp, "$stringToNewUTF8");
EM_JS(char *, ltp_run_js, (const uint8_t *code, size_t size, int limit), {
  const ARITY = 128 * 1024 * 1024 / 4;  // `dataBase`
  const out = [];
  let mem, found;
  function answer(at, n) {
    const u = new Uint32Array(mem.buffer), seen = new Map(), line = ['A'];
    const show = i => {
      const lo = u[i], hi = u[i + 1];
      return (lo & 3) === 1 ? 'n' + (hi * 2 ** 30 + (lo >>> 2)) : (lo & 3) === 3 ? 'c' + hi : 'r' + seen.get(lo);
    };
    for (let i = 0; i < n; i++) {
      const stack = [at / 4 + 2 * i];  // セルを指す値の場所
      while (stack.length) {
        const top = stack[stack.length - 1], lo = u[top], cell = lo / 4, k = u[ARITY + u[top + 1]];
        const done = lo & 3 || seen.has(lo);
        const before = stack.length;
        if (!done) for (let j = k - 1; j >= 0; j--) {
          const c = cell + 2 * j;
          if (!(u[c] & 3) && !seen.has(u[c])) stack.push(c);
        }
        if (stack.length > before) continue;
        stack.pop();
        if (done) continue;
        let s = 'p' + u[top + 1];
        for (let j = 0; j < k; j++) s += ' ' + show(cell + 2 * j);
        line.push(s);
        seen.set(lo, seen.size);
      }
    }
    for (let i = 0; i < n; i++) line.push(show(at / 4 + 2 * i));
    out.push(line.join(' '));
    return ++found >= limit ? 1 : 0;
  }
  let run;
  try {
    const module = new WebAssembly.Module(HEAPU8.slice(code, code + size));
    run = new WebAssembly.Instance(module, { e: { answer } }).exports;
  } catch (e) {
    console.warn('ltp: ' + e);  // 末尾呼び出しのないブラウザなど。ふつうの実行系に戻る
    return 0;
  }
  mem = run.m;
  for (const [name, q] of Object.entries(run)) if (name[0] === 'q') {
    found = 0;
    out.push('Q ' + name.slice(1));
    try { q(); out.push('E'); } catch (e) { out.push('X ' + e.message); }
  }
  return stringToNewUTF8(out.join('\n') + '\n');
});

LEAN_EXPORT lean_object *ltp_run_wasm(lean_object *module, lean_object *limit) {
  char *s = ltp_run_js(lean_sarray_cptr(module), lean_sarray_size(module), (int)lean_unbox(limit));
  lean_object *r = lean_box(0);
  if (s) {
    r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, lean_mk_string(s));
    free(s);
  }
  lean_dec(module);
  return lean_io_result_mk_ok(r);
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
