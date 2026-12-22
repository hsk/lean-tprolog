// 1 回の実行に 1 つ使う。止める時は、このワーカーごと捨てる。
import create from './tprolog.mjs';

onmessage = async ({ data: { wasm, tool, args, home, importDir, code } }) => {
  const print = err => text => postMessage({ err, text });
  try {
    const m = await create({
      instantiateWasm(imports, done) {
        WebAssembly.instantiate(wasm, imports).then(i => done(i, wasm));
        return {};
      },
      print: print(false), printErr: print(true),
    });
    // コマンドは自分のフォルダで実行する（`lib` をそこから探す）
    m.FS.mkdirTree('/' + home);
    m.FS.chdir('/' + home);
    // `#import` は同じ場所のファイルを読む
    if (importDir) for (const f of m.FS.readdir('/' + importDir))
      if (f.endsWith('.mf')) m.FS.writeFile(f, m.FS.readFile(`/${importDir}/${f}`));
    m.FS.writeFile('main.mf', code);
    const t = performance.now();
    let exit;
    try { exit = m.callMain([tool, ...args, 'main.mf']); }
    catch (e) { if (e?.name !== 'ExitStatus') throw e; exit = e.status; }
    postMessage({ done: true, exit, ms: performance.now() - t });
  } catch (e) {
    const deep = e instanceof RangeError || /stack|memory/i.test(String(e?.message));
    postMessage({ done: true, exit: 1, crash: deep
      ? 'ブラウザで使えるメモリかスタックが足りなくなりました。値を小さくするか、手元の版で試してください。'
      : `内部エラー: ${e?.message ?? e}` });
  }
};
