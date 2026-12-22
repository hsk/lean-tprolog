// web/dist の版と手元の版で、ページの例の出力が同じかを比べる（ludep は `--native` でも）: node web/test.mjs
import { readFileSync, readdirSync, copyFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const { default: create } = await import(join(root, 'web/dist/tprolog.mjs'));
const { tools, examples } = JSON.parse(readFileSync(join(root, 'web/dist/examples.json')));

async function web(e, args = []) {
  const out = [], err = [];
  const m = await create({ print: s => out.push(s), printErr: s => err.push(s) });
  const home = '/' + tools[e.tool].home;
  m.FS.mkdirTree(home); m.FS.chdir(home);
  if (e.dir) for (const f of m.FS.readdir('/' + e.dir))
    if (f.endsWith('.mf')) m.FS.writeFile(f, m.FS.readFile(`/${e.dir}/${f}`));
  m.FS.writeFile('main.mf', e.code);
  let exit;
  try { exit = m.callMain([e.tool, ...args, 'main.mf']); }
  catch (x) { if (x?.name !== 'ExitStatus') return { exit: String(x), out, err }; exit = x.status; }
  return { exit, out, err };
}
function native(e) {
  const dir = mkdtempSync(join(tmpdir(), 'tprolog-'));
  try {
    if (e.dir) for (const f of readdirSync(join(root, e.dir)))
      if (f.endsWith('.mf')) copyFileSync(join(root, e.dir, f), join(dir, f));
    writeFileSync(join(dir, 'main.mf'), e.code);
    const r = spawnSync(join(root, tools[e.tool].home, '.lake/build/bin', e.tool), ['main.mf'], { cwd: dir, encoding: 'utf8' });
    const lines = s => s === '' ? [] : s.replace(/\n$/, '').split('\n');
    return { exit: r.status, out: lines(r.stdout), err: lines(r.stderr) };
  } finally { rmSync(dir, { recursive: true }); }
}

// 選択点を使う問い合わせ。大きい `fib` は、既定の実行系ではブラウザのスタックが足りないので `--native` だけ
const read = f => readFileSync(join(root, f), 'utf8');
const big = read('lean-union-dependent/examples/fib.mf').replace('fib[15', 'fib[25');
examples.push({ id: 'search', tool: 'ludep', code: read('web/tests/search.mf') },
  { id: 'fib25', tool: 'ludep', code: big, only: [['--native']] });

let bad = 0, runs = 0;
// `--native` のモジュールが動かなければ既定の実行系に戻って、出力は同じになる。動いた問い合わせの数も調べる
let ran = 0;
const Instance = WebAssembly.Instance;
WebAssembly.Instance = function (m, imports) {
  const { exports } = new Instance(m, imports);
  return { exports: Object.fromEntries(Object.entries(exports).map(([k, f]) =>
    [k, k[0] === 'q' ? () => { f(); ran++; } : f])) };
};
for (const e of examples) {
  const b = native(e);
  for (const args of e.only ?? (e.tool === 'ludep' ? [[], ['--native']] : [[]])) {
    ran = 0;
    const a = await web(e, args), same = JSON.stringify(a) === JSON.stringify(b);
    const ok = same && ran === (args.length ? e.code.match(/^\?- /gm)?.length ?? 0 : 0);
    console.log(`${ok ? '✓' : '✗'} ${[e.id, ...args].join(' ')}（${a.out.length + a.err.length} 行${args.length ? `、WebAssembly で ${ran} 問` : ''}）`);
    runs++;
    if (!ok) { bad++; console.log('  web:', JSON.stringify(a).slice(0, 400), '\n  手元:', JSON.stringify(b).slice(0, 400)); }
  }
}
console.log(`${runs} 回中 ${bad} 回が違う`);
process.exit(bad ? 1 : 0);
