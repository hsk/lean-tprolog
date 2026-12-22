// web/dist の版と手元の版で、ページの例の出力が同じかを比べる: node web/test.mjs
import { readFileSync, readdirSync, copyFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const { default: create } = await import(join(root, 'web/dist/tprolog.mjs'));
const { tools, examples } = JSON.parse(readFileSync(join(root, 'web/dist/examples.json')));

async function web(e) {
  const out = [], err = [];
  const m = await create({ print: s => out.push(s), printErr: s => err.push(s) });
  const home = '/' + tools[e.tool].home;
  m.FS.mkdirTree(home); m.FS.chdir(home);
  if (e.dir) for (const f of m.FS.readdir('/' + e.dir))
    if (f.endsWith('.mf')) m.FS.writeFile(f, m.FS.readFile(`/${e.dir}/${f}`));
  m.FS.writeFile('main.mf', e.code);
  let exit;
  try { exit = m.callMain([e.tool, 'main.mf']); }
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

let bad = 0;
for (const e of examples) {
  const a = await web(e), b = native(e), ok = JSON.stringify(a) === JSON.stringify(b);
  console.log(`${ok ? '✓' : '✗'} ${e.id}（${a.out.length + a.err.length} 行）`);
  if (!ok) { bad++; console.log('  web:', JSON.stringify(a).slice(0, 400), '\n  手元:', JSON.stringify(b).slice(0, 400)); }
}
console.log(`${examples.length} 個中 ${bad} 個が違う`);
process.exit(bad ? 1 : 0);
