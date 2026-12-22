const $ = id => document.getElementById(id);
const code = $('code'), out = $('out'), status = $('status');
const { tools, examples } = await (await fetch('examples.json')).json();

for (const [name, t] of Object.entries(tools)) $('tool').add(new Option(`${name}（${t.label}）`, name));
let group, last;
examples.forEach((e, i) => {
  if (e.group !== last) { group = document.createElement('optgroup'); group.label = last = e.group; $('example').append(group); }
  group.append(new Option(e.title, i));
});

// `--native` があるのは ludep だけ
const native = () => $('tool').value === 'ludep' && $('native').checked;
const showNative = () => { $('native-label').hidden = $('tool').value !== 'ludep'; };
$('tool').onchange = showNative;

let current = 0, worker = null, wasm = null;

function load(i) {
  current = i;
  const e = examples[i];
  $('example').value = i; $('tool').value = e.tool; $('note').textContent = e.note;
  $('native').checked = !!e.native; showNative();
  code.value = e.code; code.scrollTop = 0;
}

// リンク: e=例の名前、t=コマンド、p=プログラム、n=--native
const pack = s => btoa(String.fromCharCode(...new TextEncoder().encode(s))).replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/, '');
const unpack = s => new TextDecoder().decode(Uint8Array.from(atob(s.replaceAll('-', '+').replaceAll('_', '/')), c => c.charCodeAt(0)));
function fromHash() {
  const h = new URLSearchParams(location.hash.slice(1));
  const i = examples.findIndex(e => e.id === h.get('e'));
  load(i < 0 ? 0 : i);
  if (h.has('p')) try {
    code.value = unpack(h.get('p'));
    if (tools[h.get('t')]) $('tool').value = h.get('t');
    $('note').textContent = '共有されたプログラム';
  } catch { status.textContent = 'リンクの中身を読めませんでした'; }
  if (h.has('n')) $('native').checked = h.get('n') === '1';
  showNative();
}
$('share').onclick = async () => {
  const h = new URLSearchParams({ e: examples[current].id });
  if (code.value !== examples[current].code || $('tool').value !== examples[current].tool) {
    h.set('t', $('tool').value); h.set('p', pack(code.value));
  }
  if (native() !== !!examples[current].native) h.set('n', +native());
  history.replaceState(null, '', '#' + h);
  try { await navigator.clipboard.writeText(location.href); status.textContent = 'コピーしました'; }
  catch { status.textContent = 'アドレス欄のリンクを使ってください'; }
};

function jump(line, col) {
  const lines = code.value.split('\n');
  const at = lines.slice(0, line - 1).reduce((n, l) => n + l.length + 1, 0) + [...(lines[line - 1] ?? '')].slice(0, col - 1).join('').length;
  code.focus(); code.setSelectionRange(at, at + 1);
  code.scrollTop = (line - 5) * parseFloat(getComputedStyle(code).lineHeight);
}
function show({ err, text }) {
  const row = document.createElement('span');
  row.className = err ? 'err' : text.startsWith('?- ') ? 'query' : '';
  // `main.mf:4:1:` や `16:12:` は、押すとその場所へ
  text = text.replace(/^main\.mf:\s?/, '');
  const m = text.match(/^(.*?)\b(\d+):(\d+)(?=: )/);
  if (m) {
    const b = document.createElement('button');
    b.className = 'pos'; b.textContent = `${m[2]}:${m[3]}`; b.onclick = () => jump(+m[2], +m[3]);
    row.append(m[1], b, text.slice(m[0].length) + '\n');
  } else row.append(text + '\n');
  out.append(row);
}
function finish(text) {
  worker?.terminate(); worker = null;
  $('run').disabled = false; $('stop').hidden = true; status.textContent = text;
}
function run() {
  if (!wasm || worker) return;
  out.textContent = ''; status.textContent = '実行しています…';
  $('run').disabled = true; $('stop').hidden = false;
  const tool = $('tool').value, w = worker = new Worker('worker.js', { type: 'module' });
  let rows = 0;
  w.onmessage = ({ data }) => {
    if (w !== worker) return;
    if (data.done) {
      if (data.crash) show({ err: true, text: data.crash });
      finish(data.crash ? '止まりました' : `${data.ms < 1 ? '1 未満' : Math.round(data.ms)} ミリ秒${data.exit ? '（エラーか失敗あり）' : ''}`);
    } else if (++rows <= 5000) show(data);
    else if (rows === 5001) show({ err: true, text: '（5000 行を超えたので、ここから先は表示しません）' });
  };
  w.onerror = e => { show({ err: true, text: `内部エラー: ${e.message}` }); finish('止まりました'); };
  w.postMessage({ wasm, tool, args: native() ? ['--native'] : [], home: tools[tool].home, importDir: examples[current].tool === tool ? examples[current].dir : tools[tool].dir, code: code.value });
}
$('run').onclick = run;
$('stop').onclick = () => finish('止めました');
$('example').onchange = () => { load(+$('example').value); history.replaceState(null, '', '#e=' + examples[current].id); run(); };
addEventListener('hashchange', fromHash);
addEventListener('keydown', e => { if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') { e.preventDefault(); run(); } });
for (const k of ['⇓', '⊢', '⇒', '→', 'Γ', '∅', '----------------']) {
  const b = document.createElement('button');
  b.textContent = k.length > 1 ? '横線' : k;
  b.onclick = () => { code.setRangeText(k, code.selectionStart, code.selectionEnd, 'end'); code.focus(); };
  $('keys').append(b);
}

fromHash();
try {
  const r = await fetch('tprolog.wasm');
  if (!r.ok) throw new Error(r.status);
  wasm = await WebAssembly.compile(await r.arrayBuffer());
  status.textContent = navigator.platform?.startsWith('Mac') ? '⌘ + Enter でも実行できます' : 'Ctrl + Enter でも実行できます';
  $('run').disabled = false;
  run();
} catch (e) { status.textContent = `読み込めませんでした（${e.message}）`; }
