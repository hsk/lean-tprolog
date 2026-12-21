// 台本の文章を chibi-tts で WAV にする（chibi-yomi が読みとアクセントを決める）。
//   node speak.mjs 声（yamato か mio） < [{"text": "...", "out": "1.wav"}, ...]
// 読みは標準出力に出るので、読み間違いを見つけられる。初めて使う時に、モデル（約 10 MB）を取ってくる。
import { readFileSync, writeFileSync } from "node:fs";
import { load } from "chibi-runtime/tts";

const voice = process.argv[2] ?? "yamato";
const speaker = await load("chibi-tts");
for (const { text, out } of JSON.parse(readFileSync(0, "utf8"))) {
  const { audio, sampleRate, phonemes } = speaker.speak(text, { voice });
  const wav = Buffer.alloc(44 + audio.length * 2);
  wav.write("RIFF", 0); wav.writeUInt32LE(36 + audio.length * 2, 4); wav.write("WAVEfmt ", 8);
  wav.writeUInt32LE(16, 16); wav.writeUInt16LE(1, 20); wav.writeUInt16LE(1, 22);
  wav.writeUInt32LE(sampleRate, 24); wav.writeUInt32LE(sampleRate * 2, 28);
  wav.writeUInt16LE(2, 32); wav.writeUInt16LE(16, 34);
  wav.write("data", 36); wav.writeUInt32LE(audio.length * 2, 40);
  audio.forEach((x, i) => wav.writeInt16LE(Math.round(Math.max(-1, Math.min(1, x)) * 32767), 44 + i * 2));
  writeFileSync(out, wav);
  for (const p of phonemes) console.log(JSON.parse(speaker.reader.read(p.sentence)).tokens);
}
