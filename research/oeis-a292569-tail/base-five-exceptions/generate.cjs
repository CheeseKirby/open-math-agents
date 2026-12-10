// Generates the exact Lean certificate and an independent, readable witness table.
const fs = require('node:fs');
const path = require('node:path');
function candidates(b) {
  const out = [];
  function go(n, used, d) {
    if (d === b) { out.push(n); return; }
    for (let k = d === 0 ? 1 : 0; k < b; ++k)
      if (!(used & (1 << k))) go(n * b + k, used | (1 << k), d + 1);
  }
  go(0, 0, 0);
  return out;
}
function pandigital(n, b) { return new Set(n.toString(b)).size === b; }
function solve(b) {
  const all = candidates(b);
  return all.map(n => {
    const w = all.find(w => pandigital(n+w,b));
    return {n, w: w ?? null, sum: w === undefined ? null : n+w};
  });
}
if (process.argv.includes('--compare')) {
  for (const b of [3, 5, 7]) {
    const rows = solve(b);
    console.log(JSON.stringify({base: b, candidates: rows.length,
      witnesses: rows.filter(r => r.w !== null).length, exceptions: rows.filter(r => r.w === null)}));
  }
}
const data = solve(5);
if (data.length !== 96 || data.filter(r => r.w === null).map(r => r.n).join(',') !== '1366,1398')
  throw new Error('Unexpected calculation; theorem and source must be reviewed');
const target = process.argv.slice(2).find(x => !x.startsWith('--')) || __dirname;
const witness = new Map(data.map(r => [r.n, r.w]));
const template = fs.readFileSync(path.join(__dirname,'BaseFiveComplete.lean.in'),'utf8');
const lean = template.replace(/@ROWS_(\d\d)@/g,(_,b) => {
  const offset = Math.floor(Number(b)/5)*625 + (Number(b)%5)*125;
  const row = Array.from({length:125},(_,k) => witness.get(offset+k) ?? 0);
  return row.some(w => w!==0) ? row.join(',') : '';
});
fs.mkdirSync(target,{recursive:true});
fs.writeFileSync(path.join(target,'BaseFiveComplete.lean'),lean);
fs.writeFileSync(path.join(target,'witnesses.json'),JSON.stringify(data,null,2)+'\n');