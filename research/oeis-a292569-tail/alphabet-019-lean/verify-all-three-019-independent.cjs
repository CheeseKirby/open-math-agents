'use strict';
const assert=require('node:assert/strict');const A=[0,1,9],sorted='0123456789';
const base=10**10,has=(s,t)=>[...t].every(x=>s.includes(x));
const suffixes=k=>{let a=[''];for(let i=0;i<k;i++)a=a.flatMap(s=>A.map(d=>s+d));return a;};
const req=(d,t)=>[...new Set([...A,d,...(t?[9]:[])])].filter(w=>w!==d+1&&(!t||w!==0)).sort().join('');
const all=[...new Set(Array.from({length:18},(_,i)=>req(i>>1,i%2)))],masks=all.filter(x=>!all.some(s=>x!==s&&has(s,x)));
function prepare(k, targets, permitted) {
 const P=10**k,out=Array.from({length:P},(_,i)=>String(i).padStart(k,'0')),table=new Map();
 for(const mask of targets){
 const results=out.filter(s=>has(s,mask)).map(Number);
 for(const x of suffixes(k)){
  for(const y of results){const low=out[(P+y-Number(x))%P];if(new Set(low).size!==k)continue;
   const unused=[...sorted].filter(c=>!low.includes(c)),lead=unused.find(c=>permitted(Number(c)));if(lead==null)continue;
   const m=lead+unused.filter(c=>c!==lead).join('')+low;assert.equal([...m].sort().join(''),sorted);
   table.set(mask+':'+x,Number(m));break;
  }
  assert(table.has(mask+':'+x));
 }
 }
 return table;
}
const low=prepare(4,['019'],d=>1<=d&&d<=7),hi=prepare(5,masks,d=>d>=1);
let total=0,full=0,clauses=0,noNine=0;
for(const r of suffixes(10)){
 const n=Number(r),sup=[...new Set([...r].map(Number))],high=r[0]==='9';total++;noNine+=Number(!r.includes('9'));full+=Number(sup.length===3);
 for(let d=0;d<9;d++)for(const tail of [false,true]){
  if(tail&&r.includes('9'))continue;
  const need=high?req(d,tail):'019', mask=high?masks.find(s=>has(s,need)):'019',m=(high?hi:low).get(mask+':'+r.slice(high?-5:-4));
  assert(m);assert.equal(n+m>=base,high);
  assert(has(String((n+m)%base).padStart(10,'0'),need));clauses++;
 }
}
assert.equal(total,59049);assert.equal(full,55980);assert.equal(clauses,540657);assert.equal(noNine,1024);
console.log(JSON.stringify({total,full,clauses,noNine,lowSuffixes:low.size,highMaskSuffixes:hi.size}));