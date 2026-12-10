'use strict';
const fs=require('node:fs'), crypto=require('node:crypto');
const K=Number(process.argv[2]||20);if(!Number.isSafeInteger(K)||K<1||K>24)throw Error('K must be in 1..24');
const N=2**K, by=Array(K+1).fill(0), classes=new Map();
let member=0;
for (let v=0;v<N;v++){
  let a=v,b=9*v+2,gap=0; 
  for(let k=1;k<=K;k++){
    const pa=a%2,pb=b%2;gap+=pa-pb;a=(pa?3*a+1:a)/2;b=(pb?3*b+1:b)/2;
    if(a===b&&gap===2){member++;const r=v%2**k,id=k+":"+r;
      if(!classes.has(id)){classes.set(id,{k,r,a});by[k]++;}break;
    }
  }
}
const table=[...classes.values()].sort((x,y)=>x.k-y.k||x.r-y.r);
function symbolic(seed,n){
  const init=BigInt(seed);
  let A=1n,C=0n,D=1n;
  for(let j=0;j<n;j++){
    const value=(A*init+C)/D;
    if((A*init+C)%D!==0n)throw Error('non-integer evaluation');
    if(value%2n===1n){A*=3n;C=3n*C+D}
    D*=2n;
  }
  return {A,C,D,value:(A*init+C)/D};
}
let symmember=0;
for(const {k,r,a} of table){
  const p=symbolic(r,k),q=symbolic(9*r+2,k);
  if(p.D!==q.D||p.A!==9n*q.A||p.value!==q.value||p.value!==BigInt(a))throw Error('symbolic affine proof failed');
  for(let t=1;t<k;t++)if(classes.has(t+":"+r%2**t))throw Error('overlapping merger classes');
  symmember+=2**(K-k);
}
if(member!==symmember)throw Error('class cardinalities disagree');
const payload=JSON.stringify(table)+"\n";
fs.writeFileSync('collatz_merger_classes_'+K+'.json',payload);
const out={scope:'Synchronized affine merges for the reduced Collatz map on v and 9v+2; no claim about all v or kernel checking.',depth:K,inputResidues:N,nClasses:table.length,equivalentResidues:member,countsByLeastDepth:by,sha256:crypto.createHash('sha256').update(payload).digest('hex')};
fs.writeFileSync('collatz_merger_summary_'+K+'.json',JSON.stringify(out,null,2)+'\n');console.log(out);
