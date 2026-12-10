'use strict';
const crypto=require('node:crypto'),fs=require('node:fs'),path=require('node:path');
const B=1e10,t=100000,full=1023;
const small=new Uint16Array(t);
for(let i=1;i<t;i++)small[i]=(i<10?0:small[Math.floor(i/10)])|(1<<(i%10));
for(let i=0;i<10000;i++)small[i]|=1;
const mask=n=>{const h=Math.floor(n/t);return small[h]|small[n-h*t]};
const all=new Float64Array(3265920);let pos=0;
const a=[0,1,2,3,4,5,6,7,8,9];
for(;;){if(a[0])all[pos++]=a.reduce((q,d)=>10*q+d,0);let i=8;while(i>=0&&a[i]>=a[i+1])i--;if(i<0)break;let j=9;while(a[j]<=a[i])j--;[a[i],a[j]]=[a[j],a[i]];for(let l=i+1,r=9;l<r;l++,r--)[a[l],a[r]]=[a[r],a[l]]}
if(pos!==all.length)throw Error('wrong permutation count');
let state=292569;function rnd(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%pos;}
const pool=Uint32Array.from({length:65536},rnd);


const limits=[...Array(9).keys()];
const R=new Float64Array(3628800);let kR=0; const b=[0,1,2,3,4,5,6,7,8,9];
for(;;){R[kR++]=b.reduce((q,d)=>10*q+d,0);let i=8;while(i>=0&&b[i]>=b[i+1])i--;if(i<0)break;let j=9;while(b[j]<=b[i])j--;[b[i],b[j]]=[b[j],b[i]];for(let l=i+1,r=9;l<r;l++,r--)[b[l],b[r]]=[b[r],b[l]]}
if(kR!==R.length)throw Error('invalid coverage domain');
const cache=new Uint32Array(9), hist=Array(10).fill(0);
let tests=0,attempts=0,fallback=0,failed=[],worst=0,previous=0;
function arithmeticMask(n){let mask=0;for(let i=0;i<10;i++){const q=Math.trunc(n/10);mask|=1<<(n-10*q);n=q;}return mask}
const V=new Uint8Array(pos),digest=crypto.createHash('sha256'), buf=Buffer.allocUnsafe(65536);let off=0;
for(let j=0;j<R.length;j++){
 const r=R[R.length-j-1];if(arithmeticMask(r)!==full)throw Error('invalid input');hist[Math.floor(r/1e9)]++;
 for(let d of limits){
  function works(i){const s=r+all[i];return s<B ? mask(s)===full : (mask(s-B)|(1<<(d+1)))===full;}
  let k=0,idx=cache[d];
  if(!works(idx)){if(works(previous))idx=previous;else {while(k<pool.length&&!works(pool[k]))k++;if(k===pool.length){fallback++;idx=0;while(idx<pos&&!works(idx))idx++;}else idx=pool[k];}}
  if(idx===pos){failed.push([r,d]);console.error('exact failure',r,d);if(failed.length===8)break;}
  else {
   const M=all[idx],sum=r+M,cc=sum>=B;
   if(!V[idx]){if(M<1e9||M>=B||new Set(String(M)).size!==10)throw Error('bad M');V[idx]=1;}
   const m=arithmeticMask(cc?sum-B:sum);
   const needed=cc?full&~(1<<(d+1)):full;
   if((m&needed)!==needed)throw Error('bad verifier');
   previous=cache[d]=idx;
   buf.writeUInt32LE(idx,off);off+=4;if(off===buf.length){digest.update(buf);off=0;}
  }
  tests++;attempts+=k+1;worst=Math.max(worst,k+1);
 }
 if(failed.length>=8)break;
 if((j&262143)===262143)console.log(JSON.stringify({j:j+1,tests,fallback,worst}));
}
if(!failed.length&&hist.some(x=>x!==362880))throw Error('incorrect width-ten count');
const result={domain:'All width-ten padded suffixes containing each digit once',hist,tests,attempts,fallback,worst,failed,witnessIndexSha256:digest.update(buf.subarray(0,off)).digest('hex')};console.log(result);
fs.writeFileSync(path.join(__dirname,'A292569_ten_distinct_results.json'),JSON.stringify(result,null,2)+'\n');