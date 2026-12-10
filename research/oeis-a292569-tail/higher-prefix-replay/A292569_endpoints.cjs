'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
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
const pool=Uint32Array.from({length:65536},rnd);const tests=[];
const blocks=[[0,49999],[B-50000,B-1]];
let maxTrials=0, checks=0, fail=[], hitReuse=0, last=new Uint32Array(18), prev=0;
for (const [lo,hi] of blocks) for(let r=lo;r<=hi;r++){
 const rr=mask(r),nine=!!(rr&512);
 for(let pivot=0;pivot<9;pivot++) for(let tail=0;tail<=1;tail++){
   if(tail&&nine)continue;
   const needNo=nine?rr:rr&~(1<<(tail?9:pivot));
   const needYes=(rr|(1<<pivot)|(tail?512:0))&~(1<<(pivot+1))&~(tail?1:0);
   function works(i){const n=r+all[i],m=n>=B?needYes:needNo,out=mask(n>=B?n-B:n);return (m&out)===m}
   let i=last[2*pivot+tail],k=0;
   if(works(i))hitReuse++;
   else if(works(prev))i=prev;
   else {while(k<pool.length&&!works(pool[k]))k++;if(k===pool.length){i=0;while(i<pos&&!works(i))i++;} else i=pool[k];}
   checks+=k+1;maxTrials=Math.max(maxTrials,k+1);
   if(i===pos){fail.push([r,pivot,tail]);continue}
   prev=last[2*pivot+tail]=i;
   tests.push(i);
 }
}
const maskText=s=>{let z=0;for(const c of s)z|=1<<Number(c);return z};
let check=0;for(const [lo,hi] of blocks)for(let r=lo;r<=hi;r++){
 const rr=new Set(String(r).padStart(10,'0'));const nine=rr.has('9');
 for(let d=0;d<9;d++)for(let tail=0;tail<=1;tail++){
 if(nine&&tail)continue;
 const M=all[tests[check++]];if(!(M<B&&M>=1e9&&maskText(String(M))===full))throw Error('bad M '+r);
 const S=new Set(String((r+M)%B).padStart(10,'0'));
 for(let x=0;x<10;x++){
 const has=rr.has(String(x)),needed=r+M<B?(has&&(nine||x!==(tail?9:d))):((has||x===d||(tail&&x===9))&&x!==d+1&&(!tail||x!==0));
 if(needed&&!S.has(String(x)))throw Error('bad suffix witness '+JSON.stringify({r,d,tail,M,x}));
 }
 }
}
const buf=Buffer.alloc(check*4);for(let i=0;i<check;i++)buf.writeUInt32LE(tests[i],i*4);
const result={claim:'Sufficient carry and suffix tests restricted to both endpoints, exact computational replay, not a Lean proof.',blocks,check,checks,maxTrials,hitReuse,fail,bytes:buf.length,sha256:crypto.createHash('sha256').update(buf).digest('hex')};
if(check!==tests.length||fail.length)throw Error('incomplete certificate');
const out=path.join(__dirname,'A292569_endpoints');fs.writeFileSync(out+'_witnesses.u32le',buf);fs.writeFileSync(out+'_results.json',JSON.stringify(result,null,2)+'\n');console.log(result);