'use strict';
const crypto=require('node:crypto'),fs=require('node:fs'),path=require('node:path');
const B=1e10,t=100000,full=1023;
const small=new Uint16Array(t);
for(let i=1;i<t;i++)small[i]=(i<10?0:small[Math.floor(i/10)])|(1<<(i%10));
for(let i=0;i<10000;i++)small[i]|=1;
const mask=n=>{const h=Math.floor(n/t);return small[h]|small[n-h*t]};
const count=new Uint8Array(1024);for(let i=1;i<1024;i++)count[i]=1+count[i&(i-1)];
const all=new Float64Array(3265920);let pos=0;
const a=[0,1,2,3,4,5,6,7,8,9];
for(;;){if(a[0])all[pos++]=a.reduce((q,d)=>10*q+d,0);let i=8;while(i>=0&&a[i]>=a[i+1])i--;if(i<0)break;let j=9;while(a[j]<=a[i])j--;[a[i],a[j]]=[a[j],a[i]];for(let l=i+1,r=9;l<r;l++,r--)[a[l],a[r]]=[a[r],a[l]]}
if(pos!==all.length)throw Error('wrong permutation count');
let state=292569;function rnd(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%pos;}
const pool=Uint32Array.from({length:65536},rnd);
const needs=Array.from({length:1024},(_,rr)=>{
 const tests=[];
 for(let d=0;d<9;d++)for(let tail=0;tail<=1;tail++){
   if(tail&&(rr&512))continue;
   tests.push([d,tail,(rr&512)?rr:rr&~(1<<(tail?9:d)),(rr|(1<<d)|(tail?512:0))&~(1<<(d+1))&~(tail?1:0)]);
 }return tests;
});
const last=new Uint32Array(18), valid=new Uint8Array(pos);
const hist=[0,0,0,0,0], digest=crypto.createHash('sha256'), buf=Buffer.allocUnsafe(65536);
let off=0, checked=0,trials=0, fallback=0, previous=0, maxTrials=0;
function hash(i){buf.writeUInt32LE(i,off);off+=4;if(off===buf.length){digest.update(buf);off=0}}
function secondMask(n,len){
 let m=0,left=n;for(let i=0;i<len;i++){const q=Math.trunc(left/10);m|=1<<(left-10*q);left=q;}return m;
}
function validate(r,rr,d,tail,i){
 if(!valid[i]){const m=all[i];if(m>=B||m<1e9||new Set(String(m)).size!==10)throw Error('bad M');valid[i]=1;}
 const n=r+all[i],carry=n>=B,out=secondMask(carry?n-B:n,10);
 for(let x=0,b=1;x<10;x++,b<<=1){
 const has=(rr&b)!==0,needed=carry?(has||x===d||(tail&&x===9))&&x!==d+1&&(!tail||x!==0):has&&((rr&512)||x!==(tail?9:d));
 if(needed&&!(out&b))throw Error('verification error '+JSON.stringify([r,d,tail,i,x]));
 }
}
function leaf(r,rr){
 hist[count[rr]]++;if((hist[4]&0xffffff)===0&&count[rr]===4) console.log(JSON.stringify({hist,checked,trials,fallback}));
 if(secondMask(r,10)!==rr)throw Error('enumeration disagrees with arithmetic');
 for(const [d,tail,needNo,needYes] of needs[rr]){
   function works(i){const n=r+all[i],m=n>=B?needYes:needNo,out=mask(n>=B?n-B:n);return (m&out)===m}
   let i=last[2*d+tail],k=0;
   if(!works(i)) {
    if(works(previous)) i=previous;
    else {while(k<pool.length&&!works(pool[k]))k++;if(k===pool.length){fallback++;i=0;while(i<pos&&!works(i))i++;} else i=pool[k];}
   }
   trials+=k+1;maxTrials=Math.max(maxTrials,k+1);
   if(i===pos)throw Error('no witness '+JSON.stringify([r,d,tail]));
   validate(r,rr,d,tail,i);
   previous=last[2*d+tail]=i;
   hash(i);checked++;
 }
}
function visit(p,r,m){
 if(p===10){leaf(r,m);return;}
 for(let d=0;d<10;d++){const next=m|1<<d;if(count[next]<=4)visit(p+1,10*r+d,next);}
}
const start=Date.now();visit(0,0,0);
console.log(JSON.stringify({elapsedMs:Date.now()-start}));
const expected=[0,10,45990,6717600,210*(4**10-4*3**10+6*2**10-4)];
if(hist.some((x,i)=>x!==expected[i]))throw Error('wrong domain size '+hist);
const result={claim:'All sufficient carry and suffix tests with at most four distinct padded input digits, computational verification only.',hist,checked,trials,fallback,maxTrials,witnessIndexSha256:digest.update(buf.subarray(0,off)).digest('hex')};
fs.writeFileSync(path.join(__dirname,'A292569_four_digits_results.json'),JSON.stringify(result,null,2)+'\n');console.log(result);