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

const target=Number(process.argv[2]||9),startDigit=Number(process.argv[3]||0),endDigit=Number(process.argv[4]||9);
if(target<1||target>10||startDigit<0||endDigit>9||startDigit>endDigit)throw Error('invalid digit count or leading range');
const expectedPerDigit=[0,1,4599,671760,17188920,128595600,345144240,355622400,136080000,16329600,362880];
function expected(n){let f=1n;for(let i=1;i<=n;i++)f=f*BigInt(11-i)/BigInt(i);return Number(f)}
function stir(n,k){if(n===0)return k===0?1:0;if(k===0)return 0;return k*stir(n-1,k)+stir(n-1,k-1)}
function fact(n){let f=1;while(n)f*=n--;return f}
if(expected(target)*fact(target)*stir(10,target)!==10*expectedPerDigit[target])throw Error('review count constant '+expected(target)*fact(target)*stir(10,target));
const fullTests=0x3ffff,evenTests=0x15555;
const tab=new Uint32Array(2*1024*1024), testsFor=new Uint32Array(1024);
for(let rr=0;rr<1024;rr++){
 const nine=rr&512;testsFor[rr]=nine?evenTests:fullTests;
 for(let c=0;c<2;c++) for(let S=0;S<1024;S++){
   let t=0;
   for(let d=0;d<9;d++)for(let tail=0;tail<2;tail++){
     if(tail&&nine)continue;
     const req=c? (rr|(1<<d)|(tail?512:0))&~(1<<(d+1))&~(tail?1:0): (nine?rr:rr&~(1<<(tail?9:d)));
     if((req&S)===req)t|=1<<(2*d+tail);
   }
   tab[(rr<<11)|(c<<10)|S]=t;
 }
}
function outMask(n){
 let m=0;for(let i=0;i<10;i++){const q=Math.trunc(n/10);m|=1<<(n-10*q);n=q;}return m;
}
const last=new Uint32Array(18), next=new Uint32Array(18), valid=new Uint8Array(pos);
let lastN=1, n=0,numTests=0,checks=0, fallback=0, widest=0,current=-1;
let subCount=0,minR=0,maxR=0;
const dig=crypto.createHash('sha256'), hdr=Buffer.allocUnsafe(32768); let off=0;
function push(i){hdr.writeUInt32LE(i,off);off+=4;if(off===hdr.length){dig.update(hdr);off=0;}}
function leaf(r,rr){
 if(outMask(r)!==rr)throw Error('independent input count mismatch');
 n++;subCount++;if(subCount===1)minR=r;maxR=r;
 let pending=testsFor[rr],nextN=0,tried=0,poolAt=0,exhaust=0;
 numTests+=pending===evenTests?9:18;
 const offset=rr<<11;
 while(pending){
   let i;
   if(tried<lastN) i=last[tried];
   else if(poolAt<pool.length) i=pool[poolAt++];
   else {if(exhaust===pos)throw Error('no witness for '+JSON.stringify([r,pending]));if(!exhaust)fallback++;i=exhaust++;}
   tried++;const sum=r+all[i],carry=sum>=B,remainder=carry?sum-B:sum;
   let covers=tab[offset|(carry?1024:0)|mask(remainder)]&pending;
   if(!covers)continue;
   const actual=outMask(remainder);if(!valid[i]){const M=all[i];if(M<1e9||M>=B||outMask(M)!==1023)throw Error('invalid addend');valid[i]=1;}
   for(let T=covers;T;T&=T-1){const j=31-Math.clz32(T&-T),d=j>>>1,tail=j&1;for(let x=0,b=1;x<10;x++,b<<=1){
     const h=(rr&b)!==0,needed=carry?(h||x===d||(tail&&x===9))&&x!==d+1&&(!tail||x!==0):h&&((rr&512)||x!==(tail?9:d));
     if(needed&&!(actual&b))throw Error('invalid cover '+JSON.stringify([r,d,tail,i,x]));
   }}
   push(i);push(covers);next[nextN++]=i;pending^=covers;
 }
 checks+=tried;widest=Math.max(widest,tried);
 for(let i=0;i<nextN;i++)last[i]=next[i];lastN=nextN;
}
function visit(p,r,m){
 if(p===10){if(count[m]===target)leaf(r,m);return;}
 if(count[m]+10-p<target)return;
 for(let d=0;d<10;d++){const u=m|1<<d;if(count[u]<=target)visit(p+1,r*10+d,u);}
}
const clock=Date.now(), perDigit=[];
for(let d=startDigit;d<=endDigit;d++){
 current=d;subCount=0;const t0=numTests,c0=checks;
 visit(1,d,1<<d);
 if(subCount!==expectedPerDigit[target])throw Error('wrong suffix count');
 const part={leadingDigit:d,n:subCount,tests:numTests-t0,checks:checks-c0,minR,maxR,elapsedMs:Date.now()-clock};perDigit.push(part);fs.writeFileSync(path.join(__dirname,'A292569_cover_'+target+'_completed_leading_'+d+'.json'),JSON.stringify({...part,fallbackSoFar:fallback,witnessCoverSha256ThroughDigit:dig.copy().update(hdr.subarray(0,off)).digest('hex')},null,2)+'\n');console.log(JSON.stringify(part));
}
const result={scope:'Exhaustive arithmetic replay for indicated classes, not formal Lean checking',target,startDigit,endDigit,n,numTests,checks,fallback,widest,perDigit,witnessCoverSha256:dig.update(hdr.subarray(0,off)).digest('hex'),elapsedMs:Date.now()-clock};
const output=path.join(__dirname,'A292569_cover_'+target+'_'+startDigit+'_'+endDigit+'.json');
fs.writeFileSync(output,JSON.stringify(result,null,2)+'\n');console.log(result);