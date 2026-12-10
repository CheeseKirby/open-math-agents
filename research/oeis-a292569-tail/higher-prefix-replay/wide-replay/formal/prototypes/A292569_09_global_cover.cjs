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


const R=new Float64Array(1024);for(let q=0;q<1024;q++)for(let j=0;j<10;j++)if(q&(1<<j))R[q]+=9*10**j;
const countMask=x=>count[x&1023]+count[x>>10];
function want(r,s){
 const rr=mask(r),c=s>=B,out=mask(c?s-B:s);let res=0;
 for(let d=0;d<9;d++)for(let t=0;t<=1;t++){
  if(t&&(rr&512))continue;
  const n=c?(rr|1<<d|(t?512:0))&~(1<<(d+1))&~(t?1:0):((rr&512)?rr:rr&~(1<<(t?9:d)));
  if((out&n)===n)res|=1<<(2*d+t);
 }return res;
}
const indices=[...new Set(pool.slice(0,16384))], covers=new Uint32Array(indices.length*1024);
for(let z=0;z<indices.length;z++){let M=all[indices[z]];for(let r=0;r<1024;r++)covers[z*1024+r]=want(R[r],R[r]+M);}
const remainder=Uint32Array.from({length:1024},(_,r)=>r?0x15555:0x3ffff),choice=[];
let n=9*1023+18;
while(n){
 let best=0,pick=-1;
 for(let i=0;i<indices.length;i++){let z=0;for(let r=0;r<1024;r++)z+=countMask(remainder[r]&covers[i*1024+r]);if(z>best){best=z;pick=i;}}
 if(pick<0)throw Error('insufficient sample pool');
 for(let r=0;r<1024;r++)remainder[r]&=~covers[pick*1024+r];
 n-=best;choice.push([all[indices[pick]],best]);
}
const checked=choice.reduce((x,a)=>x+a[1],0), expected=9*1023+18;
function vmask(s){let m=0;for(const d of s)m|=1<<Number(d);return m}
for(let r=0;r<1024;r++){
 const R0=R[r],M0=vmask(String(R0).padStart(10,'0')),nine=M0&512;
 for(let d=0;d<9;d++)for(let t=0;t<2;t++){
  if(t&&nine)continue;
  if(!choice.some(([M])=>{
   if(M<1e9||M>=B||vmask(String(M))!==1023)return false;
   const N=R0+M,S=vmask(String(N%B).padStart(10,'0'));
   for(let x=0;x<10;x++){const has=M0&(1<<x),needed=N<B?has&&(nine||x!==(t?9:d)):(has||x===d||(t&&x===9))&&x!==d+1&&(!t||x!==0);
    if(needed&&!(S&(1<<x)))return false;}return true;
  }))throw Error('false witness in independent replay '+r+':'+d+':'+t);
 }
}
if(checked!==expected)throw Error('wrong coverage');
const result={scope:'All 1024 padded width-ten suffixes with digits among 0 and 9, computational global witness cover for the H2 sufficient masks.',checked,choice};
fs.writeFileSync(path.join(__dirname,'A292569_09_global_witnesses.json'),JSON.stringify(result,null,2)+'\n');console.log(result);