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


const F=Array(10).fill(1);for(let i=1;i<10;i++)F[i]=i*F[i-1];
const FULLTESTS=0x3ffff,EVEN=0x15555,done=new Map(),table=[];
function required(rr,out,carry){
 let C=0;
 for(let d=0;d<9;d++)for(let t=0;t<2;t++){
  if(t&&(rr&512))continue;
  const need=carry?(rr|(1<<d)|(t?512:0))&~(1<<(d+1))&~(t?1:0):((rr&512)?rr:rr&~(1<<(t?9:d)));
  if((out&need)===need)C|=1<<(2*d+t);
 }return C;
}
function digits(n){let a=[];for(let j=0;j<10;j++){a.push(n%10);n=Math.floor(n/10);}return a;}
function decimal(a){let n=0;for(let j=9;j>=0;j--)n=10*n+a[j];return n;}
function bitmask(a){let m=0;for(let d of a)m|=1<<d;return m;}
function bucket(r,M){const a=digits(r),b=digits(M),pos=[[],[],[],[]],vals=[[],[],[],[]];let c=0,carry=0;
 for(let i=0;i<10;i++){const co=(a[i]+b[i]+c)>=10?1:0,k=c|(co<<1);carry|=co<<i;c=co;if(i<9){pos[k].push(i);vals[k].push(a[i]);}}
 let orbit=1;for(let k=0;k<4;k++){let ct=new Uint8Array(10);orbit*=F[vals[k].length];for(let x of vals[k])ct[x]++;for(let v of ct)orbit/=F[v];}
 return {a,b,pos,vals,orbit,carry,c};
}
function permutations(a,visit){const d=Array.from(a).sort((x,y)=>x-y);for(;;){visit(d);let i=d.length-2;while(i>=0&&d[i]>=d[i+1])i--;if(i<0)break;
 let j=d.length-1;while(d[j]<=d[i])j--;[d[i],d[j]]=[d[j],d[i]];for(let l=i+1,r=d.length-1;l<r;l++,r--)[d[l],d[r]]=[d[r],d[l]];}}
function apply(bk,rr,maskC){
 const R=bk.a.slice(),D=bk.b.slice();let n=0,newT=0;
 function level(g){
  if(g===4){
   const r=decimal(R),M=decimal(D),tot=r+M,c=tot>=B,lo=c?tot-B:tot;
   const got=required(bitmask(digits(r)),bitmask(digits(lo)),c);
   if(c!==!!bk.c||M<1e9||M>=B||bitmask(digits(M))!==1023||rr!==bitmask(R)||(got&maskC)!==maskC)throw Error('transfer invalid');
   const before=done.get(r)||0;newT+=count[(before^((before|maskC)))&1023]+count[(before^((before|maskC)))>>10];done.set(r,before|maskC);n++;return;
  }
  const p=bk.pos[g];permutations(bk.vals[g],d=>{
   let used=0;
   for(let i=0;i<p.length;i++){let j=0;while(j<p.length&&(bk.a[p[j]]!==d[i]||used&(1<<j)))j++;
    if(j===p.length)throw Error('no bucket match');used|=1<<j;R[p[i]]=d[i];D[p[i]]=bk.b[p[j]];}
   level(g+1);
  });
 }
 level(0);if(n!==bk.orbit)throw Error('orbit cardinality');return newT;
}
let total=0, num=0, covered=0, minOrbit=1e9,maxOrbit=0, fallback=0;
const pop=z=>count[z&1023]+count[z>>10];
function leaf(r,rr){num++;if(num%500000===0)console.log(JSON.stringify({num,covered,rows:table.length}));const full=(rr&512)?EVEN:FULLTESTS;total+=pop(full);
 while(((done.get(r)||0)&full)!==full){
  const prev=done.get(r)||0,miss=full&~prev,bit=miss&-miss;
  let chosen=null,score=-1,mFound=0;
  function tryOne(i){
   const M=all[i],sum=r+M,c=sum>=B,C=required(rr,mask(c?sum-B:sum),c);
   if(!(C&bit))return false; const bk=bucket(r,M), value=bk.orbit*pop(C&miss);
   if(value>score){chosen={M,C,bk};score=value;}return true;
  }
  for(let i=0;i<pool.length&&mFound<12;i++)if(tryOne(pool[i]))mFound++;
  if(!chosen){fallback++;for(let i=0;i<pos;i++)if(tryOne(i))break;}
  if(!chosen)throw Error('no seed witness');
  const {M,C,bk}=chosen,gained=apply(bk,rr,C);
  if(!gained)throw Error('no progress');covered+=gained;minOrbit=Math.min(minOrbit,bk.orbit);maxOrbit=Math.max(maxOrbit,bk.orbit);
  table.push([r,M,bk.carry,C,bk.orbit,gained]);
 }
}
function walk(p,r,rr){
 if(p===10){leaf(r,rr);return;}
 for(let d=0;d<10;d++){const q=rr|1<<d;if(count[q]<=3)walk(p+1,10*r+d,q);}
}
walk(0,0,0);
if(num!==6763600||done.size!==num||total!==103524489||covered!==total)throw Error('bad coverage cardinality:'+JSON.stringify({num,total,covered,actual:done.size}));
const path1=path.join(__dirname,'A292569_three_digit_orbit_cases.json'),content=JSON.stringify(table)+'\n';
fs.writeFileSync(path1,content);
const stats={scope:'Exhaustive arithmetic orbit-transfer proof-of-concept for padded suffixes with at most three distinct digits; no complete Lean claim.',
 suffixes:num,tests:total,representativeWitnessRows:table.length,minOrbit,maxOrbit,fallback,
 sha256:crypto.createHash('sha256').update(content).digest('hex')};
fs.writeFileSync(path.join(__dirname,'A292569_three_digit_orbit_stats.json'),JSON.stringify(stats,null,2)+'\n');console.log(stats);