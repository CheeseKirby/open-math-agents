// Exact witness search for specified carry patterns on a ten-digit input permutation.
// Array r is in little-endian order.
"use strict";
const all=(1<<10)-1, BITS=Array.from({length:10},(_,i)=>1<<(2*i));
const cache=new Map(), stats=new Map();
const starts=[5,6];
let patterns=[992,960,496,248,124,62,31]; // runs ending at MSD first; other runs length five
for(let c=0;c<1024;c++){let n=0;for(let b=c;b;b&=b-1)n++;if((c&512)?n==4||n==5:n==5)if(!patterns.includes(c))patterns.push(c);}
let allpat=patterns.slice();
function key(r,c){
 let a=0;for(let i=0;i<10;i++)a+=BITS[r[i]]*((((c<<1)>>i)&1)+2*((c>>i)&1));
 return a*10+r[9];}
function solve(r,c,K){
 let f=cache.get(K);if(f!==undefined)return f;
 let cnt=0;for(let b=c;b;b&=b-1)cnt++;
 let dbl=c&512?(cnt==5?0:9):-1, allowed=dbl<0?all:all&~2;
 let rows=[];
 for(let i=0;i<10;i++){
  let cin=i?(c>>(i-1))&1:0,cout=(c>>i)&1, pairs=[];
  for(let m=0;m<10;m++){let z=r[i]+m+cin-10*cout;if(z<0||z>9||i==9&&(m==0||dbl<0&&z==0)||!(allowed & 1<<z))continue;pairs.push([1<<m,1<<z,m,z])}
  if(!pairs.length){cache.set(K,false);return false}
  rows.push([r[i],pairs]);
 }
 rows.sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);let ds=Array(10).fill(0);
 function go(i,mused,zused,dused){
   if(i==10)return true;
   let [d,ps]=rows[i];
   for(let [mb,zb,m,z] of ps){if(mused&mb)continue;if((zused&zb)&&(z!=dbl||dused))continue;
   ds[d]=m;if(go(i+1,mused|mb,zused|zb,dused||!!(zused&zb)))return true}
   return false;
 }
 let res=go(0,0,0,false)?ds.slice():false;cache.set(K,res);return res;
}
let seed=9187291;function rnd(){return ((seed=Math.imul(seed,1664525)+1013904223|0)>>>0)/4294967296}
function test(r,limit){for(let j=0;j<limit;j++){let c=patterns[j],k=key(r,c);if(solve(r,c,k)){stats.set(j,(stats.get(j)||0)+1);return j;}}return -1}
let bad=0,n=0,ex=[],goodKeys=new Set(),badKeys=new Set();let order=[0,1,4,2,3,5,6,128,7,25,59,131,16,8,26,9,60,11];patterns=[...new Set([...order.map(i=>patterns[i]),...patterns])];function enumerate(r,mask){if(r.length==10){if(!r[9])return;n++;let j=test(r,patterns.length);if(j<0){bad++;if(ex.length<10)ex.push(r.slice().reverse().join(''))}else {let K=key(r,patterns[j]);goodKeys.add(K);let ds=cache.get(K);let R=+r.slice().reverse().join(''),m=+r.slice().reverse().map(d=>ds[d]).join('');if(m<1e9||m>=1e10||new Set(String(m)).size!=10||new Set(String(R+m)).size!=10)throw new Error('bad numeric witness '+JSON.stringify([r,m,R+m,K]));}return}for(let d=0;d<10;d++)if(!(mask>>d&1)&&(r.length!=9||d)){r.push(d);enumerate(r,mask|1<<d);r.pop()}}enumerate([],0);let table=Buffer.alloc(goodKeys.size*8),idx=0;for(let K of [...goodKeys].sort((a,b)=>a-b)){let ds=cache.get(K),rank=0,A=[0,1,2,3,4,5,6,7,8,9];for(let m of ds){rank=rank*A.length+A.indexOf(m);A.splice(A.indexOf(m),1)}table.writeUInt32LE(K,idx++*8);table.writeUInt32LE(rank,(idx-1)*8+4)}require('fs').writeFileSync('maskclasses.u32le',table);console.log(JSON.stringify({n,bad,ex,cache:cache.size,goodKeys:goodKeys.size,successes:[...stats].sort((a,b)=>a[0]-b[0]),patterns:patterns.slice(0,40)}));
