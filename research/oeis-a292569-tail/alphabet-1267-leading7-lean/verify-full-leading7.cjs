const assert=require('node:assert/strict');
const A=[1,2,6,7], B=1e10, selection=[0,1,1,1,1,1,1,1,2,2,3,3,1,1,1,1,4,4];
const plan={"a":{"basis":[7612,6127,6712,2761,6217,7261,1267,7126,6172,2167,1762,2176,7621,1276],"missing":[1111,1116,1161,1611,1667,1677,2111,2217,6111,6112,6121,6211,6611,7111,7717]},"b":{"basis":[62371,61237,60721,20167,61720,21367,26170,71236,63712,67123],"missing":[11111,21111,61111,66111]},"c":{"basis":[203167,618207,271360,132067,210367],"missing":[111111,211111,611111]},"d":[{"basis":[1267],"missing":[]},{"basis":[912367],"missing":[]},{"basis":[124679],"missing":[611111]},{"basis":[123579],"missing":[]},{"basis":[12678],"missing":[]}]};
const masks=[(1<<0)|(1<<2)|(1<<6)|(1<<7),[1,2,3,6,7,9],[1,2,4,6,7,9],[1,2,5,7,9],[1,2,6,7,8]];
const mk=(x,y,k,lo,hi)=>{const P=10**k,low=String((P+y-x)%P).padStart(k,"0");if(new Set(low).size!==k)return 0;
 const top=[..."0123456789"].filter(t=>!low.includes(t)), lead=top.find(t=>+t>=lo&&+t<=hi);
 return lead===undefined?0:+(lead+top.filter(t=>t!==lead).join("")+low);};
const cache=new Map(), stats=[0,0,0,0,0], fixed=[4678012359,4789301256,0,3579201468,4789201356];
const patch=[4790213568,7892301456,6270491358,1273408956];
function choose(r){
 const x=r%1e7;if(cache.has(x))return cache.get(x);
 for(let i=0;i<3;i++){const k=i+4, xk=x%10**k;
  for(const y of plan["abc"[i]].basis){ const m=mk(xk,y,k,1,1);if(m){const p=[i,Array(5).fill(m)];cache.set(x,p);return p;}}
 }
 const six=x%1e6;
 let p;if(six===611111){const M=fixed.slice();M[2]=patch[A.indexOf(Math.floor(x/1e6))];p=[4,M];}
 else p=[3,plan.d.map(v=>mk(six,v.basis[0],6,3,9))];
 cache.set(x,p);return p;
}
const digitSet=(r,k)=>{let m=0;for(let i=0;i<k;i++){m|=1<<(r%10);r=Math.floor(r/10);}return m;};
let total=0,checks=0,ex4=0;
for(let w=0;w<4**9;w++){
 let r=7e9,v=w;for(let i=0;i<9;i++){r+=A[v&3]*10**i;v>>=2;}
 const Q=digitSet(r,10), [i, ms]=choose(r); stats[i]++;total++;if(Q===198)ex4++;
 for(let j=0;j<5;j++)assert.equal(digitSet(ms[j],10),1023);
 const out=ms.map(M=>digitSet((r+M)%B,10));
 for(let d=0;d<9;d++)for(const t of [0,1]){
  const j=selection[2*d+t],needs=(r+ms[j]<B)?Q&~(1<<(t?9:d)):((Q|1<<d|(t?1<<9:0))&~(1<<(d+1))&~(t?1:0));
  assert.equal(out[j]&needs,needs);checks++;
 }
}
assert.equal(total,262144);assert.equal(checks,4718592);
assert.equal(ex4,4**9-3*3**9+3*2**9-1);
console.log(JSON.stringify({total,checks,ex4,stats}));
