'use strict';
const fs=require('node:fs');
const A=[0,2,4,6,7,9], low=[962740,47269,246790], req=[A,[0,2,4,6,7,8]], mask=[725,469];
const upper=A.flatMap(d=>A.flatMap(c=>A.flatMap(b=>A.map(a=>a+10*b+100*c+1000*d))));
const X=low.flatMap(l=>upper.map(u=>l+1e6*u));
const isHit=(x,m)=>{let s=x+m, z=mask[+(s>=1e10)];if(s>=1e10)s-=1e10;for(let j=0;j<10&&z;j++){z&=~(1<<(s%10));s=Math.floor(s/10);}return z===0;};
let seed=291250192;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
let candidates=new Set([6534817902,3721064958,2371064958,1237064958,7213064958]);
while(candidates.size<8192){let a=[0,1,2,3,4,5,6,7,8,9];for(let j=9;j>0;j--){let k=rng(j+1);[a[j],a[k]]=[a[k],a[j]];}if(a[0])candidates.add(Number(a.join('')));}
candidates=[...candidates];
const perf=Date.now();
const candidateHits=candidates.map(m=>{let v=[];for(let i=0;i<X.length;i++)if(isHit(X[i],m))v.push(i);return v;});
const covered=new Uint8Array(X.length), full=[], gains=[];
let coveredN=0;
while(coveredN<X.length&&full.length<96){
 let h=-1,g=0;
 for(let i=0;i<candidateHits.length;i++){let n=0;for(const j of candidateHits[i])n+=!covered[j];if(n>g){g=n;h=i;}}
 if(h<0)break;
 full.push(candidates[h]);gains.push(g);coveredN+=g;for(const j of candidateHits[h])covered[j]=1;
}
if(coveredN!==X.length)throw Error('deficient panel '+coveredN);
function generate(Ms, lean) {
 let n=0,C=[],V=()=>++n,add=(...x)=>C.push(x);
 let S=low.map(V),x=Array.from({length:4},()=>A.map(V));
 const hot=xs=>{add(...xs);xs.forEach((x,i)=>xs.slice(i+1).forEach(y=>add(-x,-y)));};
 hot(S);x.forEach(hot);
 const W=[];
 for(let M of Ms){
   const lowStats=low.map(l=>{let s=l+M%1e6;let z=String(s%1e6).padStart(6,'0');return {ci:+(s>=1e6),R:req.map(r=>r.filter(q=>!z.includes(q)))};});
   const D=[...new Set(lowStats.flatMap(p=>p.R.flat()))];
   const c=Array.from({length:5},V), miss=new Map(D.map(d=>[d,V()]));
   const out=lean?null:Array.from({length:4},()=>Array.from({length:10},V));
   if(out)out.forEach(hot);
   lowStats.forEach((s,l)=>add(-S[l],s.ci?c[0]:-c[0]));
   for(let j=0;j<4;j++){
     const m=Math.floor(M/10**(6+j))%10;
     for(let a=0;a<A.length;a++){
       const t=A[a]+m;
       if(lean && t!==9)add(-x[j][a],t>=10?c[j+1]:-c[j+1]);
       for(let i=0;i<2;i++){
         const v=t+i, guard=[-x[j][a],i?-c[j]:c[j]];
         if(!lean||t===9)add(...guard,v>=10?c[j+1]:-c[j+1]);
         if(!lean)add(...guard,out[j][v%10]);
         else if(miss.has(v%10))add(-miss.get(v%10),...guard);
       }
     }
   }
   if(out)for(const [d,z] of miss){const inds=out.map(col=>col[d]);add(z,...inds);for(let i of inds)add(-z,-i);}
   lowStats.forEach((s,l)=>{add(-S[l],c[4],...s.R[0].map(d=>miss.get(d)));add(-S[l],-c[4],...s.R[1].map(d=>miss.get(d)));});
   W.push({M,c,miss:[...miss],out,lowStats});
 }
 return {n,C,S,x,W};
}
function audit(o) {
 // Exact constructive replay of all variables; independent string rendering tests decimal masks.
 const b=Buffer.alloc(o.n+1), coveredByPrefix=[0,0,0], miss=[];
 for(let l=0;l<low.length;l++)for(let r of upper){
   b.fill(0);b[o.S[l]]=1;
   for(let j=0;j<4;j++)b[o.x[j][A.indexOf(Math.floor(r/10**j)%10)]]=1;
   let trueFailure=true;
   for(let w of o.W){
     let M=String(w.M).split('').reverse().map(Number), raw=BigInt(low[l]+1e6*r)+BigInt(w.M);
     let s=String(raw%10000000000n).padStart(10,'0');
     let c=+(raw>=10000000000n);
     if(req[c].every(d=>s.includes(d)))trueFailure=false;
     const fullyMissing=s.slice(0,4);
     for(let [d,k] of w.miss)b[k]=+!fullyMissing.includes(d);
     let p=String(low[l]).padStart(6,'0')+String(r).padStart(4,'0');
     let bottom=+(BigInt(low[l])+BigInt(w.M)%1000000n>=1000000n);
     b[w.c[0]]=bottom;
     const top=String(r).padStart(4,'0').split('').reverse().map(Number);
     for(let j=0;j<4;j++){let t=top[j]+M[6+j]+bottom;bottom=+(t>=10);b[w.c[j+1]]=bottom;if(w.out)b[w.out[j][t%10]]=1;}
     if(bottom!==c)throw Error('carry mismatch');
   }
   let yes=o.C.every(cl=>cl.some(l=>l>0?b[l]===1:b[-l]===0));
   if(yes!==trueFailure)throw Error('cnf assignment disagreement '+l+' '+r);
   if(yes)miss.push(String(low[l]+1e6*r).padStart(10,'0')); else coveredByPrefix[l]++;
 }
 return {coveredByPrefix,miss};
}
let picked=full,generations=[];
for(let [label,Ms] of [['all',picked],['minus',picked.slice(0,-1)]]){
 for(let opt of [false,true]){
   let o=generate(Ms,opt);
   let f='A292569SAT-triple-'+label+'-'+(opt?'reduced':'base');
   const cnf='p cnf '+o.n+' '+o.C.length+'\n'+o.C.map(c=>c.join(' ')+' 0').join('\n')+'\n';
   fs.writeFileSync(f+'.cnf',cnf);
   const au=audit(o);
   if(label==='all'&&au.miss.length)throw Error('unexpected misses');
   if(label==='minus'&&!au.miss.length)throw Error('unexpected complete control');
   generations.push({f,vars:o.n,clauses:o.C.length,bytes:Buffer.byteLength(cnf),audit:au});
 }
}
let report={prefixes:low.map(x=>String(x).padStart(6,'0')),inputs:X.length,candidates:candidates.length,panel:picked,gains,elapsedMs:Date.now()-perf,generations};
fs.writeFileSync('A292569SAT-triple-result.json',JSON.stringify(report,null,2)+'\n'); console.log(report);

