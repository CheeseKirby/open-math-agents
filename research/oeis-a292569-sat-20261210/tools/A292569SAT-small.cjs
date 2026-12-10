'use strict';
const fs=require('node:fs');
const A=[0,2,4,6,7,9], req=[[0,2,4,6,7,9],[0,2,4,6,7,8]];
const available=[6534817902,3721064958,2371064958,1237064958,7213064958];
const p=Number(process.argv[2]||5), Ms=available.slice(0,p);
let n=0,C=[],V=()=>++n,add=(...x)=>C.push(x);
const onehot=xs=>{add(...xs);xs.forEach((x,i)=>xs.slice(i+1).forEach(y=>add(-x,-y)));};
const x=Array.from({length:4},()=>A.map(V));
x.forEach(onehot);
const warm=[];
for(let M of Ms){
   const bottom=962740+(M%1e6), cin=+(bottom>=1e6);
   const seen=String(bottom%1e6).padStart(6,'0');
   const R=req.map(branch=>branch.filter(d=>!seen.includes(d)));
   const out=Array.from({length:4},()=>Array.from({length:10},V));
   out.forEach(onehot);
   const car=Array.from({length:4},V);
   for(let j=0;j<4;j++){
      const m=Math.floor(M/(1e6*10**j))%10;
      for(let a=0;a<A.length;a++)for(let c=0;c<2;c++){
         if(j===0&&c!==cin)continue;
         const guard=j===0?[-x[j][a]]:[-x[j][a],c?-car[j-1]:car[j-1]];
         const s=A[a]+m+c;
         add(...guard,out[j][s%10]);
         add(...guard,s>=10?car[j]:-car[j]);
      }
   }
   const K=[...new Set(R.flat())], z=new Map(K.map(d=>[d,V()]));
   for(const d of K){const Q=out.map(col=>col[d]);add(z.get(d),...Q);for(let a of Q)add(-z.get(d),-a);}
   // z[d] iff d missed in high four; low-six appearances are already removed from R.
   add(car[3],...R[0].map(d=>z.get(d)));
   add(-car[3],...R[1].map(d=>z.get(d)));
   warm.push({M,cin,R});
}
const f='A292569SAT'+p;
const txt='p cnf '+n+' '+C.length+'\n'+C.map(c=>c.join(' ')+' 0').join('\n')+'\n';
fs.writeFileSync(f+'.cnf',txt);
console.log(JSON.stringify({vars:n,clauses:C.length,x,warm,bytes:Buffer.byteLength(txt)}));

