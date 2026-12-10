const fs=require('node:fs'),A=[0,2,4,6,7,9],M=[6534817902,3721064958,2371064958,1237064958,7213064958];
for(const n of [4,5]){
const C=fs.readFileSync('A292569SAT'+n+'.cnf','utf8').trim().split(/\r?\n/).slice(1).map(l=>l.split(' ').map(Number).slice(0,-1));
function model(w){let t=new Int8Array(250);w.forEach((j,i)=>{for(let k=0;k<6;k++)t[6*i+1+k]=k===j?1:-1;});let change=true;while(change){change=false;for(const c of C){let miss=0,last=0,okay=false;for(let l of c){let v=t[Math.abs(l)]*Math.sign(l);if(v===1){okay=true;break;}if(v===0){last=l;miss++;}}if(okay)continue;if(!miss)return false;if(miss===1){t[Math.abs(last)]=Math.sign(last);change=true;}}}if(C.some(c=>!c.some(l=>t[Math.abs(l)]*Math.sign(l)===1)))throw Error('undetermined');return true;}
let ct=0,sats=[];for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)for(let d=0;d<6;d++){let w=[a,b,c,d],r=Number(''+A[d]+A[c]+A[b]+A[a]+'962740'),fail=M.slice(0,n).every(m=>{let s=r+m,z=String(s%1e10).padStart(10,'0');return !(s>=1e10?[0,2,4,6,7,8]:A).every(q=>z.includes(q));});if(model(w)!==fail)throw Error('predicate/CNF mismatch '+r);if(fail)sats.push(r);ct++;}console.log({n,ct,sats});
}

