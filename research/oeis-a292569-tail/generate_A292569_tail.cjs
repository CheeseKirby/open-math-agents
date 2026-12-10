const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const A=2048,B=10**10, FULL=1023, found=new Uint16Array(A+1);
const cert=Array.from({length:A+1},()=>Array(10).fill(0));
let s0=987621337;
function rng(){s0^=s0<<13;s0^=s0>>>17;s0^=s0<<5;return s0>>>0;}
const open=new Set(Array.from({length:A},(_,i)=>i+1));
for(let iter=0;iter<70000&&open.size;iter++){
 let v=[0,1,2,3,4,5,6,7,8,9];for(let i=9;i>0;i--){let j=rng()%(i+1);[v[i],v[j]]=[v[j],v[i]];}if(v[0]===0)continue;let m=0;for(const d of v)m=m*10+d;
 for(const a of open){let x=m-a,mask=0;while(x>0){mask|=1<<(x%10);x=Math.floor(x/10);}
 let miss=FULL^mask;if(miss&&miss&(miss-1))continue;
 if(miss===0){for(let d=0;d<10;d++)if(!cert[a][d])cert[a][d]=m;found[a]=FULL;}
 else{let d=31-Math.clz32(miss);if(!cert[a][d])cert[a][d]=m;found[a]|=miss;}
 if(found[a]===FULL)open.delete(a);}
}
if(open.size)throw Error('Unfilled: '+open.size);
for(let a=1;a<=A;a++)for(let d=0;d<10;d++){
 const m=cert[a][d];
 if(!(a<=m&&m<B&&[...new Set(String(m))].sort().join('')==='0123456789'))throw Error('Invalid witness');
 const digits=new Set(String(m-a));for(let j=0;j<10;j++)if(j!==d&&!digits.has(String(j)))throw Error('Missing digit');
}
const data=JSON.stringify(cert.slice(1))+'\n';
fs.writeFileSync(path.join(__dirname,'A292569TailWitnesses.json'),data);
console.log('Verified '+A*10+' witnesses; SHA-256 '+crypto.createHash('sha256').update(data).digest('hex'));
const head="import A292569TailBridge\nnamespace PandigitalTail\ninstance (n : ℕ) : Decidable (Pan n) := by unfold Pan; infer_instance\ninstance (a : ℕ) (d : Fin 10) (m : ℕ) : Decidable (Good a d m) := by unfold Good; infer_instance\n";
const tail="set_option maxHeartbeats 0 in\ntheorem finiteWitnesses {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2048) (d : Fin 10) :\n    ∃ m, Good a d m := by\n  have f (b : ℕ) (hb : b < 32) (i : Fin 64) : ∃ m, Good (b*64+i.val+1) d m := by\n    interval_cases b\n";
const footer="  have hq : (a-1)/64 < 32 := by omega\n  let i : Fin 64 := ⟨(a-1)%64, by omega⟩\n  have he : a = ((a-1)/64)*64+i.val+1 := by dsimp [i]; omega\n  rw [he]\n  exact f _ hq i\n\ntheorem top2048 {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2048) (p : ℕ) :\n    ∃ m < 10^10, Pan m ∧ Pan (10^10*p + (10^10-a) + m) :=\n  tail_of_certificate a p (by omega) (finiteWitnesses ha ha')\nend PandigitalTail\n#print axioms PandigitalTail.top2048\n";
let lean=head;
for(let j=0;j<32;j++){lean+='def table'+j+' : Array ℕ := #['+cert.slice(1+j*64,1+(j+1)*64).flat().join(',')+']\n';
lean+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cert'+j+' : ∀ i : Fin 64, ∀ d : Fin 10, Good ('+(j*64)+'+i.val+1) d (table'+j+'.getD (10*i.val+d.val) 0) := by\n  decide +kernel\n';}
lean+=tail;for(let j=0;j<32;j++)lean+='    · exact ⟨_,cert'+j+' i d⟩\n';lean+=footer;
fs.writeFileSync(path.join(__dirname,'A292569TailTable.lean'),lean);
