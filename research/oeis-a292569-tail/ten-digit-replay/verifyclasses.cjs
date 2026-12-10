"use strict";const fs=require('fs');const patterns=[992,960,124,496,248,62,31,519,47,143,271,526,103,55,151,59,279,155,283,525],buf=fs.readFileSync('maskclasses.u32le'),table=new Map();
const FAC=[1];for(let i=1;i<=10;i++)FAC.push(FAC[i-1]*i);
function decode(k){let avail=[0,1,2,3,4,5,6,7,8,9],A=[];for(let n=9;n>=0;n--){let j=Math.floor(k/FAC[n]);k%=FAC[n];A.push(avail.splice(j,1)[0])}return A}
for(let i=0;i<buf.length;i+=8){let key=buf.readUInt32LE(i),r=buf.readUInt32LE(i+4);table.set(key,decode(r))}
function pand(n){let m=0;while(n>0){m|=1<<(n%10);n=Math.floor(n/10)}return m===1023}
function test(n,L){for(let mask of patterns){let key=0;for(let i=0;i<10;i++){let d=L[9-i],incoming=i===0?0:(mask>>(i-1))&1, outgoing=(mask>>i)&1;key+=(incoming+2*outgoing)*4**d;}key=key*10+L[0];let A=table.get(key);if(!A)continue;let M=0;for(let d of L)M=10*M+A[d];if(M>=1e9 && M<1e10 && pand(M) && pand(n+M))return true;throw new Error('invalid certificate at '+n)}return false}
let n=0,fail=0;const a=[0,1,2,3,4,5,6,7,8,9];for(;;){if(a[0]){let N=0;for(let d of a)N=N*10+d;n++;if(!test(N,a)){fail++;break}}let i=8;while(i>=0&&a[i]>a[i+1])--i;if(i<0)break;let j=9;while(a[j]<a[i])j--;[a[i],a[j]]=[a[j],a[i]];for(let l=i+1,r=9;l<r;l++,r--)[a[l],a[r]]=[a[r],a[l]]}
if(fail||n!==3265920)throw new Error('coverage failure '+n);console.log(JSON.stringify({n,fail,classes:table.size,bytes:buf.length,patterns,sha256:require('crypto').createHash('sha256').update(buf).digest('hex')}));

