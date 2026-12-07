"use strict";
const {start,step}=require('./h452-frontier.cjs');
const N=Number(process.argv[2]||1e7),counts={},first={};
if(!Number.isSafeInteger(N)||N<1)throw Error('positive safe-integer sample required');
const t=(r,i,s,n)=>r[i]?.[0]===s&&(n===undefined||r[i]?.[1]===n);
let s=start();
function record(k,i,j) {counts[k]=(counts[k]??0)+1;first[k]??={i,j,s};}
for(let i=0;i<N;i++){
 const {q,l,r}=s;
 for(let j=0;j+4<r.length;j++) if(t(r,j,"W")&&t(r,j+1,"Z",1)&&t(r,j+2,"W",1)&&t(r,j+3,"Z",1)&&t(r,j+4,"W")){
   record("double/"+'ABCDEF'[q]+"/"+(j===0?"head":"buried"),i,j);
 }
 for(let j=0;j+3<r.length;j++) if(t(r,j,"Z")&&t(r,j+1,"W",1)&&t(r,j+2,"Z",1)&&t(r,j+3,"W")){
   record("zero-key/"+'ABCDEF'[q]+"/"+(j===0?"head":r[j-1][0])+"/Z"+Math.min(r[j][1],3),i,j);
 }
 s=step(s);if(!s)break;
}
console.log(JSON.stringify({N,counts,first},null,2));
