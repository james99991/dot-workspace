"use strict";
// Diagnostic only; exact modes and head placement are retained.
const {start,step}=require("./h452-frontier.cjs");
const N=Number(process.argv[2]??10000000),counts={},first={};
if(!Number.isSafeInteger(N)||N<1)throw Error("positive safe-integer sample required");
let s=start(),ticks=1;const is=(a,i,t,n)=>a[i]?.[0]===t&&(n===undefined||a[i][1]===n);
for(let i=0;i<N;i++){
 const {q,l}=s;
 for(let j=0;j+3<l.length;j++)if(is(l,j,"O",1)&&is(l,j+1,"W",1)){
   const p=is(l,j+2,"O",1)&&is(l,j+3,"Z")&&l[j+3][1]>=2?"O1 W1 O1 Zlong":
     is(l,j+2,"Z",1)&&is(l,j+3,"W")?"O1 W1 Z1 W":null;
   if(!p)continue;
   const k="ABCDEF"[q]+": "+p+(j===0?" head":" buried");
   counts[k]=(counts[k]??0)+1;first[k]??={index:i,ticks,state:s};
 }
 const ns=step(s);if(!ns)throw Error("counted macro stop at "+i);
 ticks+=ns.k;if(!Number.isSafeInteger(ticks))throw Error("tick count exceeds safe integer at "+i);s=ns;
}
console.log(JSON.stringify({N,ticks,counts,first},null,2));
