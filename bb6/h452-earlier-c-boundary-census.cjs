"use strict";
// Diagnostic only: a finite prefix does not establish any invariant.
const { start, step } = require("./h452-frontier.cjs");
const N=Number(process.argv[2]??10000000);
if(!Number.isSafeInteger(N)||N<1)throw Error("positive safe-integer sample required");
const is=(a,i,t,n)=>a[i]?.[0]===t&&(n===undefined||a[i][1]===n);
let s=start(),ticks=1;
const counts={}, first={};
function record(label,i,t){
  const k=label+" "+(t%2?"odd":"even");
  counts[k]=(counts[k]??0)+1;
  first[k]??={index:i,ticks,t,state:s};
}
for(let i=0;i<N;i++){
 const {q,l,r}=s;
 if(q===2&&is(l,0,"O",2)&&is(l,1,"W")){
   let g=0, head=null;
   if(is(r,0,"O",3)&&is(r,1,"Z",1)&&is(r,2,"W")){g=1;head="O3";}
   if(is(r,0,"O",1)&&is(r,1,"W")&&is(r,2,"O",2)&&is(r,3,"Z",1)&&is(r,4,"W")){g=r[1][1]+1;head="O1/W";}
   if(head&&is(l,2,"O",1)&&is(l,3,"Z",1)&&is(l,4,"O",1)&&is(l,5,"W"))record("zero-B via "+head,i,g+l[1][1]-1);
   if(head&&is(l,2,"O",2)&&is(l,3,"Z",1)&&is(l,4,"W"))record("zero-E via "+head,i,g+l[1][1]-1);
   if(head&&is(l,2,"O",4)&&is(l,3,"W")&&is(l,4,"Z",2)&&is(l,5,"W")){
     record("positive-E via "+head+"; left word "+(l[3][1]%2?"odd":"even"),i,g+l[1][1]+l[3][1]);
   }
 }
 const ns=step(s);
 if(!ns)throw Error("counted macro stop at "+i);
 ticks+=ns.k;
 if(!Number.isSafeInteger(ticks))throw Error("tick count exceeds safe integer at "+i);
 s=ns;
}
console.log(JSON.stringify({N,ticks,counts,first},null,2));
