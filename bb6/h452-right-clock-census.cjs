"use strict";
const {start,step}=require("./h452-frontier.cjs");
const N=Number(process.argv[2]??10000000),counts={},first={};
if(!Number.isSafeInteger(N)||N<1)throw Error("positive safe-integer sample required");
let s=start(),ticks=1;const is=(r,i,t,k)=>r[i]?.[0]===t&&(k===undefined||r[i][1]===k);
const zw=(r,i)=>is(r,i,"Z",1)&&is(r,i+1,"W");
function record(k,i){counts[k]=(counts[k]??0)+1;first[k]??={index:i,ticks,state:s};}
for(let i=0;i<N;i++){
 const {q,r}=s;
 const p="ABCDEF"[q]+":";
 if(is(r,0,"O")&&r[0][1]>=3&&zw(r,1))record(p+"long-head",i);
 if(r.some(([t],j)=>t==="W"&&is(r,j+1,"O")&&r[j+1][1]>=2&&zw(r,j+2)))record(p+"word/long",i);
 if(is(r,0,"W",1)&&zw(r,1))record(p+"W1 Z1 W",i);
 if(is(r,0,"Z",1)&&is(r,1,"W",1)&&zw(r,2))record(p+"Z1 W1 Z1 W",i);
 if(is(r,0,"W")&&r[0][1]%2===0&&is(r,1,"Z",1)&&is(r,2,"W",1)&&zw(r,3))record(p+"W_even Z1 W1 Z1 W",i);
 if(is(r,0,"O")&&is(r,1,"Z",2)&&is(r,2,"W",1)&&zw(r,3))record(p+"O Z2 W1 Z1 W",i);
 if(is(r,0,"Z",2)&&is(r,1,"W",1)&&zw(r,2))record(p+"Z2 W1 Z1 W",i);
 if(is(r,0,"O")&&is(r,1,"Z",1)&&is(r,2,"W",1)&&zw(r,3))record(p+"O Z1 W1 Z1 W",i);
 const ns=step(s);if(!ns)throw Error("counted macro stop at "+i);
 ticks+=ns.k;if(!Number.isSafeInteger(ticks))throw Error("tick count exceeds safe integer at "+i);
 s=ns;
}
console.log(JSON.stringify({N,ticks,counts,first},null,2));
