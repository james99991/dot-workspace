"use strict";
const {start,step}=require("./h452-frontier.cjs");
const N=Number(process.argv[2]??10000000), accepts={};
if(!Number.isSafeInteger(N)||N<1)throw Error("bad sample count");
let s=start(),ticks=1; const is=(x,i,t,k)=>x[i]?.[0]===t&&(k===undefined||x[i][1]===k);
const Q=(l,j)=>is(l,j,"Z",1)&&is(l,j+1,"W")&&is(l,j+2,"Z",2)&&is(l,j+3,"W");
function record(r,j,i){const odd=s.l[j+1][1]%2?"odd":"even"; const k=r+" "+odd;
const a=accepts[k]??={n:0,i,ticks,s};a.n++;}
for(let i=0;i<N;i++){
 const {q,l,r}=s;
 if(Q(l,1)){
  if(q===0&&is(l,0,"O",1)&&is(r,0,"W")&&r[0][1]<=2)record("A small clock W"+r[0][1],1,i);
  if(q===1&&is(l,0,"O",2)&&is(r,0,"O",1))record("B fold",1,i);
  if(q===2&&is(l,0,"W")&&[2,3].includes(l[0][1]))record("C W"+l[0][1],1,i);
  if(q===4&&is(l,0,"O",4))record("E fold",1,i);
 }
 if(q===4){
  const j=is(l,0,"O",1)?1:0;
  if(is(l,j,"Z")&&is(l,j+1,"W")&&Q(l,j+2)) {
   const a=l[j][1], b=l[j+1][1];
   if((a===1&&[2,3].includes(b))||a===2&&b===2)record("E Z"+a+" W"+b+" Olead"+j,j+2,i);
  }
 }
 if(q===5&&is(l,0,"O")&&is(l,1,"W",2)&&Q(l,2))record("F decrement",2,i);
 const next=step(s);
 if(!next){console.log(JSON.stringify({N,stopped:i,ticks,s,accepts}));process.exit(0);}
 ticks+=next.k;
 if(!Number.isSafeInteger(ticks))throw Error("step counts exceed safe integer before "+i);
 s=next;
}
console.log(JSON.stringify({N,ticks,accepts}));
