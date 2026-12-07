"use strict";
// A diagnostic over a finite counted-stack prefix, not an avoidance proof.
const { start, step } = require("./h452-frontier.cjs");
const N=Number(process.argv[2]??1000000);
if(!Number.isSafeInteger(N)||N<10)throw Error("positive safe-integer sample required");
const is=(a,i,t,n)=>a[i]?.[0]===t&&(n===undefined||a[i][1]===n);
const tailMatch=(l,i,t,b)=>is(l,i,"W",t)&&is(l,i+1,"Z",2)&&is(l,i+2,"W",b);
let s=start(),ticks=1, history=[];
const counts={}, first={};
function record(label,i,t,b){
 counts[label]=(counts[label]??0)+1;
 first[label]??={index:i,ticks,t,b,history};
}
for(let i=0;i<N;i++){
 const {q,l,r}=s;
 if(i>=9&&q===2&&is(l,0,"O",2)&&is(l,1,"W",1)&&is(l,2,"O",2)&&
    tailMatch(l,3)&&is(r,0,"O")&&r[0][1]>=2) {
   const t=l[3][1],b=l[5][1], parity=t%2?"odd":"even";
   const a=history[history.length-4].state;
   if(a.q!==0||!is(a.l,0,"O",1)||!is(a.l,1,"W",1)||!is(a.l,2,"O",1)||
      !tailMatch(a.l,3,t,b)||!is(a.r,0,"O",1)||!is(a.r,1,"Z",1)||!is(a.r,2,"W")){
     record("other recent origin "+parity,i,t,b);
   }else{
    const j=a.r[2][1], ar=history[history.length-7].state, er=history[history.length-9].state;
    if(ar.q===0&&is(ar.l,0,"O",1)&&tailMatch(ar.l,1,t+1,b)&&
       is(ar.r,0,"O",2)&&is(ar.r,1,"Z",1)&&is(ar.r,2,"W",j))
      record("earlier A "+parity,i,t,b);
    else if(ar.q===1&&is(ar.l,0,"O",2)&&tailMatch(ar.l,1,t,b)&&
       is(ar.r,0,"O",1)&&is(ar.r,1,"W",1)&&is(ar.r,2,"Z",1)&&is(ar.r,3,"W",j))
      record("earlier B "+parity,i,t,b);
    else if(er.q===4&&is(er.l,0,"Z",1)&&tailMatch(er.l,1,t+2,b)&&is(er.r,0,"W",j))
      record("earlier bare E "+parity,i,t,b);
    else record("other older origin "+parity,i,t,b);
   }
 }
 const ns=step(s);
 if(!ns)throw Error("counted macro stop at "+i);
 history=history.slice(-8).concat([{state:s,ticks,index:i}]);
 ticks+=ns.k;
 if(!Number.isSafeInteger(ticks))throw Error("tick count exceeds safe integer at "+i);
 s=ns;
}
console.log(JSON.stringify({N,ticks,counts,first},null,2));
