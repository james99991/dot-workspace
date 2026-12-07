"use strict";
// Diagnostic only: this enumerates a finite prefix of the counted-stack orbit.
// The proof and literal replay of selected routes are separate.
const { step, start } = require("./h452-frontier.cjs");
const sample = Number(process.argv[2] ?? 1000000);
if (!Number.isSafeInteger(sample) || sample < 1) throw Error("positive safe-integer sample required");
const is = (xs,i,t,n) => xs[i]?.[0]===t && (n===undefined||xs[i][1]===n);
const U = (xs,i) => is(xs,i,"W") && xs[i][1]%2===0 && is(xs,i+1,"O") && xs[i+1][1]%2===1;
const out = { selector:{}, earlier:{}, cLeft:{}, examples:{} };
let state=start(), ticks=1, history=[];
function record(kind,key,i,s,at=ticks){
  const k=kind+"/"+key;
  out[kind][key]=(out[kind][key]??0)+1;
  out.examples[k]??={index:i,ticks:at,state:s};
}
for(let i=0;i<sample;i++){
  const {q,l,r}=state;
  if(q===0&&is(l,0,"O",1)&&is(r,0,"O",1)&&is(r,1,"W")&&r[1][1]%2===1&&is(r,2,"O")){
    const kind=is(l,1,"W",1)&&is(l,2,"O",1)?"W1 O1":is(l,1,"Z",1)&&is(l,2,"O",1)&&is(l,3,"Z",2)?"X Z2":l.length===1?"empty":"other";
    record("selector",kind,i,state);
    const [earlier,,b]=history;
    const p=earlier?.state;
    if(b?.state.q===1&&p){
      const shape=p.q===0?(p.l.length===2&&is(p.l,1,"W",1)?"A O1 W1":is(p.l,1,"W",2)&&is(p.l,2,"Z",1)?"A O1 W2 Z1":"A other"):
        p.q===1&&is(p.l,0,"W")&&p.l[0][1]%2===0&&(is(p.l,1,"O",2)||is(p.l,1,"Z",2))?
          "B even W then O2 or Z2":"other";
      record("earlier",shape,i-3,p,earlier.ticks);
    }
  }
  if(q===2&&is(l,0,"O",2)&&is(l,1,"W")&&is(l,2,"O")&&l[2][1]>=4){
    const j=l[2][1];
    const label=j===4&&U(l,3)?"O4 U_even/odd":j===4&&is(l,3,"W")&&is(l,4,"O")?"O4 other W/O":j===4?"O4 without W/O":`O${j}`;
    record("cLeft",label,i,state);
  }
  const next=step(state);
  if(!next)throw Error("macro stop at index "+i);
  history=[history[1],history[2],{state,ticks}];
  ticks+=next.k;
  state=next;
}
console.log(JSON.stringify({sample,...out},null,2));
