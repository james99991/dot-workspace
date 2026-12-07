"use strict";
// Diagnostic only: this enumerates a finite prefix of the counted-stack orbit.
// The proof and literal replay of selected routes are separate.
const { step, start } = require("./h452-frontier.cjs");
const sample = Number(process.argv[2] ?? 1000000);
if (!Number.isSafeInteger(sample) || sample < 1) throw Error("positive safe-integer sample required");
const is = (xs,i,t,n) => xs[i]?.[0]===t && (n===undefined||xs[i][1]===n);
const U = (xs,i) => is(xs,i,"W") && xs[i][1]%2===0 && is(xs,i+1,"O") && xs[i+1][1]%2===1;
const out = { selector:{}, earlier:{}, cLeft:{}, cZeroLeft:{}, cClockFrontier:{}, aZeroRoute:{}, deeperZeroPayload:{}, doubleWordTupleBirth:{}, nakedDoubleWord:{}, examples:{} };
const wordClock=(r,k)=>is(r,0,"O")&&(r[0][1]>=2&&k%2===0||
  r[0][1]===1&&is(r,1,"W")&&is(r,2,"O")&&(k+r[1][1])%2===0);
const X=(l,i)=>is(l,i,"Z",1)&&is(l,i+1,"O",1);
function cFrontier(s) {
  const {q,l,r}=s;
  if (q!==2 || !is(l,0,"O",2)) return [];
  const found=[];
  if(is(l,1,"W")&&is(l,2,"O")&&
      (l[2][1]===4&&U(l,3)||l[2][1]>=5&&l[2][1]%2===1)&&wordClock(r,l[1][1]))
    found.push("one-strip odd build");
  const z = is(l,1,"W")?2:1, k=z===2?l[1][1]:0;
  if (is(l,z,"Z",2)&&is(l,z+1,"W")&&
      (l[z+1][1]>1||!is(l,z+2,"O")||l[z+2][1]%2===0)) {
    if(wordClock(r,k)) found.push("zero-leading preparation");
    else found.push("zero-leading wrong right clock");
  }
  for (let i=1;i<l.length;){
    if(is(l,i,"O",2)&&is(l,i+1,"Z",1)&&U(l,i+2))found.push("sweep even growth");
    let j=i;
    if(is(l,j,"O",1))j++;
    if(X(l,j)&&(U(l,j+2)||is(l,j+2,"Z",1)&&U(l,j+3)))found.push("sweep even growth");
    if(is(l,j,"Z",1)&&is(l,j+1,"W",3)&&is(l,j+2,"O")&&l[j+2][1]%2===1)found.push("sweep W3");
    if(is(l,i,"W"))i++;
    else if(is(l,i,"O",1)&&is(l,i+1,"W"))i+=2;
    else break;
  }
  return [...new Set(found)];
}
function zeroRouteAtA(s){
  const {q,l,r}=s;
  if(q!==0||!is(l,0,"O",1))return null;
  let i=1, route=null;
  if(is(r,0,"W")&&r[0][1]%2===0&&is(r,1,"Z",1)&&is(r,2,"W"))route="A/A/B/C";
  if(is(r,0,"O",1)&&X(l,1)){
    if(is(r,1,"Z",1)&&is(r,2,"W"))route="A/F/B/B/C";
    if(is(r,1,"Z",2)&&is(r,2,"W")&&is(r,3,"O"))route="A/F/B/C";
    i=3;
  }
  if(!route)return null;
  const t=is(l,i,"W")?l[i++][1]:0;
  if(!is(l,i,"Z",2)||!is(l,i+1,"W")||
     !(l[i+1][1]>1||!is(l,i+2,"O")||l[i+2][1]%2===0))return null;
  const yes=route==="A/A/B/C"?t%2===0:route==="A/F/B/B/C"?t%2===1:(t+1+r[2][1])%2===0;
  return route+(yes?" matched parity":" opposite parity");
}
let state=start(), ticks=1, history=[], priorDouble=new Set();
const modes=["A","B","C","D","E","F"];
function record(kind,key,i,s,at=ticks){
  const k=kind+"/"+key;
  out[kind][key]=(out[kind][key]??0)+1;
  out.examples[k]??={index:i,ticks:at,state:s};
}
for(let i=0;i<sample;i++){
  const {q,l,r}=state;
  for(let j=0;j+3<l.length;j++) if(is(l,j,"Z",1)&&is(l,j+1,"W")&&is(l,j+2,"Z",2)&&is(l,j+3,"W")){
    const odd=l[j+1][1]%2===1;
    if(j>=2&&is(l,j-2,"Z",1)&&is(l,j-1,"W",1))
      record("deeperZeroPayload",odd?"double factor odd":"double factor even",i,state);
    else if(odd)record("deeperZeroPayload","shorter factor odd (allowed)",i,state);
  }
  const currentDouble=new Set();
  for(let j=0;j+4<l.length;j++) if(is(l,j,"W",1)&&is(l,j+1,"Z",1)&&is(l,j+2,"W")&&
      is(l,j+3,"Z",2)&&is(l,j+4,"W")){
    const parity=l[j+2][1]%2?"odd":"even";
    record("nakedDoubleWord",parity,i,state);
    if(j>0&&is(l,j-1,"Z")){
      const counts=l.slice(j-1,j+5).map(([,k])=>k).join(",");
      currentDouble.add(counts);
      if(!priorDouble.has(counts)){
        const prior=history[2];
        const from=modes[prior?.state.q]??"root";
        record("doubleWordTupleBirth",parity+"; "+from+"→"+modes[q],i,state);
      }
    }
  }
  priorDouble=currentDouble;
  const zr=zeroRouteAtA(state);
  if(zr)record("aZeroRoute",zr,i,state);
  for(const name of cFrontier(state)){
    if(name==="zero-leading wrong right clock"){
      const k=is(l,1,"W")?l[1][1]:0;
      record("cZeroLeft",`strip ${k%2?"odd":"even"}; right ${r[0]?.join("")}`,i,state);
    }else record("cClockFrontier",name,i,state);
  }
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
