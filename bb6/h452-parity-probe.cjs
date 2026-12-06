// Finite discrimination and provenance audit. No all-time verdict.
"use strict";
const { step, start } = require("./h452-frontier.cjs");
const max = Number(process.argv[2] ?? 1000000);
if (!Number.isSafeInteger(max) || max <= 0) throw Error("positive safe-integer limit required");
const [A,B,C,E,F]=[0,1,2,4,5];
const is=(s,i,t,n)=>s[i]?.[0]===t&&(n===undefined||s[i][1]===n);
const X=(s,i)=>is(s,i,"Z",1)&&is(s,i+1,"O",1);
const U=(s,i)=>is(s,i,"W")&&s[i][1]%2===1&&is(s,i+1,"O");
// The C pullback of the six E rows. K is the right-head W count
// after the canonical maximal E stripping prefix.
function eRows(l,p,K) {
  return [
    is(l,p,"O",2)&&X(l,p+1),
    is(l,p,"O",3)&&X(l,p+1),
    is(l,p,"O",2)&&U(l,p+1),
    X(l,p)&&U(l,p+2),
    is(l,p,"O",1)&&X(l,p+1)&&U(l,p+3),
    is(l,p,"O",4)&&U(l,p+1)&&K%2===1,
  ];
}
function cPredict(l,r) {
  let p=1, K=is(r,0,"O",1)&&is(r,1,"W")?r[1][1]+1:1, strips=0;
  if(is(l,p,"W")) {K+=l[p++][1];strips++;}
  while(is(l,p,"O",1)&&is(l,p+1,"W")) {K=l[p+1][1];p+=2;strips++;}
  return {K,strips,rows:eRows(l,p,K)};
}
function cProbe(l,r) {
  const expect=cPredict(l,r);
  let e=step({q:C,l,r}), strips=0;
  while(e?.q===E){
    const next=step(e);
    if(next?.q!==E) break;
    e=next;strips++;
  }
  if(e?.q!==E||!is(e.r,0,"W")) return false;
  return strips===expect.strips&&e.r[0][1]===expect.K&&
    eRows(e.l,0,e.r[0][1]).every((flag,j)=>flag===expect.rows[j]);
}
// Fixture: a stripped O1 W reset must overwrite both the initial
// head count and the optional earlier bare W count.
if(!cProbe([["O",2],["W",2],["O",1],["W",1],["O",4],["W",1],["O",1]],[["O",1],["W",7]]))
  throw Error("prepared pullback mismatch");
const rowFixture=cPredict([["O",2],["W",2],["O",1],["W",1],["O",4],["W",1],["O",1]],[["O",1],["W",7]]);
if(rowFixture.K!==1||!rowFixture.rows[5]) throw Error("prepared parity reset did not hit row 6");
const flags={}, first={};
function flag(key,b,i,s) {
  flags[key]??=0;
  if (b) { flags[key]++; first[key]??={i,s}; }
}
let s=start(), aThree=0, cSweeps=0;
for(let i=0;i<max;i++){
  const {q,l,r}=s;
  flag("cLeftZero",q===C&&is(l,0,"Z"),i,s);
  flag("cLeftLongOne",q===C&&is(l,0,"O")&&l[0][1]>=3,i,s);
  flag("bLeftLongOneRightNotOne",q===B&&is(l,0,"O")&&l[0][1]>=3&&!is(r,0,"O",1),i,s);
  flag("bLeftOneBeforeX",q===B&&is(l,0,"O",1)&&X(l,1),i,s);
  flag("leftLongZeroBeforeOne",l.some(([t,n],j)=>t==="Z"&&n>=2&&is(l,j+1,"O",1)),i,s);
  flag("leftConsecutiveX",l.some((_,j)=>X(l,j)&&X(l,j+2)),i,s);
  flag("leftZeroOddWordOne",l.some(([t],j)=>t==="Z"&&is(l,j+1,"W")&&l[j+1][1]%2===1&&is(l,j+2,"O")),i,s);
  flag("cOddWordThenOne",q===C&&is(l,0,"W")&&l[0][1]%2===1&&is(l,1,"O"),i,s);
  flag("eTwoBeforeOddWord",q===E&&is(l,0,"O",2)&&U(l,1),i,s);
  flag("ePairBeforeOddWord",q===E&&X(l,0)&&U(l,2),i,s);
  flag("eOnePairBeforeOddWord",q===E&&is(l,0,"O",1)&&X(l,1)&&U(l,3),i,s);
  flag("eFourBeforeOddWordOddRight",q===E&&is(l,0,"O",4)&&U(l,1)&&is(r,0,"W")&&r[0][1]%2===1,i,s);
  flag("eTwoOrThreeBeforeX",q===E&&(is(l,0,"O",2)||is(l,0,"O",3))&&X(l,1),i,s);
  const zo = r.flatMap(([t,n],j)=>t==="Z"&&is(r,j+1,"O")?[j]:[]);
  flag("rightUnclassifiedZO",zo.length>1||zo.some(j=>!X(r,j)||
    !((q===F&&j===0&&is(l,0,"O",1))||(q===B&&j===1&&is(r,0,"O",1)))),i,s);
  if(q===C&&is(l,0,"O",2)){
    cSweeps++;
    flag("cPullbackMismatch",!cProbe(l,r),i,s);
  }
  if(q===A&&is(l,0,"O",3)){
    aThree++;
    const f=step(s), b=f&&step(f), a=b&&step(b);
    flag("aThreeSweepMismatch",f?.q!==F||b?.q!==B||a?.q!==A||
      !is(a.l,0,"O",1)||!is(a.r,0,"O",1)||!is(a.r,1,"Z"),i,s);
  }
  s=step(s);
  if(!s) throw Error("macro reached none at "+i);
}
console.log(JSON.stringify({max,aThree,cSweeps,flags,first},null,2));
