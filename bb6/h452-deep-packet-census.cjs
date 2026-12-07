// Finite diagnostic for H452's two possible deep left-packet writers.
// Counts are actual multiplicities, not zero-based Lean fields.
"use strict";
const assert = require("node:assert/strict");
const {step, start} = require("./h452-frontier.cjs");
const limit = +(process.argv[2] ?? 5000000);
if (!Number.isSafeInteger(limit) || limit < 1) throw Error("positive safe-integer limit required");
const is = (L, i, t, n) => L[i]?.[0] === t && (n === undefined || L[i][1] === n);
const core = (L,i) => is(L,i,"Z",1) && is(L,i+1,"W") &&
  is(L,i+2,"Z",1) && is(L,i+3,"W",2) && is(L,i+4,"O",1) &&
  is(L,i+5,"W") && is(L,i+6,"Z",2) && is(L,i+7,"W");
let s=start(), prev=null, older=null, tick=1, i=0;
const eDeep=[], aDeep=[], aShallow=[];
for (; i<limit && s; i++) {
  const {q,l,r}=s;
  if (q===4 && is(l,0,"O",2) && is(l,1,"W",1) && core(l,2)) {
    eDeep.push({i,tick,v:l[3][1],k:l[7][1],left:l,right:r,
      priorE:prev,priorC:older});
  }
  if (q===0 && is(l,0,"O",1) && is(l,1,"Z",1) && is(l,2,"W") &&
      is(r,0,"W",1) && !is(r,1,"O")) {
    (core(l,1) ? aDeep : aShallow).push({i,tick,left:l,right:r});
  }
  older=prev;
  prev=s;
  s=step(s);
  if (s) tick+=s.k;
  assert(Number.isSafeInteger(tick));
}
if (limit===5000000) {
  assert.equal(i,limit);
  assert.deepEqual(eDeep.map(x=>[x.i,x.v,x.priorC.l[1][1]]),
    [[3329,63,9],[36345,101,99],[1657034,16383,9]]);
  assert.deepEqual(aDeep,[]);
  assert.deepEqual(aShallow.map(x=>x.tick),[1326]);
}
console.log(JSON.stringify({scanned:i,tick,eDeep,aDeep,aShallow},null,2));
