// Independent sparse literal replay. Neither a splice nor a prepared sweep
// is a verdict on a blank machine.
"use strict";
const assert = require("node:assert/strict");
const table = "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA"
  .replaceAll("_", "").match(/.{3}/g);
const [A,B,C,,E,F] = [0,1,2,3,4,5];
function exec(q, source, limit) {
  const ones = new Set(source);
  let head = 0, t = 0;
  for (; t < limit; t++) {
    const op = table[2*q+Number(ones.has(head))];
    if (op === "---") break;
    if (op[0] === "1") ones.add(head); else ones.delete(head);
    head += op[1] === "R" ? 1 : -1;
    q = op.charCodeAt(2)-65;
  }
  return {q, t, halted: table[2*q+Number(ones.has(head))] === "---",
    ones: [...ones].map(i=>i-head).sort((a,b)=>a-b)};
}
function splice(left, right) {
  assert.equal(left.q, right.q);
  return [...left.ones.filter(i=>i<0), ...right.ones.filter(i=>i>=0)];
}
const a20 = exec(A,[],20), a78 = exec(A,[],78);
assert.deepEqual(a20, {q:A,t:20,halted:false,ones:[-3,-1,1,2]});
assert.deepEqual(a78, {q:A,t:78,halted:false,ones:[-1,1,3,4,6,7,8,9]});
const window = c => [-2,-1,0,1].map(i=>Number(c.ones.includes(i)));
assert.deepEqual(window(a20), [0,1,0,1]);
assert.deepEqual(window(a78), window(a20));
const mixed = splice(a20,a78);
assert.deepEqual(exec(A,mixed,109), {q:F,t:108,halted:true,
  ones:[2,5,6,8,9,11,12,13,14,16,17,18,19]});
// This additional splice even passes the pinned counted guard. The separate
// Lean proof of B provenance explains why the two sides cannot co-occur.
const b42=exec(A,[],42), b4=exec(A,[],4);
assert.deepEqual(splice(b42,b4),[-3,-2,-1,0,1]);
assert.equal(exec(B,splice(b42,b4),17).t,16);
assert(exec(B,splice(b42,b4),17).halted);

// Verify the backward closure of the exact false fixture, excluding blank
// via the independently proved C all-zero-left / 111-right escape cut.
const incoming = Array.from({length:6},()=>[]);
table.forEach((op,i)=>{
  if(op!=="---") incoming[op.charCodeAt(2)-65].push(
    [i>>1,i&1,Number(op[0]),op[1]==="R"?-1:1]);
});
const key=(q,x)=>[q,...x].join(",");
const queue=[[A,mixed]], seen=new Set([key(A,mixed)]), cuts=[];
for(let j=0;j<queue.length;j++){
  const [q,x]=queue[j];
  assert(q!==A||x.length!==0);
  if(q===C&&x.every(i=>i>=0)&&[0,1,2].every(i=>x.includes(i))){
    cuts.push(x); continue;
  }
  for(const [p,b,w,d] of incoming[q]){
    if(x.includes(d)!==Boolean(w))continue;
    const y=x.filter(i=>i!==d).map(i=>i-d);
    if(b)y.push(0);
    y.sort((a,b)=>a-b);
    const k=key(p,y);
    if(!seen.has(k)){seen.add(k);queue.push([p,y]);}
    assert(queue.length<=56);
  }
}
assert.equal(queue.length,56);
assert.deepEqual(cuts,[[0,1,2,4,6,8,9,11,12,13,14]]);
console.log("H452: blank ticks 20/78 agree on [-2,1], swapped tape halts at 108; exact 56-state backward cut rejects it");

// An arbitrary finite stripping prefix does not affect the left hazard.
// Sample all four families under several lengths, count parities, and
// two right stacks; the Lean theorem handles arbitrary lengths.
const encode = side => side.map(([token,k])=>({O:"1",Z:"0",W:"011"})[token].repeat(k)).join("");
function prepared(q,l,r) {
  const out=[], x=encode(l), y=encode(r);
  for(let i=0;i<x.length;i++) if(x[i]==="1") out.push(-i);
  for(let i=0;i<y.length;i++) if(y[i]==="1") out.push(i+1);
  return {q,out};
}
let checked=0;
for(let depth=0;depth<8;depth++) for(let baseW=0;baseW<=1;baseW++)
for(let opt=0;opt<=1;opt++) for(let pairs=0;pairs<=1;pairs++)
for(const right of [[["O",1]],[["O",1],["W",2]]]) {
  const l=[["O",2]];
  if(baseW)l.push(["W",3]);
  for(let i=0;i<depth;i++)l.push(["O",1],["W",1+i%3]);
  if(opt)l.push(["O",1]);
  if(pairs)l.push(["Z",1],["W",1],["O",2*depth+1]);
  else l.push(["Z",2],["O",1]);
  const s=prepared(C,l,right);
  const c=exec(s.q,s.out,10000);
  assert(c.halted&&c.q===F,JSON.stringify({l,right,c}));
  checked++;
}
console.log("H452: all four C-sweep hazard forms halt in",checked,"prepared literal replays");

// Cross-check the five earliest-factor templates. The counted model predicts
// the boundaries but each boundary is compared to the literal machine.
const { step: macroStep } = require("./h452-frontier.cjs");
function physical({q,l,r}) {
  const x = encode(l), y = encode(r), out = [];
  const split = q===A || q===B ? 1 : 0;
  for(let i=0;i<x.length;i++) if(x[i]==="1") out.push(0-(i+split));
  for(let i=0;i<y.length;i++) if(y[i]==="1") out.push(i+1-split);
  return out.sort((a,b)=>a-b);
}
const is = (L,i,t,n) => L[i]?.[0]===t && (n===undefined||L[i][1]===n);
const xTop = (L,i) => is(L,i,"Z",1) && is(L,i+1,"O",1);
function obstruction(l,word) {
  return l.some(([t,n],i)=>t==="Z" && (word
    ? is(l,i+1,"W",1) && is(l,i+2,"O") && l[i+2][1]%2===1
    : is(l,i+1,"O",1) && (n>=2 || xTop(l,i+2))));
}
let birthChecks=0;
for(let odd=1;odd<=19;odd+=2) for(let rw=1;rw<=8;rw++) {
  const x=[["Z",1],["O",1]], u=[["W",1],["O",odd]];
  for(const [l,word,steps] of [
    [[["O",2],...x],false,1], [[["O",3],...x],false,1],
    [[["O",2],...u],true,1], [[...x,...u],true,3],
    [[["O",1],...x,...u],true,3],
  ]) {
    let m={q:E,l,r:[["W",rw]]}, ticks=0;
    const init=physical(m);
    assert(!obstruction(l,word));
    for(let i=0;i<steps;i++){
      m=macroStep(m); assert(m!==null);
      ticks+=m.k;
      const lit=exec(E,init,ticks);
      assert.equal(lit.q,m.q);
      assert.equal(lit.t,ticks);
      assert.deepEqual(lit.ones,physical(m));
    }
    assert(obstruction(m.l,word));
    birthChecks++;
  }
}
console.log("H452: five first-creation templates agree with literal replay in",birthChecks,"prepared instances");

// The parity-free endpoint is exactly the onset of a non-short A/F branch,
// not necessarily of a halt. The even-tail cases must be included in the
// right-language argument, but must not be mislabeled as terminal.
let shortChecks=0;
for(let tail=1;tail<=12;tail++)for(let rw=1;rw<=3;rw++)for(const opt of [false,true]){
 for(const word of [false,true]){
  const l=opt?[["O",1]]:[];
  if(word)l.push(["Z",1],["W",1],["O",tail]);
  else l.push(["Z",2],["O",1]);
  let m={q:E,l,r:[["W",rw]]}, ticks=0;
  const init=physical(m);
  const target=word?tail+3:2;
  for(let i=0;i<(word?2:1);i++){
   m=macroStep(m);assert(m!==null);ticks+=m.k;
   const lit=exec(E,init,ticks);
   assert.equal(lit.q,m.q);
   assert.deepEqual(lit.ones,physical(m));
  }
  assert.equal(m.q,A);assert.equal(m.l[0][1],target);
  if(word&&tail%2===0){
   const f=macroStep(m);
   assert.equal(f.q,F);assert.equal(f.l[0][1],target);
   const b=macroStep(f);
   assert.equal(b.q,B);
   const lit=exec(E,init,ticks+f.k+b.k);
   assert.equal(lit.q,B); assert.deepEqual(lit.ones,physical(b));
  }
  shortChecks++;
 }
}
console.log("H452: nonshort-A characterization agrees at",shortChecks,"prepared endpoints; even tails can continue through F");

// Both deeper E origins of the short F-to-B O2/U exception. Check all
// four boundaries, the right transport, and the final consuming B write.
let deepChecks=0;
for(let tail=1;tail<=12;tail++)for(let rw=1;rw<=3;rw++)for(const opt of [false,true]){
 const u=[["W",1],["O",tail]];
 const l=opt?[["O",1]]:[];
 l.push(["Z",1],["W",1],["Z",1],["O",1],...u);
 let m={q:E,l,r:[["W",rw]]}, ticks=0;
 const init=physical(m);
 for(let i=0;i<5;i++){
  m=macroStep(m);assert(m!==null);ticks+=m.k;
  const lit=exec(E,init,ticks);
  assert.equal(lit.q,m.q);assert.equal(lit.t,ticks);
  assert.deepEqual(lit.ones,physical(m));
  if(i===3){
   assert.equal(m.q,B);
   assert.deepEqual(m.l,[["O",2],...u]);
   assert.deepEqual(m.r.slice(0,3),[["O",1],["Z",1],["O",1]]);
  }
 }
 assert.equal(m.q,A);
 assert.deepEqual(m.l,[["O",1],["W",2],["O",tail]]);
 deepChecks++;
}
console.log("H452: deeper E-to-B provenance and consuming write agree in",deepChecks,"prepared literal replays");

// Isolate the exact F shortening: a run of w words becomes w-1,
// without changing the positive ones run behind it. This independently
// distinguishes the W2/W1 frontier from the wider parity conjecture.
function replayMacros(q,l,r,n) {
 const init=physical({q,l,r});
 let m={q,l,r}, ticks=0;
 const trace=[];
 for(let i=0;i<n;i++){
  m=macroStep(m);assert(m!==null);ticks+=m.k;
  const lit=exec(q,init,ticks);
  assert.equal(lit.q,m.q);
  assert.equal(lit.t,ticks);
  assert.deepEqual(lit.ones,physical(m));
  trace.push(m);
 }
 return trace;
}
let shorteningChecks=0, sourceChecks=0;
for(const d of [1,3])for(let w=1;w<=9;w++)for(let tail=1;tail<=9;tail++) {
 const [b]=replayMacros(F,[["O",d],["W",w],["O",tail]],[],1);
 assert.equal(b.q,B);
 assert.deepEqual(b.l,w===1?[["O",tail+3]]:[["O",3],["W",w-1],["O",tail]]);
 shorteningChecks++;
}
for(let tail=1;tail<=13;tail+=2)for(let right=1;right<=3;right++) {
 const r=[["W",right]];
 for(const pre of [[],[["O",1]]])for(const w of [2,3]){
  const n=w===2?3:4;
  const tr=replayMacros(E,[...pre,["Z",w===2?2:1],["W",w],["O",tail]],r,n);
  const a=tr[n-3],f=tr[n-2],b=tr[n-1];
  assert.equal(a.q,A);assert.equal(f.q,F);assert.equal(b.q,B);
  assert.deepEqual(a.l,[["O",w===2?1:3],["W",2],["O",tail]]);
  assert.deepEqual(f.l,a.l);
  assert.deepEqual(b.l,[["O",3],["W",1],["O",tail]]);
  sourceChecks++;
 }
 const [a]=replayMacros(E,[["O",4],["W",1],["O",tail]],r,1);
 assert.equal(a.q,A);
 assert.deepEqual(a.l,[["O",1],["W",2],["O",tail]]);
 sourceChecks++;
}
console.log("H452: checked",shorteningChecks,"prepared F word shortenings and",sourceChecks,
 "prepared E sources by literal replay");

// New long-zero/W/O factors start at either of the two B writes or
// the E O2 rewrite. Counts and terminal tapes are verified independently.
let longZeroChecks=0;
for(let w=2;w<=10;w+=2)for(let tail=1;tail<=9;tail+=2)for(let d=2;d<=6;d++){
 const u=[["W",w],["O",tail]];
 const right=[["O",d]];
 for(const [q,l,r,z] of [[B,u,right,d],[B,[["Z",1],...u],right,d+1],
                          [E,[["O",2],["Z",1],...u],[["W",d]],2]]){
  const [a]=replayMacros(q,l,r,1);
  assert.equal(a.q,A);
  assert.deepEqual(a.l,[["O",1],["Z",z],...u]);
  longZeroChecks++;
 }
}
console.log("H452: checked",longZeroChecks,"prepared long-zero/W/O growth writes by literal replay");

// Cross-check the full coupled sources of the even-word zero growth.
// The old long-zero statement is still visible independently in this test.
let coupledGrowthChecks=0;
for(let w=2;w<=10;w+=2)for(let odd=1;odd<=9;odd+=2)for(let d=1;d<=7;d+=2){
 const r=[["W",d],["O",1]];
 const [b,a]=replayMacros(A,[["O",1],["W",w-1],["O",odd]],r,2);
 assert.equal(b.q,B); assert.deepEqual(b.r,[["O",2]]);
 assert.deepEqual(b.l,[["W",w+d-1],["O",odd]]);
 assert.equal(a.q,A); assert.deepEqual(a.l,[["O",1],["Z",2],...b.l]);
 coupledGrowthChecks++;
 for(const pre of [[],[["O",1]]])for(const extra of [[],[["Z",1]]]){
  const u=[["W",w],["O",odd]];
  const end=[...pre,["Z",1],["O",1],...extra,...u];
  const [c,b,after]=replayMacros(E,end,[["W",d]],3);
  assert.equal(c.q,C); assert.deepEqual(c.l,[["O",1],...extra,...u]);
  assert.equal(b.q,B); assert.deepEqual(b.l,[...extra,...u]);
  assert.equal(b.r[0][0],"O"); assert(b.r[0][1]>=2);
  assert(after.l.some(([token,n],i)=>token==="Z"&&n>=2&&is(after.l,i+1,"W",w)&&is(after.l,i+2,"O",odd)));
  coupledGrowthChecks++;
 }
}
console.log("H452: checked",coupledGrowthChecks,"prepared coupled A/E growth routes by literal replay");

// Pull the E route back to exactly one bare W strip at C. Check both
// parities of the two proposed right clock sources against literal steps.
let bareSweepChecks=0, bareSweepGrowth=0;
for(let k=1;k<=8;k++)for(let d=1;d<=8;d++)for(const first of [true,false]){
 const r=first?[["O",d+1]]:[["O",1],["W",d],["O",2]];
 for(const p of [[["O",4],["W",2],["O",1]],[["O",5]]]){
  const expected=first?k%2===0:(k+d)%2===0;
  const left=[["O",2],["W",k],...p];
  const [e1,e2,a]=replayMacros(C,left,r,3);
  assert.equal(e1.q,E);assert.equal(e2.q,E);assert.equal(a.q,A);
  assert.deepEqual(e1.l,[["W",k],...p]);assert.deepEqual(e2.l,p);
  assert.equal(e2.r[0][1],first?k+1:k+d+1);
  assert.deepEqual(a.r,e2.r);
  assert.equal(a.r[0][1]%2===1,expected);
  assert.deepEqual(a.l,p[0][1]===4?[["O",1],["W",3],["O",1]]:[["O",1],["W",1],["O",1]]);
  bareSweepChecks++;
  if(expected){
   const t=replayMacros(C,left,r,5).at(-1);
   assert(t.l.some(([token,n],i)=>token==="Z"&&n>=2&&is(t.l,i+1,"W")&&
     t.l[i+1][1]%2===0&&is(t.l,i+2,"O",1)));
   bareSweepGrowth++;
  }
 }
}
console.log("H452: checked",bareSweepChecks,"single-strip literal routes, including",bareSweepGrowth,"zero-growth fixtures");

// A return through F and B with the same right selector. The W1/O_odd
// exception is genuine, and an empty left tail must remain allowed.
let preparatoryAChecks=0, preparatoryAUnsafe=0;
for(let d=1;d<=7;d+=2)for(let v=1;v<=5;v++){
 const r=[["O",1],["W",d],["O",v]];
 const cases=[
  [[["O",1]],false],
  [[["O",1],["Z",1],["O",1],["W",2],["O",1]],true],
 ];
 for(let k=1;k<=5;k++)for(const tail of [[],[["O",1]],[["O",2]],[["Z",1],["O",1]]])
  cases.push([[["O",1],["W",k],...tail],k>1||tail[0]?.[0]!=="O"||tail[0][1]%2===0]);
 for(const [l,expected] of cases){
  const [f,b,a]=replayMacros(A,l,r,3);
  assert.equal(f.q,F);assert.equal(b.q,B);assert.equal(a.q,A);
  assert.deepEqual(f.r,[["Z",1],["W",d],["O",v]]);
  assert.deepEqual(b.r,[["O",1],["Z",1],["W",d],["O",v]]);
  assert.deepEqual(a.r,[["W",d],["O",v]]);
  const found=is(a.l,0,"O",1)&&is(a.l,1,"W")&&a.l[1][1]%2===1&&is(a.l,2,"O")&&a.l[2][1]%2===1;
  assert.equal(found,expected,JSON.stringify({l,r,b,a}));
  preparatoryAChecks++;
  if(expected)preparatoryAUnsafe++;
 }
}
console.log("H452: checked",preparatoryAChecks,"A/F/B/A literal returns, including",preparatoryAUnsafe,"aligned endpoints");

// Pull the right selector one phase further back. A reads two ones;
// B reads an even word and drops one word. Both give the same one-pair F transport.
let pairTransportChecks=0, bareZeroChecks=0;
for(let d=1;d<=7;d+=2)for(let v=1;v<=5;v++){
 const rr=[["W",d],["O",v]];
 const cases=[
  [A,[["O",1],["W",1],["O",2]],[["O",2],...rr]],
  [B,[["O",3]],[["O",1],["W",d+1],["O",v]]],
 ];
 for(const [q,l,r] of cases){
  const [f,b,a]=replayMacros(q,l,r,3);
  assert.equal(f.q,F);assert.equal(b.q,B);assert.equal(a.q,A);
  assert.deepEqual(f.r,[["Z",1],["O",1],...rr]);
  assert.deepEqual(b.r,[["O",1],["Z",1],["O",1],...rr]);
  assert.deepEqual(a.r,[["O",1],...rr]);
  pairTransportChecks++;
 }
 for(const [l,tail] of [
  [[["Z",2],["W",2],["O",1]],[["W",2],["O",1]]],
  [[["Z",3],["O",1],["W",2],["O",1]],[["Z",1],["O",1],["W",2],["O",1]]],
 ]){
  const [a]=replayMacros(E,l,rr,1);
  assert.equal(a.q,A);
  assert.deepEqual(a.r,[["O",1],...rr]);
  assert.deepEqual(a.l,[["O",1],...tail]);
  bareZeroChecks++;
 }
}
console.log("H452: checked",pairTransportChecks,"F pair transport entries and",bareZeroChecks,"E bare-zero arrivals");

// Left selector of the one-left-1 F pair transport, with the exact right
// sequence kept fixed. Verify the finite grid by literal replay as well.
let pairLeftInverses=0, pairLeftHits=0;
const rightPair=[["Z",1],["O",1],["W",1],["O",2]];
const isOddO=(s,i)=>is(s,i,"O")&&s[i][1]%2===1;
const isEvenOdd=(s,i)=>is(s,i,"W")&&s[i][1]%2===0&&isOddO(s,i+1);
const smallTails=[[]];
for(let z=1;z<=4;z++)for(let w=1;w<=4;w++)for(let j=1;j<=4;j++){
 smallTails.push([["Z",z],["W",w],["O",j]]);
 if(z===1)smallTails.push([["Z",z],["O",1],["W",w],["O",j]]);
}
for(let w=1;w<=4;w++) for(const t of [[],[["O",1]],[["O",2]],[["Z",1],["O",1]]])
 smallTails.push([["W",w],...t]);
for(const l of smallTails){
 const expected=xTop(l,0)||is(l,0,"Z",1)&&isEvenOdd(l,1)||is(l,0,"W",1)&&isOddO(l,1);
 const [b,a]=replayMacros(F,[["O",1],...l],rightPair,2);
 assert.equal(b.q,B); assert.equal(a.q,A);
 const t=a.l.slice(1);
 const found=xTop(t,0)&&isEvenOdd(t,2)||is(t,0,"W")&&(t[0][1]>=2||!isOddO(t,1));
 assert.equal(found,expected,JSON.stringify({l,t}));
 pairLeftInverses++;
 if(found)pairLeftHits++;
}
console.log("H452: checked",pairLeftInverses,"left-selector pair transports, including",pairLeftHits,"matching prepared cases");

// Literal check of the coupled B clock with arbitrary test counts. On
// the B/F/B return the left O grows by one and the middle right O shrinks
// by one; the wrong-parity family is therefore preserved by pullback.
let clockParityChecks=0, clockWrongChecks=0;
for(let a=1;a<=8;a++)for(let m=2;m<=9;m++)for(let d=1;d<=7;d+=2){
 const r=[["O",1],["W",1],["O",m],["W",d],["O",2]];
 const [f,b]=replayMacros(B,[["O",a]],r,2);
 assert.equal(f.q,F);assert.equal(b.q,B);
 assert.deepEqual(f.r,[["W",1],["O",m-1],["W",d],["O",2]]);
 assert.deepEqual(b.r,[["O",1],...f.r]);
 assert.equal(b.l[0][1],a+1);
 assert.equal((a+m)%2,(b.l[0][1]+b.r[2][1])%2);
 clockParityChecks++;
 if((a+m)%2)clockWrongChecks++;
}
console.log("H452: checked",clockParityChecks,"prepared B-clock transports, including",clockWrongChecks,"opposite-parity cases");

// Zero-leading endpoint with the same right-word clock. Test both direct
// and one-strip entries, and both source patterns for the right clock.
let zeroClockChecks=0, zeroClockMatches=0;
for(let a=0;a<=5;a++)for(let d=1;d<=6;d++)for(let shape=0;shape<2;shape++){
 const left=[["O",2],...(a?[["W",a]]:[]),["Z",2],["W",2],["O",2]];
 const right=shape?[["O",1],["W",d],["O",2]]:[["O",d+1]];
 const count=shape?d+1+a:1+a;
 const trace=replayMacros(C,left,right,a?3:2);
 const e=trace.at(-2),prep=trace.at(-1);
 assert.equal(e.q,E);assert.equal(prep.q,A);
 assert.deepEqual(e.l,[["Z",2],["W",2],["O",2]]);
 assert.deepEqual(prep.l,[["O",1],["W",2],["O",2]]);
 assert.deepEqual(e.r,[["W",count],["O",shape?2:d]]);
 assert.deepEqual(prep.r,[["O",1],...e.r]);
 zeroClockChecks++;
 if(count%2===1){
  const t=replayMacros(C,left,right,a?8:7).at(-1);
  assert(t.l.some(([token,n],i)=>token==="Z"&&n>=2&&is(t.l,i+1,"W")&&
    t.l[i+1][1]%2===0&&is(t.l,i+2,"O",1)));
  zeroClockMatches++;
 }
}
console.log("H452: checked",zeroClockChecks,"zero-leading C clock routes,",zeroClockMatches,"through even-word growth");

// The three incoming shapes of a C O2 head: an A right-zero read,
// a B read of a non-one, or a B single-zero write before its C return.
let cTwoEntryChecks=0;
for(let w=1;w<=6;w++)for(let d=2;d<=6;d++){
 const core=[["Z",2],["W",2],["O",2]];
 for(const [q,left,right,expected] of [
  [A,[["O",1],["W",w],...core],[["Z",d],["W",3]],[["O",2],["W",w],...core]],
  [B,[["O",2],["W",w],...core],[["W",d]],[["O",2],["W",w],...core]],
  [B,[["O",2],["W",w],...core],[["O",1],["Z",d+1],["W",3]],[["O",2],["W",w+1],...core]],
 ]){
  const [c]=replayMacros(q,left,right,1);
  assert.equal(c.q,C);
  assert.deepEqual(c.l,expected);
  cTwoEntryChecks++;
 }
}
console.log("H452: checked",cTwoEntryChecks,"prepared C O2 arrivals across all three incoming rows");

// Literal round trips for each predecessor of the zero-leading C clock.
let zeroLeadingRoutes=0, zeroLeadingActive=0;
for(let t=0;t<=5;t++)for(let j=1;j<=6;j++){
 const Q=[["Z",2],["W",1]];
 const Wt=t?[["W",t]]:[];
 for(const [m,l,r,phase,a,parity] of [
  ["AA", [["O",1],...Wt,...Q],[["W",2],["Z",1],["W",j]], [A,B,C],t+2,t%2===0],
  ["AFBB",[["O",1],["Z",1],["O",1],...Wt,...Q],[["O",1],["Z",1],["W",j]],[F,B,B,C],t+1,t%2===1],
  ["AFBC",[["O",1],["Z",1],["O",1],...Wt,...Q],[["O",1],["Z",2],["W",j],["O",2]],[F,B,C],t+1,(t+1+j)%2===0],
 ]){
  const trace=replayMacros(A,l,r,phase.length);
  assert.deepEqual(trace.map(s=>s.q),phase);
  const c=trace.at(-1);
  assert.deepEqual(c.l,[["O",2],["W",a],...Q]);
  if(m==="AFBC") assert.deepEqual(c.r,[["O",1],["W",j],["O",2]]);
  else assert(is(c.r,0,"O")&&c.r[0][1]>=3);
  const e=replayMacros(A,l,r,phase.length+2).at(-1);
  assert.equal(e.r[0][1]%2===1,parity);
  if(parity){
   const b=replayMacros(A,l,r,phase.length+8).at(-1);
   assert(b.l.some(([token,n],i)=>token==="Z"&&n>=2&&is(b.l,i+1,"W")&&b.l[i+1][1]%2===0&&is(b.l,i+2,"O",1)));
   zeroLeadingActive++;
  }
  zeroLeadingRoutes++;
 }
}
console.log("H452: checked",zeroLeadingRoutes,"prepared zero-leading A routes, including",zeroLeadingActive,"parity-matched growths");

// Bare E return underlying the observed A/F/B/B/C route. The W count
// after the second Z1 is transported unchanged until the final B write.
let deeperZeroRoutes=0;
for(let t=1;t<=8;t++)for(let b=1;b<=5;b++){
 const Q=[["Z",2],["W",1]];
 const left=[["Z",1],["W",1],["Z",1],["W",t],...Q];
 const right=[["W",b]];
 const trace=replayMacros(E,left,right,9);
 assert.deepEqual(trace.map(s=>s.q),[C,A,F,B,A,F,B,B,C]);
 const prep=trace[4],c=trace[8];
 assert.deepEqual(prep.l,[["O",1],["Z",1],["O",1],["W",t],...Q]);
 assert.deepEqual(prep.r,[["O",1],["Z",1],["W",b]]);
 assert.deepEqual(c.l,[["O",2],["W",t+1],...Q]);
 assert(c.r[0][0]==="O"&&c.r[0][1]>=3);
 deeperZeroRoutes++;
}
console.log("H452: checked",deeperZeroRoutes,"bare E returns through the longer zero-leading route");

// Immediate left inverse of the A self-sweep route. The predecessor
// must insert Z2 at t=0, or add exactly one word to reach positive t.
let selfInputChecks=0;
for(let t=0;t<=6;t++)for(let h=2;h<=8;h+=2)for(let b=1;b<=3;b++){
 const T=[["W",2],["O",2]], Q=[["Z",2],...T], rhs=[["W",h],["Z",1],["W",b]];
 const wanted=[["O",1],...(t?[["W",t]]:[]),...Q];
 const tail=t>=2?[["W",t-1],...Q]:Q;
 const lb=t?[["O",2],...tail]:T;
 const le=t?[["O",4],...tail]:[["O",2],["Z",1],...T];
 for(const [q,l,r] of [[B,lb,[["O",t?1:2],["Z",1],...rhs]],[E,le,rhs]]){
  const [a]=replayMacros(q,l,r,1);
  assert.equal(a.q,A);assert.deepEqual(a.l,wanted);assert.deepEqual(a.r,rhs);
  selfInputChecks++;
 }
}
console.log("H452: checked",selfInputChecks,"prepared B/E inputs to the A self-sweep route");

// Literal births of the leading zero before W1 Z1 W_t Z2 W_b.
let doubleBirthChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const T=[["W",1],["Z",1],["W",t],["Z",2],["W",b]];
 for(let d=1;d<=5;d++){
  const [a]=replayMacros(B,T,[["O",d]],1);
  assert.equal(a.q,A);assert.deepEqual(a.l,[["O",1],["Z",d],...T]);
  doubleBirthChecks++;
 }
 const [a]=replayMacros(E,[["O",2],...T],[["W",2]],1);
 assert.equal(a.q,A);assert.deepEqual(a.l,[["O",1],["Z",1],...T]);
 assert.deepEqual(a.r,[["W",2]]);
 doubleBirthChecks++;
}
console.log("H452: checked",doubleBirthChecks,"literal B/E births of the odd double-word factor");

// The five classes that create W1 before a shorter odd zero-word suffix.
let nakedBirthChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",1],["W",t],["Z",2],["W",b]];
 const wanted=[["W",1],...Q];
 for(const [q,l,r,target,out] of [
   [A,[["O",1],...Q],[["W",1]],B,wanted],
   [B,[["O",2],...Q],[["O",1]],A,[["O",1],...wanted]],
   [C,[["W",2],...Q],[["O",1]],A,[["O",3],...wanted]],
   [E,[["O",4],...Q],[["W",1]],A,[["O",1],...wanted]],
   [F,[["O",1],["W",2],...Q],[],B,[["O",3],...wanted]],
   [F,[["O",3],["W",2],...Q],[],B,[["O",3],...wanted]]
 ]){
  const [v]=replayMacros(q,l,r,1);
  assert.equal(v.q,target);
  assert.deepEqual(v.l,out);
  nakedBirthChecks++;
 }
}
console.log("H452: checked",nakedBirthChecks,"literal first-W1 writes and decrements");

// Literal witnesses of routes that move a W2/W3 to a W1-decrement
// boundary. These prepared odd payloads are not on the known blank run.
let wordShrinkPrecursorChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",1],["W",t],["Z",2],["W",b]];
 const W2=[["W",2],...Q], W3=[["W",3],...Q];
 const W1=[["W",1],...Q], R=[["W",2]];
 for(const [q,left,right,path,aLeft] of [
   [C,W3,[["O",1],...R],[A,F,B],[["O",3],...W2]],
   [A,[["O",1],...Q],[["W",2],["O",1],...R],[A,F,B],[["O",1],...W2]],
   [E,[["Z",2],...W2],R,[A,F,B],[["O",1],...W2]],
   [E,[["O",1],["Z",2],...W2],R,[A,F,B],[["O",1],...W2]],
   [E,[["Z",1],...W3],R,[C,A,F,B],null],
   [E,[["O",1],["Z",1],...W3],R,[C,A,F,B],null]
 ]){
  const trace=replayMacros(q,left,right,path.length);
  assert.deepEqual(trace.map(s=>s.q),path);
  if(aLeft) assert.deepEqual(trace[0].l,aLeft);
  else assert.deepEqual(trace[0].l,W3);
  assert.deepEqual(trace.at(-1).l,[["O",3],...W1]);
  wordShrinkPrecursorChecks++;
 }
}
console.log("H452: checked",wordShrinkPrecursorChecks,"prepared earlier routes to short-F decrement");

// Literal B/E ancestry of the A small clock, including both ways to
// make a small E right head rather than assuming it always increments.
let aSmallClockChecks=0;
for(let a=0;a<=6;a+=2)for(let h=1;h<=5;h+=2)for(let s=1;s<=2;s++){
 const Q=[["Z",2],["W",2]], Wt=[["W",a+h],...Q];
 const wanted=[["O",1],["Z",1],...Wt], right=[["W",s],["O",2]];
 const fromA=replayMacros(A,[["O",1],...(a?[["W",a]]:[]),...Q],
   [["W",h],["Z",1],...right],2);
 assert.deepEqual(fromA.map(x=>x.q),[B,A]);
 assert.deepEqual(fromA[0].l,Wt);
 assert.deepEqual(fromA.at(-1).l,wanted);assert.deepEqual(fromA.at(-1).r,right);
 aSmallClockChecks++;
 const er=replayMacros(E,[["O",1],["W",s],["O",2],...Wt],[["W",h]],2);
 assert.deepEqual(er.map(x=>x.q),[E,A]);
 assert.deepEqual(er[0].r,[["W",s],["Z",1],["W",h]]);
 assert.deepEqual(er[1].l,wanted);
 aSmallClockChecks++;
 if(s===2){
  const eb=replayMacros(E,[["W",1],["O",2],...Wt],[["W",1],["O",2]],2);
  assert.deepEqual(eb.map(x=>x.q),[E,A]);
  assert.deepEqual(eb[1].r,right);assert.deepEqual(eb[1].l,wanted);
  aSmallClockChecks++;
 }
}
console.log("H452: checked",aSmallClockChecks,"prepared B/E sources and small E clock strips");

let noResetClockChecks=0;
for(let t=1;t<=9;t+=2)for(let c=1;c<=6;c++){
 const Q=[["W",t],["Z",2],["W",3]];
 const right=c===1?[]:[["O",c-1]];
 const tr=replayMacros(C,[["O",2],["W",1],["O",2],...Q],[["O",c]],3);
 assert.deepEqual(tr.map(x=>x.q),[E,E,A]);
 assert.deepEqual(tr[0].r,[["W",1],...right]);
 assert.deepEqual(tr[1].r,[["W",2],...right]);
 assert.deepEqual(tr[2].l,[["O",1],["Z",1],...Q]);
 noResetClockChecks++;
}
console.log("H452: checked",noResetClockChecks,"prepared C starts of the no-reset W2 clock");

let cClockInputChecks=0;
for(let t=1;t<=9;t+=2)for(let w=1;w<=4;w++)for(let j=1;j<=3;j++){
 const L=[["W",t],["Z",2],["W",2]], full=[["O",2],["W",1],["O",2],...L];
 const tr=replayMacros(B,[["O",4],...L],[["O",1],["Z",2],["W",w],["O",j]],2);
 assert.deepEqual(tr.map(x=>x.q),[B,C]);
 assert.deepEqual(tr[0].l,full);assert.deepEqual(tr[1].l,full);
 assert.deepEqual(tr[0].r,[["W",w],["O",j]]);
 assert.deepEqual(tr[1].r,w===1?[["O",j+3]]:[["O",3],["W",w-1],["O",j]]);
 cClockInputChecks++;
}
console.log("H452: checked",cClockInputChecks,"literal two-B inputs to the no-reset C clock");

let cClockLongInputChecks=0;
for(let t=1;t<=9;t+=2)for(let w=1;w<=4;w++)for(let j=1;j<=3;j++){
 const L=[["W",t],["Z",2],["W",2]], full=[["O",2],["W",1],["O",2],...L];
 const tr=replayMacros(A,[["O",1],["W",1],["O",1],...L],
   [["O",1],["Z",1],["W",w],["O",j]],4);
 assert.deepEqual(tr.map(x=>x.q),[F,B,B,C]);
 assert.deepEqual(tr[1].l,[["O",4],...L]);
 assert.deepEqual(tr[1].r,[["O",1],["Z",2],["W",w],["O",j]]);
 assert.deepEqual(tr[3].l,full);
 assert.deepEqual(tr[3].r,w===1?[["O",j+3]]:[["O",3],["W",w-1],["O",j]]);
 cClockLongInputChecks++;
}
console.log("H452: checked",cClockLongInputChecks,"literal A/F/B/B/C routes to the no-reset C clock");

let olderClockChecks=0, largeWordWriteChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",2],["W",b]], T=[["W",t],...Q], r=[["W",1],["O",1]];
 const ancestorRight=[["O",1],["Z",1],...r], ancestorLeft=[["O",1],["W",1],["O",1],...T];
 const afterAncestor=[F,B,B,C,E,E,A,A,F,B];
 for(const [q,left,right,path] of [
  [A,[["O",1],["W",t+1],...Q],[["O",2],["Z",1],...r],[F,B,A]],
  [B,[["O",2],...T],[["O",1],["W",1],["Z",1],...r],[F,B,A]],
  [E,[["Z",1],["W",t+2],...Q],r,[C,A,F,B,A]]
 ]){
  const tr=replayMacros(q,left,right,path.length+afterAncestor.length);
  assert.deepEqual(tr.map(s=>s.q),[...path,...afterAncestor]);
  assert.deepEqual(tr[path.length-1].l,ancestorLeft);
  assert.deepEqual(tr[path.length-1].r,ancestorRight);
  assert.deepEqual(tr.at(-1).l.slice(0,6),[["O",3],["W",1],["Z",1],...T]);
  olderClockChecks++;
 }
 const U=[["W",t+2],...Q];
 for(const d of [1,2,3]){
  const [a]=replayMacros(B,U,[["O",d]],1);
  assert.deepEqual(a.l,[["O",1],["Z",d],...U]);
  largeWordWriteChecks++;
 }
 const [a]=replayMacros(E,[["O",2],...U],r,1);
 assert.deepEqual(a.l,[["O",1],["Z",1],...U]);
 largeWordWriteChecks++;
}
console.log("H452: checked",olderClockChecks,"prepared older clock routes through creation of the naked word");
console.log("H452: checked",largeWordWriteChecks,"prepared B/E births of the large-odd anchor");

let largeAnchorSourceChecks=0, smallOddSweepChecks=0;
for(let a=0;a<=6;a+=2)for(let h=1;h<=5;h+=2)for(let b=1;b<=2;b++){
 if(a+h<3)continue;
 const tail=[["Z",2],["W",b]], T=[["W",a+h],...tail];
 const trA=replayMacros(A,[["O",1],...(a?[["W",a]]:[]),...tail],[["W",h]],2);
 assert.deepEqual(trA.map(s=>s.q),[B,A]);
 assert.deepEqual(trA[0].l,T);assert.deepEqual(trA[1].l,[["O",1],["Z",1],...T]);
 const trC=replayMacros(C,[["O",1],...T],[["O",1]],2);
 assert.deepEqual(trC.map(s=>s.q),[B,A]);
 assert.deepEqual(trC[0].l,T);assert.deepEqual(trC[1].l,[["O",1],["Z",2],...T]);
 largeAnchorSourceChecks+=2;
}
for(let c=1;c<=6;c++)for(let b=1;b<=3;b++){
 const head=[["W",b]],right=[["W",1],["Z",1],["W",2],["O",c]];
 for(const [q,left,r] of [[B,head,[["O",2],["Z",1],...right]],[E,[["O",2],["Z",1],...head],right]]){
  const tr=replayMacros(q,left,r,3);
  assert.deepEqual(tr.map(s=>s.q),[A,B,A]);
  assert.deepEqual(tr[0].l,[["O",1],["Z",2],...head]);
  assert.deepEqual(tr[0].r,right);
  assert.deepEqual(tr[2].l,[["O",1],["Z",1],["W",1],["Z",2],...head]);
  assert.deepEqual(tr[2].r,[["W",2],["O",c]]);
  smallOddSweepChecks++;
 }
}
console.log("H452: checked",largeAnchorSourceChecks,"prepared A/C inputs to a large-odd writer");
console.log("H452: checked",smallOddSweepChecks,"prepared B/E inputs to the exceptional t=1 odd sweep");

let olderBExclusionChecks=0, olderAClockChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++)for(let d=1;d<=3;d++){
 const Q=[["W",t],["Z",2],["W",b]], X=[["Z",1],["W",d]], wr=[["W",1]];
 const startRight=[["O",1],...wr,["O",2],...X];
 const tr=replayMacros(B,Q,startRight,4);
 assert.deepEqual(tr.map(s=>s.q),[F,B,F,B]);
 assert.deepEqual(tr[0].l,[["O",1],["Z",1],...Q]);
 assert.deepEqual(tr[0].r,[...wr,["O",1],...X]);
 assert.deepEqual(tr[1].l,[["O",1],...Q]);
 assert.deepEqual(tr[1].r,[["O",1],...wr,["O",1],...X]);
 assert.deepEqual(tr[2].l,[["O",1],["Z",1],["O",1],...Q]);
 assert.deepEqual(tr[2].r,[...wr,...X]);
 assert.deepEqual(tr[3].l,[["O",2],...Q]);
 assert.deepEqual(tr[3].r,[["O",1],...wr,...X]);
 olderBExclusionChecks++;
}
for(let a=0;a<=6;a+=2)for(let j=2;j<=8;j+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",2],["W",b]], r=[["O",2],["Z",1],["W",2]];
 const [s]=replayMacros(A,[["O",1],...(a?[["W",a]]:[]),...Q],[["W",j],...r],1);
 assert.equal(s.q,A);
 assert.deepEqual(s.l,[["O",1],["W",a+j],...Q]);
 assert.deepEqual(s.r,r);
 olderAClockChecks++;
}
console.log("H452: checked",olderBExclusionChecks,"prepared routes from the word-headed B predecessor to the excluded older B");
console.log("H452: checked",olderAClockChecks,"prepared even-word A self-sweeps retaining the older clock suffix");

let olderNineClockChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",2],["W",b]], T=[["W",t],...Q], r=[["W",1],["O",1]];
 const sel=[["O",2],["Z",1],...r], rr=[["W",t+1],...sel];
 const afterOldA=[F,B,A,F,B,B,C];
 for(const [q,left,right,path] of [
  [B,[["W",b]],[["O",2],["Z",1],...rr],[A,A,...afterOldA]],
  [E,[["O",2],["Z",1],["W",b]],rr,[A,A,...afterOldA]],
  ...(t>=3?[[E,[["O",4],["W",1],...Q],[["W",t-1],...sel],[A,A,...afterOldA]]]:[]),
  [E,[["Z",1],["W",t+2],...Q],r,[C,A,F,B,A,F,B,B,C]]
 ]){
  assert.equal(path.length,9);
  const tr=replayMacros(q,left,right,path.length);
  assert.deepEqual(tr.map(s=>s.q),path);
  assert.deepEqual(tr.at(-1).l,[["O",2],["W",1],["O",2],...T]);
  assert.deepEqual(tr.at(-1).r,[["O",4]]);
  olderNineClockChecks++;
 }
}
console.log("H452: checked",olderNineClockChecks,"prepared surviving nine-step inputs to the no-reset C clock");

let olderElevenClockChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const Q=[["Z",2],["W",b]], T=[["W",t],...Q], r=[["W",1],["O",1]];
 const res=[["Z",1],...r], resultLeft=[["O",2],["W",1],["O",2],...T];
 for(const [w,eLeft] of [[t+1,[["O",2],["Z",1],["W",b]]],...(t>=3?[[t-1,[["O",4],["W",1],...Q]]]:[])]){
  for(const g of [1,2]){
   if(w<=g) continue;
   const right=g===1?[["O",3],...res]:[["O",1],["W",g-1],["O",2],...res];
   const startLeft=[["O",2],["W",w-g],...eLeft];
   const tr=replayMacros(C,startLeft,right,11);
   assert.deepEqual(tr.map(s=>s.q),[E,E,A,A,F,B,A,F,B,B,C]);
   assert.deepEqual(tr[1].l,eLeft);
   assert.deepEqual(tr[1].r,[["W",w],["O",2],...res]);
   assert.deepEqual(tr.at(-1).l,resultLeft);
   assert.deepEqual(tr.at(-1).r,[["O",4]]);
   olderElevenClockChecks++;
  }
 }
}
console.log("H452: checked",olderElevenClockChecks,"prepared eleven-step C routes through both bare E clock seeds");

let olderThirteenClockChecks=0;
for(let t=1;t<=9;t+=2)for(let b=1;b<=4;b++){
 const T=[["W",t],["Z",2],["W",b]], X=[["Z",1],["W",1],["O",1]];
 const eBody=[["O",1],["Z",1],["O",1],["W",b]];
 const expected=[E,E,C,B,A,A,F,B,A,F,B,B,C];
 for(const g of [1,2]){
  if(t+1<=g)continue;
  const right=g===1?[["O",3],...X]:[["O",1],["W",g-1],["O",2],...X];
  const tr=replayMacros(C,[["O",2],["W",t+1-g],...eBody],right,13);
  assert.deepEqual(tr.map(s=>s.q),expected);
  assert.deepEqual(tr[1].l,eBody);
  assert.deepEqual(tr[1].r,[["W",t+1],["O",2],...X]);
  assert.deepEqual(tr[2].l,[["O",1],["W",b]]);
  assert.deepEqual(tr[2].r,[["O",1],["Z",1],["W",t+1],["O",2],...X]);
  assert.deepEqual(tr[3].l,[["W",b]]);
  assert.deepEqual(tr[3].r,[["O",2],["Z",1],["W",t+1],["O",2],...X]);
  assert.deepEqual(tr.at(-1).l,[["O",2],["W",1],["O",2],...T]);
  assert.deepEqual(tr.at(-1).r,[["O",4]]);
  olderThirteenClockChecks++;
 }
}
console.log("H452: checked",olderThirteenClockChecks,"prepared thirteen-step C routes through the zero-left B writer");

let seedSweepInputs=0, seedWriteInputs=0;
for(const q of [1,2,4])for(let d=1;d<=3;d++){
 const L=[["Z",1],["W",2]], T=[["O",q],...L], longTail=[["Z",1],["W",1],["Z",1],["W",d]], shortTail=[["Z",2],["W",2],["O",2],["Z",1],["W",d]];
 const longRight=[["O",3],["Z",1],["W",d]], shortRight=[["O",1],["W",2],["O",2],["Z",1],["W",d]];
 for(let a=1;a<=3;a++)for(const v of [2,4]){
   for(const [suffix,steps,r] of [[longTail,[A,B,C],longRight],[shortTail,[A,C],shortRight]]){
     const tr=replayMacros(A,[["O",1],["W",a],...T],[["W",v],...suffix],steps.length);
     assert.deepEqual(tr.map(s=>s.q),steps);
     assert.deepEqual(tr.at(-1).l,[["O",2],["W",a+v],...T]);
     assert.deepEqual(tr.at(-1).r,r);
     seedSweepInputs++;
   }
 }
 for(const v of [0,1,2,3]){
  const left=v===0?[["O",q+2],...L]:[["O",2],["W",v],...T];
  for(const [suffix,steps,r] of [
    [[["Z",2],["W",1],["Z",1],["W",d]],[B,C],longRight],
    [[["Z",3],["W",2],["O",2],["Z",1],["W",d]],[C],shortRight]
  ]){
    const tr=replayMacros(B,left,[["O",1],...suffix],steps.length);
    assert.deepEqual(tr.map(s=>s.q),steps);
    assert.deepEqual(tr.at(-1).l,[["O",2],["W",v+1],...T]);
    assert.deepEqual(tr.at(-1).r,r);
    seedWriteInputs++;
  }
 }
}
console.log("H452: checked",seedSweepInputs,"prepared even-sweep inputs to the two C seed clocks");
console.log("H452: checked",seedWriteInputs,"prepared single-zero writes to the two C seed clocks");

let rightClockLiteralChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const anchor=[["Z",1],["W",w],["O",d]];
 const [b]=replayMacros(B,[["O",2],["W",1]],[["W",1],...anchor],1);
 assert.equal(b.q,C);assert.deepEqual(b.r,[["O",3],...anchor]);
 const [a]=replayMacros(A,[["O",1]],[["O",5],...anchor],1);
 assert.equal(a.q,F);assert.deepEqual(a.r,[["W",1],["O",2],...anchor]);
 const [e]=replayMacros(C,[["O",2],["W",1]],[["O",3],...anchor],1);
 assert.equal(e.q,E);assert.deepEqual(e.r,[["W",1],["O",2],...anchor]);
 const [c]=replayMacros(B,[["O",2],["W",1]],[["W",1],["O",2],...anchor],1);
 assert.equal(c.q,C);assert.deepEqual(c.r,[["O",5],...anchor]);
 rightClockLiteralChecks+=4;
}
console.log("H452: checked",rightClockLiteralChecks,"prepared literal transitions of the two wide right clocks");

let rightBTwoAInputChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const left=[["O",1],["W",2],["Z",2],["W",d]], key=[["W",1],["Z",1],["W",w],["O",d]];
 const [short]=replayMacros(A,left,[["Z",1],...key],1);
 assert.equal(short.q,B); assert.deepEqual(short.r,key);
 const long=replayMacros(A,left,[["O",1],["Z",1],...key],3);
 assert.deepEqual(long.map(s=>s.q),[F,B,B]);
 assert.deepEqual(long[0].r,[["Z",2],...key]);
 assert.deepEqual(long[1].r,[["O",1],["Z",2],...key]);
 assert.deepEqual(long[2].r,key);
 rightBTwoAInputChecks+=2;
}
console.log("H452: checked",rightBTwoAInputChecks,"prepared routes from the two A right heads to the shared B precursor");

let eOneWordResetChecks=0, preparedCEntryChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const r=[["W",w],["O",d]];
 for(const t of [[["O",1],["Z",2],["W",2]],[["Z",1],["W",2]]]){
  const [s]=replayMacros(E,[["O",1],["W",1],...t],r,1);
  assert.equal(s.q,E);assert.deepEqual(s.l,t);assert.deepEqual(s.r,[["W",1],["Z",1],...r]);
  eOneWordResetChecks++;
 }
 const [s]=replayMacros(C,[["O",2],["Z",1],["W",2]],[["O",1],["Z",1],...r],1);
 assert.equal(s.q,E);
 assert.deepEqual(s.r,[["W",1],["Z",1],...r]);
 preparedCEntryChecks++;
}
console.log("H452: checked",eOneWordResetChecks,"prepared W1/Z1/W resets and",preparedCEntryChecks,"locally possible but blank-unreachable C entries");

let aOneZeroKeyBChecks=0, aOneZeroKeyEChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const r=[["W",w],["O",d]], head=[["Z",1],["W",1],["Z",1],...r];
 const goal=[["O",1],...head];
 const one=replayMacros(F,[["O",1],["W",2]],[["Z",1],...goal],2);
 const three=replayMacros(F,[["O",3],["W",2]],head,2);
 for(const route of [one,three]){
   assert.deepEqual(route.map(x=>x.q),[B,A]);
   assert.deepEqual(route[0].r,[["O",1],["Z",1],...goal]);
   assert.deepEqual(route[1].r,goal);
   aOneZeroKeyBChecks++;
 }
 const e=replayMacros(E,[["O",1],["W",1],["O",1],["Z",d+1],["W",2]],r,2);
 assert.deepEqual(e.map(x=>x.q),[E,A]);
 assert.deepEqual(e[0].r,[["W",1],["Z",1],...r]);
 assert.deepEqual(e[1].r,goal);
 aOneZeroKeyEChecks++;
}
console.log("H452: checked",aOneZeroKeyBChecks,"prepared F/B routes and",aOneZeroKeyEChecks,"prepared E reset routes to the O1/Z1/W1/Z1/W A head");
let aOneZeroKeyECChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const r=[["W",w],["O",d]], head=[["Z",1],["W",1],["Z",1],...r];
 const goal=[["O",1],...head];
 const route=replayMacros(E,[["O",1],["W",1],["O",1],["Z",1],["W",2]],r,3);
 assert.deepEqual(route.map(x=>x.q),[E,C,A]);
 assert.deepEqual(route[0].r,[["W",1],["Z",1],...r]);
 assert.deepEqual(route[1].r,goal);
 assert.deepEqual(route[2].r,goal);
 aOneZeroKeyECChecks++;
}
console.log("H452: checked",aOneZeroKeyECChecks,"prepared E reset routes through C to the O1/Z1/W1/Z1/W A head");
let aOneZeroKeyECEmptyChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const r=[["W",w],["O",d]], goal=[["O",1],["Z",1],["W",1],["Z",1],...r];
 const route=replayMacros(E,[["O",1],["W",1],["O",1]],r,3);
 assert.deepEqual(route.map(x=>x.q),[E,C,A]);
 assert.deepEqual(route[1].l,[]);
 assert.deepEqual(route[2].r,goal);
 aOneZeroKeyECEmptyChecks++;
}
console.log("H452: checked",aOneZeroKeyECEmptyChecks,"prepared E reset routes through left-empty C to the O1/Z1/W1/Z1/W A head");
let aZeroKeyChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const goal=[["Z",1],["W",1],["Z",1],["W",w],["O",d]];
 const as=replayMacros(A,[["O",1]],[["W",2],...goal],1);
 const bs=replayMacros(B,[],[["O",2],["W",1],...goal],1);
 for(const [a] of [as,bs]){
  assert.equal(a.q,A); assert.deepEqual(a.r,goal); aZeroKeyChecks++;
 }
}
console.log("H452: checked",aZeroKeyChecks,"prepared right-word sweeps to the Z1/W1/Z1/W A head");

let longKeyWriterPrepared=0, emptyKeyPrepared=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const r=[["W",w],["O",d]], base=[["W",1],["Z",1],...r];
 const bare=replayMacros(E,[["Z",1],["O",1]],[["W",2*d-1],["Z",1],...base],3);
 assert.deepEqual(bare.map(x=>x.q),[C,B,A]);
 assert.deepEqual(bare[1].l,[]);
 assert.deepEqual(bare[2].r,[["Z",1],...base]);
 emptyKeyPrepared++;
 const route=replayMacros(E,[["O",1],["W",1],["Z",1],["W",d]],r,6);
 assert.deepEqual(route.map(x=>x.q),[E,C,A,F,B,A]);
 assert.equal(route[2].l[0][1],3);
 assert.deepEqual(route[2].r,[["O",1],...base]);
 assert.deepEqual(route[3].r,[["Z",1],...base]);
 assert.deepEqual(route[4].r,[["O",1],["Z",1],["O",1],["Z",1],...base]);
 assert.deepEqual(route[5].r,[["O",1],["Z",1],...base]);
 longKeyWriterPrepared++;
}
console.log("H452: checked",longKeyWriterPrepared,"prepared long-key writer reset paths and",emptyKeyPrepared,"left-empty B paths from bare E");

require("./h452-key-scope-grid.cjs");

let unpairedOddPrepared=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const k=[["W",1],["Z",1],["W",w],["O",d]];
 for(const [input,n] of [
  [[["O",1],["Z",1],...k],1],
  [[["O",1],["W",2],...k.slice(1)],3],
  [[["O",1],["W",1],["O",2*d],...k],2*d+3],
 ]){
  const [u]=replayMacros(F,input,[],1);
  assert.equal(u.q,B);
  assert.deepEqual(u.l,[["O",n],...k]);
  assert.deepEqual(u.r,[["O",1]]);
  unpairedOddPrepared++;
 }
}
console.log("H452: checked",unpairedOddPrepared,"prepared unpaired F routes to an odd left carrier");
require("./h452-odd-left-key-grid.cjs");

{
 const input=[["O",1],["W",2],["Z",1],["W",1]], r=[["O",1],["Z",2],["W",3]];
 const path=replayMacros(A,input,r,8), elapsed=[];
 for(const x of path)elapsed.push((elapsed.at(-1)??0)+x.k);
 assert.equal(path[4].q,E);
 assert.deepEqual(path[4].l,[["O",1],["W",1],["Z",1],["W",1]]);
 assert.equal(elapsed[4],12);
 assert.equal(path[7].q,A);
 assert.equal(path[7].l[0][1],3);
 assert.equal(elapsed[7],18);
 console.log("H452: guard-valid prepared W2 selector hits the E reset at literal tick 12 and A/O3 at tick 18");
}
require("./h452-right-word-one-grid.cjs");

let pairedEvenCycleChecks=0,longSelectorChecks=0;
for(let w=1;w<=4;w++)for(let d=1;d<=3;d++){
 const k=[["W",1],["Z",1],["W",w],["O",d]];
 for(const n of [1,3,5]){
  const cycle=replayMacros(B,[["O",n],...k],[["O",1],["W",2]],2);
  assert.deepEqual(cycle.map(x=>x.q),[F,B]);
  assert.deepEqual(cycle[1].l,[["O",n+1],...k]);
  assert.deepEqual(cycle[1].r,[["O",1],["Z",1],["O",1],["W",1]]);
  pairedEvenCycleChecks++;
 }
 const a=replayMacros(A,[["O",1],["Z",1],["W",w],["O",d]],[["W",2],["O",d+2]],4);
 assert.deepEqual(a.map(s=>s.q),[A,F,B,F]);
 assert.deepEqual(a[0].l,[["O",1],["W",2],["Z",1],["W",w],["O",d]]);
 assert.deepEqual(a[2].l,[["O",3],...k]);
 assert.equal(a[2].r[1][0],"W");
 longSelectorChecks++;
}
console.log("H452: checked",pairedEvenCycleChecks,"prepared buried-odd/even paths and",longSelectorChecks,"prepared longer A selectors");

{
 const [c]=replayMacros(B,[["O",2],["W",1]],[["W",1],["O",2]],1);
 assert.equal(c.q,C);
 assert.deepEqual(c.r,[["O",5]]);
 console.log("H452: prepared B right W1/O2 would make C right O5; the root proof is needed");
}
require("./h452-right-three-grid.cjs");

{
 // Prepared, not from the blank seed: the W2/O2 predecessor exclusion needs root history.
 const path=replayMacros(E,[["Z",1],["O",1],["W",1]],[["W",2],["O",2]],40);
 const snapshots=[];
 for(const x of path) snapshots.push({q:x.q,l:x.l,r:x.r,t:(snapshots.at(-1)?.t??0)+x.k});
 const b=snapshots.find(x=>x.t===22);
 assert.equal(b.q,B);
 assert.deepEqual(b.l,[["W",2],["Z",1],["W",1]]);
 assert.deepEqual(b.r,[["O",3]]);
 const z=snapshots.find(x=>x.l.some(([token,n])=>token==="Z"&&n>=3));
 assert.equal(z.t,30);
 console.log("H452: prepared E/X W1 against W2 O2 makes B word/right O3 at literal tick 22 and long zero at 30");
}

{
 const check = require("./h452-protected-prefix-census.cjs").scan(5_000_000);
 assert.equal(check.scanned, 5_000_000);
 assert.deepEqual(check.counts, {largeOddDonor:3});
 const {s,i,t}=check.first.largeOddDonor;
 assert.equal(i,3357);
 assert.equal(t,66921);
 assert.deepEqual(s.l,[["O",3],["W",53],["Z",2],["W",2],["O",2]]);
 assert.deepEqual(s.r,[["W",2],["O",2],["W",64],["O",2],["W",10]]);
 const before = exec(A,[],t);
 assert.equal(before.q,E);
 assert.equal(before.t,t);
 assert.deepEqual(before.ones,physical(s));
 const after=macroStep(s), next=exec(A,[],t+after.k);
 assert.equal(next.q,A);
 assert.equal(next.t,66924);
 assert.deepEqual(after.l.slice(0,5),[["O",1],["Z",1],["O",1],["W",53],["Z",2]]);
 assert.deepEqual(next.ones,physical(after));
 console.log("H452: literal blank replay confirms the E/O3 large-odd donor at tick 66921 and its A output at 66924");
}

{
 const {classesAt}=require("./h452-protected-prefix-census.cjs");
 const q=[["W",53],["Z",2],["W",2],["O",2]], r=[["W",2],["O",2],["W",1]];
 const path=replayMacros(E,[["O",3],...q],r,86);
 let ticks=0;
 for(const [i,s] of path.entries()){
   ticks+=s.k;
   if(i<85)classesAt(s,k=>assert(!(/^(short|pair|wide|frontier-|largeOddBareFactor)/.test(k)),JSON.stringify({i,k,s})));
   if(i===7){
     assert.equal(ticks,29);
     assert.equal(s.q,A);
     assert.deepEqual(s.l,[["O",1],["W",1],["O",2],["W",1],["Z",1],["O",1],...q]);
   }
   if(i===82){
     assert.equal(ticks,279);
     assert.equal(s.q,E);
     assert.deepEqual(s.l,[["Z",1],["O",1],...q]);
   }
   if(i===85){
     assert.equal(ticks,288);
     assert.equal(s.q,F);
     assert.deepEqual(s.l,[["O",1],["Z",2],...q]);
   }
 }
 const left=[["Z",1],["W",1],["Z",1],["O",1],...q], right=[["W",63],["O",2],["W",18]];
 const recovery=replayMacros(E,left,right,5);
 assert.equal(recovery.reduce((t,s)=>t+s.k,0),9);
 assert.equal(recovery.at(-1).q,A);
 assert.deepEqual(recovery.at(-1).l,[["O",1],["W",54],...q.slice(1)]);
 console.log("H452: prepared W2/O2 shield can reopen at tick 279; zero-shield recovery consumes X in nine literal steps");
}

{
 const {execFileSync}=require("node:child_process");
 const path=require("node:path");
 const result=execFileSync(process.execPath,[path.join(__dirname,"h452-even-clock-generator.cjs"),"--verify"],{encoding:"utf8"});
 console.log(result.trim());
 const q=[["W",53],["Z",2],["W",2],["O",2]];
 for(const [a,b] of [[4,4],[6,10],[8,16],[64,10]]){
   const trace=replayMacros(E,[["O",3],...q],[["W",2],["O",2],["W",a],["O",2],["W",b]],132);
   for(const s of trace){
     if(s.q===E){
       assert.notDeepEqual(s.l,[["Z",1],["O",1],...q]);
       assert.notDeepEqual(s.l,[["O",1],["Z",1],["O",1],...q]);
     }
   }
   assert.deepEqual(trace.at(-1).l,[["O",1],["W",54],...q.slice(1)]);
   assert.deepEqual(trace.at(-1).r,[["O",1],["Z",1],["W",a-1],["O",2],["W",b+8]]);
 }
 // A third even block is not covered by the two-block certificate.
 const q2=[["W",39],["Z",2],["W",2],["O",2]];
 const bad=replayMacros(E,[["O",3],...q2],[["W",2],["O",2],["W",4],["O",2],["W",4],["O",2],["W",4]],353);
 assert.equal(bad.slice(0,350).reduce((s,c)=>s+c.k,0),3935);
 assert.equal(bad[349].q,E);
 assert.deepEqual(bad[349].l,[["Z",1],["O",1],...q2]);
 assert.equal(bad[352].q,F);
 assert.deepEqual(bad[352].l.slice(0,3),[["O",1],["Z",2],["W",39]]);
 console.log("H452: four literal even-clock recoveries; three even tail blocks instead expose X at tick 3935");
}

{
 const original=[["W",39],["Z",2],["W",2],["O",2]];
 const donors=[
  [8552059,E,[["O",3],...original],[["W",2],["O",2],["W",102],["O",2],["W",98],["O",2],["W",994],["O",2],["W",130]]],
  [9184507,A,[["O",1],["W",40],...original.slice(1)],[["O",1],["Z",1],["W",101],["O",2],["W",90],["O",2],["W",962],["O",2],["W",258]]],
 ];
 for(const [t,q,l,r] of donors){
  const literal=exec(A,[],t);
  assert.equal(literal.q,q);
  assert.equal(literal.t,t);
  assert.deepEqual(literal.ones,physical({q,l,r}));
 }
 const prepared=replayMacros(E,[["O",3],...original],
    [["W",2],["O",2],["W",4],["O",2],["W",6],["O",2],["W",6],["O",2],["W",4]],782);
 assert.equal(prepared.reduce((sum,c)=>sum+c.k,0),14713);
 assert.equal(prepared.at(-1).q,E);
 assert.deepEqual(prepared.at(-1).l,[["Z",1],["O",1],...original]);
 console.log("H452: literal four-block blank recovery confirms 8552059→9184507; the smaller prepared clock exposes X at 14713");
}

{
 let checked=0;
 for(const j of [0,1,2,4])for(const w of [1,2,5,12]){
  const L=[["W",39],["Z",2],["W",2],["O",2]], R=[["O",2],["W",3]];
  const p=replayMacros(B,[["O",j+4],...L],[["O",1],["Z",1],["O",1],["Z",1],["W",w+1],...R],7);
  assert.deepEqual(p.map(s=>s.q),[A,F,B,B,C,E,E]);
  assert.deepEqual(p.at(-1).l,[["O",j+3],...L]);
  assert.deepEqual(p.at(-1).r,[["W",2],["O",2],["W",w],...R]);
  checked++;
 }
 console.log("H452: checked",checked,"prepared exact seven-step tall E clock paths");
}

{
 let checked=0;
 for(const j of [0,1,3])for(const w of [1,3,7]){
  const L=[["W",3],["Z",1],["O",1]], R=[["O",2],["W",4]];
  const path=replayMacros(E,[["Z",1],["W",2],["O",j+4],...L],[["W",w+1],...R],11);
  assert.deepEqual(path.at(-1).l,[["O",j+6],...L]);
  assert.deepEqual(path.at(-1).r,[["W",2],["O",2],["W",w],...R]);
  checked++;
 }
 console.log("H452: checked",checked,"prepared excessive-tall E clock paths through the earlier buried E");
}

{
 // Both exact older sources and the copied-word predecessor, using the
 // primitive sparse-tape simulator at each independently transcribed boundary.
 const L=[["W",3],["Z",2],["W",2]], tail=[["O",2],["W",4]];
 const outL=[["O",3],...L], outR=[["W",2],["O",2],["W",4],...tail];
 const variants=[
    [B,[["O",1],...L],[["O",1],["W",1],["O",2],["Z",1],["W",5],...tail],13,29],
    [E,[["Z",1],["W",2],["O",1],...L],[["W",5],...tail],11,21],
    [C,[["O",2],["W",4],["Z",1],["W",2],["O",1],...L],[["O",3],["W",4]],13,35],
 ];
 for(const [q,l,r,n,t] of variants){
   const trail=replayMacros(q,l,r,n);
   assert.equal(trail.reduce((s,c)=>s+c.k,0),t);
   assert.equal(trail.at(-1).q,E);
   assert.deepEqual(trail.at(-1).l,outL);
   assert.deepEqual(trail.at(-1).r,outR);
 }
 // The B/O1/Z2 carry reproduces its exact C state, without choosing its own history.
 for(const j of [0,1,7])for(const w of [1,3]){
   const left=[["Z",1],["W",2],["O",1],...L];
   const p=replayMacros(B,[["O",2],...(j?[["W",j]]:[]),...left],[["O",1],["Z",2],["W",w+1],...tail],2);
   assert.equal(p[1].q,C);
   assert.deepEqual(p[1].l,[["O",2],["W",j+1],...left]);
   assert.deepEqual(p[1].r,[["O",3],["W",w],...tail]);
 }
 console.log("H452: independently replayed both tall-donor sources, word copying, and six preceding B carries");
}

{
 const L=[["W",3],["Z",2],["W",2]], tail=[["O",2],["W",4]];
 const el=[["Z",1],["W",1],["Z",1],["W",3],["Z",1],["W",2],["O",1],...L];
 const er=[["W",5],...tail];
 const t=replayMacros(E,el,er,22);
 assert.equal(t.at(-1).q,E);
 assert.deepEqual(t.at(-1).l,[["O",3],...L]);
 assert.deepEqual(t.at(-1).r,[["W",2],["O",2],["W",4],["O",2],["W",4],...tail]);
 console.log("H452: literal 22-boundary replay confirms the deep bare-E copy");
}

{
 // The old left payload is preserved both by a bare E strip and by the
 // later copy from the deep bare E. The seed affects the right remainder.
 let checked=0;
 for(const v of [1,2,7,14])for(const w of [1,3,7])
 for(const seed of [[["O",1]],[["O",3],["W",5],["O",2],["W",3]]]){
   const payload=[["W",1],["Z",1],["W",v],["Z",1],["W",2],["O",1],["W",3],["Z",2],["W",2]];
   const path=replayMacros(C,[["O",2],["W",w],["O",2],...payload],seed,3);
   const target=seed.length===1 ? [["W",w+1]] : [["W",w+1],["O",2],...seed.slice(1)];
   assert.deepEqual(path.map(x=>x.q),[E,E,A]);
   assert.deepEqual(path[1].l,[["O",2],...payload]);
   assert.deepEqual(path[1].r,target);
   assert.deepEqual(path[2].l,[["O",1],["Z",1],...payload]);
   assert.deepEqual(path[2].r,target);
   checked++;
 }
 // The surviving A case is not merely a formal branch: this shallow real
 // packet is handled by A→B→A, though it is not the selected deep payload.
 const l=[["O",1],["Z",1],["W",1],["Z",1],["W",1],["Z",1],["O",1]];
 const r=[["W",1],["Z",1],["W",6],["O",2],["W",6]];
 const actual=exec(A,[],1326);
 assert.equal(actual.q,A);
 assert.deepEqual(actual.ones,physical({q:A,l,r}));
 const path=replayMacros(A,l,r,2);
 assert.deepEqual(path.map(x=>x.q),[B,A]);
 assert.deepEqual(path[1].l,[["O",1],["Z",1],["W",1],...l.slice(1)]);
 console.log("H452: checked",checked,"prepared deep packet sources; shallow A→B writer confirmed from blank");
}

{
 // Check the 18-macro carrier without using the Lean transition functions.
 // The first two inputs also appear on the literal blank run.
 const witnesses=[
   [66429,63,9,[["W",2],["O",1],["W",53],["Z",2],["W",2],["O",2]],[]],
   [8420451,101,101,[["W",2],["O",1],["W",39],["Z",2],["W",2],["O",2]],
       [["O",2],["W",1002],["O",2],["W",98]]],
 ];
 for(const v of [1,2,7,14])for(const w of [2,3,7])
   witnesses.push([null,v,w,[["W",2],["O",1],["W",3],["Z",2],["W",2]],[]]);
 for(const [tick,v,w,T,R] of witnesses){
   const P=[["Z",1],["W",v],["Z",1],...T];
   const l=[["W",v+2],["Z",1],...T],r=[["O",1],["W",w],...R];
   if(tick!==null){
     const x=exec(A,[],tick);
     assert.equal(x.q,C);
     assert.deepEqual(x.ones,physical({q:C,l,r}));
   }
   const tr=replayMacros(C,l,r,18);
   assert.deepEqual(tr[10].l,[["O",1],...P]);
   assert.deepEqual(tr[10].r,[["W",2],["O",2],["W",w-1],...R]);
   assert.deepEqual(tr[13].l,[["O",3],["W",1],...P]);
   assert.deepEqual(tr[13].r,[["O",1],["Z",1],["O",1],["W",w-1],...R]);
   assert.deepEqual(tr[17].l,[["O",1],["W",1],["O",2],["W",1],...P]);
   assert.deepEqual(tr[17].r,[["W",w-1],...R]);
 }
 console.log("H452: checked the 18-boundary W1 carrier from two literal blank checkpoints and 12 prepared sources");
}

{
 // Complete early-A to recovered-A finite two-word ancestry.
 const inputs=[[65722,66,6,53,2,[["O",2]]]];
 for(const N of [6,8,14,24])for(const M of [2,4,8])
   inputs.push([null,N,M,3,2,[["O",2]]]);
 for(const [tick,N,M,k,b,L] of inputs) {
   const Q=[["Z",2],["W",b],...L], tagged=[["W",k],...Q];
   const l=[["O",1],["Z",1],["W",2],["O",1],...tagged];
   const r=[["W",N],["O",2],["W",M]];
   if(tick!==null) {
     const x=exec(A,[],tick);
     assert.equal(x.q,A);
     assert.deepEqual(x.ones,physical({q:A,l,r}));
   }
   const tr=replayMacros(A,l,r,202);
   assert.equal(tr[41].q,E);
   assert.deepEqual(tr[41].l,[["O",2],["W",1],["Z",1],["W",N-3],["Z",1],["W",2],["O",1],...tagged]);
   assert.deepEqual(tr[41].r,[["W",M+4]]);
   assert.equal(tr[69].q,E);
   assert.deepEqual(tr[69].l,[["O",3],...tagged]);
   assert.deepEqual(tr[69].r,[["W",2],["O",2],["W",N-2],["O",2],["W",M+4]]);
   for(const s of tr.slice(69))if(s.q===E) {
     assert.notDeepEqual(s.l,[["Z",1],["O",1],...tagged]);
     assert.notDeepEqual(s.l,[["O",1],["Z",1],["O",1],...tagged]);
   }
   const f=tr.at(-1);
   assert.equal(f.q,A);
   assert.deepEqual(f.l,[["O",1],["W",k+1],...Q]);
   assert.deepEqual(f.r,[["O",1],["Z",1],["W",N-3],["O",2],["W",M+12]]);
   if(tick!==null) {
     const finalTick=tick+tr.reduce((sum,c)=>sum+c.k,0);
     const x=exec(A,[],finalTick);
     assert.equal(x.q,A);
     assert.deepEqual(x.ones,physical(f));
   }
 }
 console.log("H452: complete 202-macro recovery independently replayed from the blank prefix and 12 prepared two-word ancestors");
}

require("./h452-four-ancestor-replay.cjs");

{
 // Exact recovery of this early two-word packet is not an all-time safety
 // invariant on prepared tapes: a later, different branch stops at F0.
 const l=[["O",1],["Z",1],["W",2],["O",1],["W",1],["Z",2],["W",2],["O",1]];
 const r=[["W",6],["O",2],["W",2]];
 const trace=replayMacros(A,l,r,202);
 assert.equal(trace.at(-1).q,A);
 assert.deepEqual(trace.at(-1).l,[["O",1],["W",2],["Z",2],["W",2],["O",1]]);
 assert.deepEqual(trace.at(-1).r,[["O",1],["Z",1],["W",3],["O",2],["W",14]]);
 const wide={q:F,l:[["O",1],["Z",2],["W",1],["O",1]],
   r:[["Z",1],["O",1],["W",2],["O",2],["W",26]]};
 const short={q:E,l:[["Z",1],["W",1],["O",1]],r:[["W",2],["O",2],["W",30]]};
 for(const [t,s] of [[4713,wide],[6079,short]]) {
   const x=exec(A,physical({q:A,l,r}),t);
   assert.equal(x.q,s.q);
   assert.deepEqual(x.ones,physical(s));
 }
 const outcome=exec(A,physical({q:A,l,r}),6087);
 assert.equal(outcome.t,6086);
 assert.equal(outcome.q,F);
 assert(outcome.halted);
 assert(!outcome.ones.includes(0));
 console.log("H452: an in-family prepared tape recovers at +202 macros but later halts at literal step 6086");
}

{
 // Three concatenated relays insert three right word blocks. Each new
 // odd first word becomes an even word behind an O2 separator.
 const T=[["W",3],["Z",2],["W",5],["O",2]];
 const l=[["O",3],["Z",1],["W",5],["Z",1],["W",1],["Z",1],
   ["W",9],["Z",1],["W",1],["Z",1],["W",13],["Z",1],...T];
 const r=[["O",1],["W",7],["O",2],["W",4]];
 const path=replayMacros(A,l,r,32);
 assert.deepEqual(path[9].r,[["O",1],["W",7],["O",2],["W",6],["O",2],["W",4]]);
 assert.deepEqual(path[20].r,[["O",1],["W",11],["O",2],["W",6],["O",2],["W",6],["O",2],["W",4]]);
 assert.equal(path[31].q,C);
 assert.deepEqual(path[31].l,T);
 assert.deepEqual(path[31].r,[["O",1],["W",15],["O",2],["W",10],["O",2],["W",6],["O",2],["W",6],["O",2],["W",4]]);
 console.log("H452: literal three-word relay chain agrees across all 32 boundaries");
}

{
 // The recursive proof covers odd as well as even numbers of blocks.
 // Literal tape steps are advanced independently at every boundary.
 for (const widths of [[4,2],[4,10,2],[6,14,10],[4,10,34,2],[4,10,34,130,2]]) {
   const Q=[["Z",2],["W",2],["O",2]], tagged=[["W",7],...Q];
   const expand=ws=>ws.flatMap(w=>[["O",2],["W",w]]);
   const hazard1=[["Z",1],["O",1],...tagged];
   const hazard2=[["O",1],...hazard1];
   const mk=q=>({q,l:[["O",3],...tagged],r:[["W",2],...expand(widths)]});
   let s=mk(E), ticks=0, literal={q:E,ones:physical(s)};
   const n=144*4**(widths.length-2)-12;
   for(let i=1;i<=n;i++) {
     s=macroStep(s);assert(s);
     literal=exec(literal.q,literal.ones,s.k);
     assert.equal(literal.q,s.q);
     assert.equal(literal.t,s.k);
     assert(!literal.halted);
     assert.deepEqual(literal.ones,physical(s));
     ticks+=s.k;
     if(s.q===E) {
       assert.notDeepEqual(s.l,hazard1);
       assert.notDeepEqual(s.l,hazard2);
     }
   }
   const rest=widths.slice(1).map((w,j)=>w+(j===widths.length-2?1:-1)*8*4**j);
   assert.equal(s.q,A);
   assert.deepEqual(s.l,[["O",1],["W",8],...Q]);
   assert.deepEqual(s.r,[["O",1],["Z",1],["W",widths[0]-1],...expand(rest)]);
   assert(Number.isSafeInteger(ticks));
 }
 console.log("H452: recursive two- through five-word recovery agrees with independent literal replay");
}

{
 // Start before the donor, with a shorter C right clock. Use literal
 // execution and compare every intermediate boundary to the macro map.
 for (const [v,x,input] of [[3,12,[2]],[3,12,[42,2]],[5,14,[42,162,2]]]) {
   const T=[["Z",2],["W",2],["O",2]], tagged=[["W",7],...T];
   const expand=ws=>ws.flatMap(w=>[["O",2],["W",w]]);
   const sweep=(ws,k)=>ws.map((w,j)=>w+(j===ws.length-1?1:-1)*k*4**j);
   const hazard1=[["Z",1],["O",1],...tagged];
   const hazard2=[["O",1],...hazard1];
   let s={q:C,l:[["W",v+2],["Z",1],["W",2],["O",1],...tagged],
     r:[["O",1],["W",x+1],...expand(input)]};
   let literal={q:C,ones:physical(s)};
   const n=input.length-1, donor=144*4**n+15, end=720*4**n+3;
   for(let i=1;i<=end;i++){
     s=macroStep(s);assert(s);
     literal=exec(literal.q,literal.ones,s.k);
     assert.equal(literal.q,s.q);
     assert.equal(literal.t,s.k);
     assert(!literal.halted);
     assert.deepEqual(literal.ones,physical(s));
     if(i===donor){
       assert.equal(s.q,E);
       assert.deepEqual(s.l,[["O",3],...tagged]);
       assert.deepEqual(s.r,[["W",2],...expand([v+1,x-2,...sweep(input,8)])]);
     }
     if(i>=donor&&s.q===E){
       assert.notDeepEqual(s.l,hazard1);
       assert.notDeepEqual(s.l,hazard2);
     }
   }
   assert.equal(s.q,A);
   assert.deepEqual(s.l,[["O",1],["W",8],...T]);
   assert.deepEqual(s.r,[["O",1],["Z",1],["W",v],...expand([x-10,...sweep(input,40)])]);
 }
 console.log("H452: recursive ancestry and recovery agree literally for three-, four-, and five-word donors");
}

{
 // The short-core case uses two regular children rather than four.
 const tail=[["Z",2],["W",5],["O",2]];
 const l=[["O",3],["W",1],["Z",1],["W",3],...tail];
 const r=[["O",1],["Z",1],["O",1],["W",4],["O",2],["W",10],["O",2],["W",2]];
 const path=replayMacros(B,l,r,563);
 const f=path.at(-1);
 assert.equal(f.q,B);
 assert.deepEqual(f.l,[["O",2],["W",4],...tail]);
 assert.deepEqual(f.r,[["W",3],["O",2],["W",2],["O",2],["W",34]]);
 assert(path.every(s=>s.q!==E || !s.l.length || s.l[0][0]!=="O" || s.l[0][1]!==3));
 console.log("H452: literal 563-step short core agrees and contains no E/O3 boundary");
}

{
 // Prepared F/O1-W4 periods, with sufficient charge for every repeat.
 for(const [p,reps,ws] of [[5,2,[14,6]],[7,3,[20,74,2]]]){
   const T=[["Z",1],["W",5],["O",2]];
   const pack=w=>w.flatMap((v,i)=>[...(i?[["O",2]]:[]),["W",v]]);
   let s={q:F,l:[["O",1],["W",4],["Z",1],["W",p],...T],r:[["Z",1],["O",1],...pack(ws)]};
   let literal={q:F,ones:physical(s)};
   const n=reps*27*4**ws.length;
   for(let i=1;i<=n;i++){
     s=macroStep(s);assert(s);
     literal=exec(literal.q,literal.ones,s.k);
     assert.equal(literal.q,s.q);assert.equal(literal.t,s.k);assert(!literal.halted);
     assert.deepEqual(literal.ones,physical(s));
     assert(s.q!==E||s.l[0]?.[0]!=="O"||s.l[0][1]!==3);
   }
   const out=ws.map((w,i)=>w+(i===ws.length-1?1:-1)*reps*6*4**i);
   assert.equal(s.q,F);
   assert.deepEqual(s.l,[["O",1],["W",4],["Z",1],["W",p-2*reps],...T]);
   assert.deepEqual(s.r,[["Z",1],["O",1],...pack(out)]);
 }
 console.log("H452: batched F/O1-W4 cycles match literal execution and contain no E/O3 checkpoint");
}
