// Independent executable transcription of H452's guarded word-stack map.
// Model and source soundness: Google DeepMind Cryptids, Apache-2.0,
// revision ab67d842db2f8a93efec9419fcdcb9ed19f495df, H452/PriorGuarded.lean.
// This runner does not implement the upstream DFA guard and is not a proof.
// Counters here are actual token multiplicities (the Lean d field is one less).
"use strict";
const assert = require("node:assert/strict");
const [A,B,C,E,F]=[0,1,2,4,5];
const S=(q,l,r,k)=>({q,l,r,k});
const tag=x=>x?.[0], n=x=>x?.[1]??0;
const tail=(t,k,x)=>k ? [[t,k],...x] : x;
function push(t,k,x) {
  if(!k) return x;
  return tag(x[0])===t ? [[t,k+n(x[0])],...x.slice(1)] : [[t,k],...x];
}
function zero(k,x) {
  if(!k || !x.length) return x;
  if(tag(x[0])!=="O" || n(x[0])<2) return push("Z",k,x);
  return tail("Z",k-1,push("W",1,tail("O",n(x[0])-2,x.slice(1))));
}
function pairs(k,x) {
  if(!k) return x;
  const r=[];
  for(let i=1;i<k;i++) r.push(["Z",1],["O",1]);
  return r.concat(zero(1,push("O",1,x)));
}
const o=(k,x)=>push("O",k,x), w=(k,x)=>push("W",k,x);
function step({q,l,r}) {
  const x = (q===A||q===B) ? r : l;
  const t=tag(x[0]), d=n(x[0]), u=tag(x[1]), e=n(x[1]);
  const xs=x.slice(1), ys=x.slice(2);
  if(q===A) {
    if(!t || t==="Z"&&d===1) return S(B,o(1,l),xs,1);
    if(t==="Z") return S(C,o(1,l),o(1,tail("Z",d-2,xs)),2);
    if(t==="O") return S(F,l,zero(1,tail("O",d-1,xs)),1);
    const k=d-1;
    const L=w(k,zero(1,o(1,l)));
    return k%2 ? S(A,o(1,L),xs,8*(k+1)) : S(B,L,o(1,xs),8*k+4);
  }
  if(q===B) {
    if(!t) return S(C,l,[["O",1]],1);
    if(t!=="O") return S(C,l,o(t==="W"?3:1,tail(t,d-1,xs)),1);
    const L=zero(d,l), k=3*(d-1);
    if(!u||u==="Z"&&e===1) return S(A,o(1,L),ys,k+2);
    if(u==="Z"&&e===2) return S(B,o(2,L),ys,k+3);
    if(u==="Z") return S(C,o(2,L),o(1,tail("Z",e-3,ys)),k+4);
    if(u==="O") return null;
    if(l.length) return S(F,o(1,L),zero(1,o(1,tail("W",e-1,ys))),k+3);
    return e%2 ? S(A,[["O",1],["W",e]],ys,k+12+8*(e-1))
      : S(B,[["W",e]],o(1,ys),k+16+8*(e-2));
  }
  if(q===C) {
    if(!t || t!=="O") return S(A,o(t==="W"?3:1,tail(t,Math.max(0,d-1),xs)),r,1);
    if(d===1) return S(B,xs,o(1,r),2);
    if(d===2) return S(E,xs,zero(1,o(1,r)),2);
    if(d>3) return S(A,o(1,zero(1,tail("O",d-4,xs))),zero(1,o(1,r)),5);
    const R=zero(1,zero(1,o(1,r)));
    if(!u||u==="Z"&&e===1) return S(C,ys,o(1,R),4);
    if(u==="Z") return S(A,o(1,tail("Z",e-2,ys)),o(1,R),5);
    if(u==="W") return S(E,ys,w(e,R),3*e+3);
    return null;
  }
  if(q===E) {
    if(!t||t==="Z"&&d===1) return S(C,xs,o(1,r),1);
    if(t==="Z") return S(A,o(1,tail("Z",d-2,xs)),o(1,r),2);
    if(t==="W") return S(E,xs,w(d,r),3*d);
    if(d>1) return S(A,o(1,zero(1,tail("O",d-2,xs))),r,3);
    const R=zero(1,r);
    if(!u||u==="Z"&&e===1) return S(C,ys,o(1,R),2);
    if(u==="Z") return S(A,o(1,tail("Z",e-2,ys)),o(1,R),3);
    if(u==="W") return S(E,ys,w(e,R),3*e+1);
    return null;
  }
  if(t!=="O") return null;
  if(d%2===0) return S(F,xs,pairs(d/2,r),d);
  if(u==="O") return null;
  return S(B,o(u==="W"?3:1,tail(u,Math.max(0,e-1),ys)),o(1,pairs((d-1)/2,r)),d+1);
}
const start=()=>S(B,[["O",1]],[],1);
module.exports={step,start};

// The split is between head-1 and head in AR/BR, and between head and
// head+1 in CL/EL/FL. Each stack is stored nearest cell first.
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const ones=new Set();
let head=0,q=0,ticks=0;
function primitive() {
  const x=table[2*q+Number(ones.has(head))];
  assert.notEqual(x,"---","literal ran into a halt");
  if(x[0]==="1") ones.add(head); else ones.delete(head);
  head+=x[1]==="R" ? 1 : -1;
  q=x.charCodeAt(2)-65;
  ticks++;
}
function check(s) {
  assert.equal(q,s.q,`wrong mode after ${ticks} ordinary steps`);
  let pop=0;
  let left=head-Number(s.q===A||s.q===B), right=left+1;
  for(const [side,sign,pos] of [[s.l,-1,left],[s.r,1,right]]) {
    let i=pos;
    for(const [t,d] of side) for(let j=0;j<d;j++) {
      if(t==="O") { assert(ones.has(i),`expected one at ${i} after ${ticks}`); pop++; }
      if(t==="W") {
        assert(ones.has(i+sign)&&ones.has(i+2*sign),`wrong word at ${i} after ${ticks}`);
        pop+=2;
        i+=sign*2;
      }
      i+=sign;
    }
  }
  assert.equal(pop,ones.size,`extra ones after ${ticks} ordinary steps`);
}

function loadPrepared(s) {
  ones.clear();
  head=0; q=s.q; ticks=0;
  let left=head-Number(s.q===A||s.q===B), right=left+1;
  for(const [side,sign,pos] of [[s.l,-1,left],[s.r,1,right]]) {
    let i=pos;
    for(const [t,d] of side) for(let j=0;j<d;j++) {
      if(t==="O") ones.add(i);
      if(t==="W") { ones.add(i+sign); ones.add(i+2*sign); i+=sign*2; }
      i+=sign;
    }
  }
  check(s);
}
function checkPrepared(s) {
  loadPrepared(s);
  const next=step(s);
  assert(next,"prepared branch yielded no successor");
  for(let j=0;j<next.k;j++) primitive();
  check(next);
  ones.clear(); head=0; q=0; ticks=0;
}

function checkExactCEHazards() {
  const canonical=xs=>tag(xs.at(-1))!=="Z"&&xs.every(([t,d],i)=>
    !i||t!==tag(xs[i-1])&&!(t==="O"&&d>1&&tag(xs[i-1])==="Z"));
  const tokens=["O","Z","W"].flatMap(t=>Array.from({length:5},(_,i)=>[t,i+1]));
  let frontier=[[]]; const lists=[[]];
  for(let i=0;i<3;i++){
    frontier=frontier.flatMap(xs=>tokens.map(t=>[t,...xs])).filter(canonical);
    lists.push(...frontier);
  }
  const row=s=>{
    const [x,y,z]=s.l, eq=(p,t,k)=>tag(p)===t&&n(p)===k;
    if(s.q===C){
      if(eq(x,"Z",1)&&eq(y,"O",1))return 1;
      if(eq(x,"W",1)&&tag(y)==="O"&&n(y)%2===1)return 2;
      if(eq(x,"O",3)&&eq(y,"Z",2)&&eq(z,"O",1))return 3;
    }
    if(s.q===E){
      if(eq(x,"Z",2)&&eq(y,"O",1))return 4;
      if(eq(x,"O",1)&&eq(y,"Z",2)&&eq(z,"O",1))return 5;
    }
    return 0;
  };
  const bits=xs=>xs.map(([t,k])=>({Z:"0",O:"1",W:"011"})[t].repeat(k)).join("")+"0000000";
  for(const l of lists){
    const literal=bits(l);
    const c=literal.startsWith("010")?1:/^011(?:11)*10/.test(literal)?2:literal.startsWith("1110010")?3:0;
    const e=literal.startsWith("0010")?4:literal.startsWith("10010")?5:0;
    assert.equal(row(S(C,l,[])),c,JSON.stringify(l));
    assert.equal(row(S(E,l,[])),e,JSON.stringify(l));
  }
  const trigger=s=>s?.q===A&&tag(s.l[0])==="O"&&n(s.l[0])%2===0&&tag(s.r[0])==="O";
  let tested=0; const hits=[0,0,0,0,0,0];
  for(const mode of [A,B,C,E,F])for(const l of lists)for(const r of lists.filter(xs=>xs.length<=2)){
    if(mode===C&&tag(r[0])!=="O")continue; // the proven C guard consequence
    const s=S(mode,l,r), next=step(s), j=row(s);
    assert.equal(Boolean(trigger(next)),j>0,JSON.stringify(s));
    if(j){
      const a=step(next),b=step(a);
      assert.equal(a.q,F); assert.equal(b.q,F); assert.equal(step(b),null);
    }
    hits[j]++; tested++;
  }
  assert(hits.slice(1).every(Boolean));
  console.log("Exact C/E trigger grid (prepared stacks, not a root verdict):",{tested,hits:hits.slice(1)});
}

function checkPrimitiveHaltingCylinders() {
  function count(mode,left,right){
    const bits=new Map(); let pos=0,steps=0;
    [...left].forEach((b,i)=>bits.set(-i,Number(b)));
    [...right].forEach((b,i)=>bits.set(i+1,Number(b)));
    for(;;){
      assert(bits.has(pos),"stencil unexpectedly read an unconstrained cell");
      const op=table[2*mode+bits.get(pos)];
      if(op==="---")return steps;
      bits.set(pos,Number(op[0]));
      pos+=op[1]==="R"?1:-1; mode=op.charCodeAt(2)-65; steps++;
      assert(steps<=left.length+right.length+4);
    }
  }
  for(let j=0;j<128;j++){
    const run="1".repeat(2*j+1)+"0";
    assert.equal(count(C,"0"+run,"1"),2*j+4);
    assert.equal(count(C,"1100"+run,""),2*j+7);
    assert.equal(count(C,"11100"+run,""),2*j+8);
  }
  assert.equal(count(C,"1110010",""),8);
  assert.equal(count(E,"0010",""),5);
  assert.equal(count(E,"10010",""),6);
  console.log("Literal halt cylinders: three C families at 128 odd-run sizes each, plus fixed prefixes; no unspecified tape cell read");
}

if(require.main===module) {
  checkExactCEHazards();
  checkPrimitiveHaltingCylinders();
  // At C with a left O run of length >=4 and right O1, the source
  // DFA pair is (7,1), which the pinned guard accepts. These independent
  // literal cases cover the branch that the early blank replay misses.
  for(let d=4;d<=8;d++) {
    for(const tail of [[],[["Z",1],["O",1]],[["W",2],["O",2]]]) {
      checkPrepared({q:C,l:[["O",d],...tail],r:[["O",1]]});
    }
  }
  console.log("Prepared C-long-O checks: 15/15 exact literal boundaries");

  // A guard-valid E source can create an odd-word left factor by
  // E -> A -> B -> A, even when its first step does not create it.
  let oddWord={q:E,l:[["O",4],["W",1],["O",1]],r:[["W",1]]};
  for (const [mode,left,right] of [
    [A,[["O",1],["W",2],["O",1]],[["W",1]]],
    [B,[["W",3],["O",1]],[["O",1]]],
    [A,[["O",1],["Z",1],["W",3],["O",1]],[]],
  ]) {
    checkPrepared(oddWord);
    oddWord=step(oddWord);
    assert.deepEqual([oddWord.q,oddWord.l,oddWord.r],[mode,left,right]);
  }
  console.log("Prepared E parity route: 3/3 exact literal boundaries");

  let preimage={q:C,l:[["W",2],["Z",1],["O",1]],r:[["O",1],["W",1]]};
  for (const mode of [A,F,B,A,F,B,B,C]) {
    checkPrepared(preimage);
    preimage=step(preimage);
    assert.equal(preimage.q,mode);
  }
  assert.deepEqual(preimage.l,[["O",2],["W",1],["O",2],["Z",1],["O",1]]);
  assert.deepEqual(preimage.r,[["O",3]]);
  console.log("Prepared C-return preimage: 8/8 exact literal boundaries");

  let basin={q:C,l:[["W",2],["Z",1],["O",1]],r:[["O",1],["Z",1],["W",1]]};
  loadPrepared(basin);
  for(let i=0;i<58;i++) {
    basin=step(basin);
    assert(basin,"prepared basin stopped early");
    for(let j=0;j<basin.k;j++) primitive();
    check(basin);
  }
  assert.equal(step(basin),null);
  assert.equal(ticks,164);
  assert.equal(table[2*q+Number(ones.has(head))],"---");
  console.log("Prepared C basin: literal F0 after 164 ordinary transitions");
  ones.clear(); head=0; q=0; ticks=0;


  const modes={}, fCases={}, arCases={};
  let s=start(), i=0, total=1, maxLeft=0, maxRight=0, maxCount=0;
  primitive(); check(s);
  const limit=Number(process.argv[2]??100_000);
  assert(Number.isSafeInteger(limit)&&limit>=2000);
  for(;i<limit;i++) {
    modes[s.q]=(modes[s.q]??0)+1;
    if(s.q===A) {
      const code=[tag(s.l[0])??"-",n(s.l[0])].join("/");
      arCases[code]=(arCases[code]??0)+1;
    }
    if(s.q===F) {
      const t=tag(s.l[0])??"-", d=n(s.l[0]), u=tag(s.l[1])??"-";
      const code=[t,d%2===0?"even":"odd",u].join("/");
      fCases[code]=(fCases[code]??0)+1;
    }
    const next=step(s);
    assert(next,`macro reached none at ${i}`);
    assert(Number.isSafeInteger(next.k)&&next.k>0);
    maxLeft=Math.max(maxLeft,next.l.length);
    maxRight=Math.max(maxRight,next.r.length);
    for(const [_,n] of [...next.l,...next.r]) {
      assert(Number.isSafeInteger(n)&&n>0);
      maxCount=Math.max(maxCount,n);
    }
    if(i<2000) {
      for(let j=0;j<next.k;j++) primitive();
      check(next);
    }
    total+=next.k;
    assert(Number.isSafeInteger(total));
    s=next;
  }
  console.log({macros:i, directCheckMacros:2000, checkedPrimitiveSteps:ticks, total, modes, arCases, fCases, maxLeft,maxRight,maxCount});
}
