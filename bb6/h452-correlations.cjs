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
