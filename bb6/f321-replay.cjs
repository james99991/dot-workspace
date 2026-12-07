// Node 22+. Independent regression, not a halt/nonhalt certificate.
"use strict";
const assert = require("node:assert/strict");
const table = "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD"
  .replaceAll("_", "").match(/.{3}/g);
function next(a,d) {
  if (a >= d+2n) return ["High",a-d-2n,2n*d+3n];
  if (a === d+1n) return null;
  if (a === d) return ["Equal",2n*a+4n,1n];
  if (d >= 3n*a+1n) return ["Far",4n*a+6n,d-3n*a];
  return ["Middle",4n*a+6n,(d-a)%2n === 0n ? 2n : 1n];
}
const ones = new Set();
let q = 0, head = 0, ticks = 0;
function primitive() {
  const x = table[2*q+Number(ones.has(head))];
  assert.notEqual(x,"---",`primitive halted after ${ticks} ordinary steps`);
  if (x[0] === "1") ones.add(head); else ones.delete(head);
  head += x[1] === "R" ? 1 : -1;
  q = x.charCodeAt(2)-65;
  ticks++;
}
// P(a,d) is 1111 (01)^a 1 C> 011 (01)^d 1, trimmed against blank.
function matches(a,d) {
  if (q !== 2) return false;
  const left = "1111"+"01".repeat(Number(a))+"1";
  const right = "011"+"01".repeat(Number(d))+"1";
  const word = left+right;
  const start = head-left.length;
  let pop = 0;
  for (let i=0;i<word.length;i++) if (word[i]==="1") {
    pop++;
    if (!ones.has(start+i)) return false;
  }
  return ones.size===pop;
}
while (ticks<70) primitive();
assert.equal(head,2);
assert(matches(1n,1n));
let a=1n,d=1n;
for (let i=0;i<20;i++) {
  const step = next(a,d);
  assert(step);
  const old = ticks;
  [,a,d] = step;
  do { primitive(); } while (ticks-old<1e6 && !matches(a,d));
  assert(matches(a,d),`macro ${i+1} did not match primitive simulation`);
}
console.log("Primitive steps through 20 counter transitions:",ticks);
const counts = {High:0,Far:0,Equal:0,Middle:0};
a=1n; d=1n;
for (let i=0;i<250000;i++) {
  const step=next(a,d);
  assert(step,`gate reached at counter index ${i}, D=${d}`);
  assert.notEqual(d%3n,0n);
  assert.notEqual(3n*a-4n*d,6n);
  assert.notEqual(d-6n*a,3n);
  counts[step[0]]++;
  [,a,d]=step;
}
assert.notEqual(a,d+1n);
assert.deepEqual(counts,{High:248370,Far:700,Equal:1,Middle:929});
console.log("Finite exact counter-regression counts:",counts);


// Literal replay from an explicitly prepared member of the periodic ray.
// This fixture is not the authentic blank orbit.
ones.clear(); ticks=0; q=2;
const startA=6,startD=3,left="1111"+"01".repeat(startA)+"1";
const body=left+"011"+"01".repeat(startD)+"1";
head=left.length;
for(let i=0;i<body.length;i++) if(body[i]==="1")ones.add(i);
a=BigInt(startA);d=BigInt(startD);
assert(matches(a,d));
for(let i=0;i<16;i++){
  const h=next(a,d);assert.equal(h[0],i%2===0?"High":"Far");
  [,a,d]=h;
  const old=ticks;
  do { primitive(); } while(ticks-old<1e6&&!matches(a,d));
  assert(matches(a,d));
}
assert.deepEqual([a,d],[38n,27n]);
console.log("Prepared HF ray: 16 exact literal boundaries in",ticks,"ordinary steps");
