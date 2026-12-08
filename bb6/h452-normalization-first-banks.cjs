"use strict";

// Accept a complete non-geometric pre-donor snapshot JSON. Use the counted
// model to reach the first F bank; separately replay both short connectors
// one macro at a time. This script checks finite fixtures, not a root proof.
const A = require("node:assert/strict");
const fs = require("node:fs");
const {step} = require("./h452-frontier-big.cjs");
const {skipCountOnly: skip} = require("./h452-fast-counted.cjs");

const render = (s) => ({q:s.q, l:s.l, r:s.r});
const widths = (R) => R.filter(([z]) => z === "W").map(([,v]) => v);
const literal = (s, n) => {
  for (let i=0; i<n; i++) {
    s = step(s);
    A(s);
  }
  return render(s);
};
function check(path) {
  const x = JSON.parse(fs.readFileSync(path,"utf8"));
  const v = x.s ?? x;
  const parse = (S) => S.map(([t,w]) => [t, BigInt(w)]);
  let s = {q:v.q,l:parse(v.l), r:parse(v.r)};
  for(let i=0; i<29456; i++) {
    s = skip(s) ?? step(s);
    A(s);
  }
  const F = skip(s);
  A(F.ffour);
  A.equal(F.ms,7266n*27n*4n**7n);
  const [a,b,c,mid,d,e,f] = widths(F.r);
  const W = (w) => ["W", w], O = (w) => ["O",w], Z = (w) => ["Z",w];
  A.equal(mid, 12n);
  A.equal(d,39040273408n*4n**349n-11132928n);
  const j=(d-46n)/6n;
  A.equal(6n*j+46n,d); A(j>=1n);
  A(c>=2n*j+6n); A(e>=24n*j+180n);
  const tail=F.l.slice(2);
  const template=[O(1n), Z(1n), W(2n), O(2n), W(1n), Z(1n)];
  const carry=[O(2n), W(1n), Z(1n), W(b-2n), O(2n), W(a), O(2n), W(3n), ...tail];
  const ALong=literal(F,11817);
  A.deepEqual(ALong,{q:0,l:[...template,W(c-4n),...carry],
    r:[W(d-40n),O(2n),W(e-164n),O(2n),W(f+656n)]});
  const Six=skip(ALong);
  A(Six.along);
  A.equal(Six.ms,1728n*j);
  const X=e-164n-24n*j, Y=f+656n+96n*j, P=c-4n-2n*j;
  A.deepEqual(render(Six),{q:0,l:[...template,W(P),...carry],r:[W(6n),O(2n),W(X),O(2n),W(Y)]});
  const second=literal(Six,572);
  A.deepEqual(second,{q:5,l:[O(1n), W(4n), Z(1n), W(3n), Z(1n), W(P),...carry],
    r:[Z(1n),O(1n),W(X-8n),O(2n),W(Y+32n)]});
  const last=skip(second);
  A(last.ffour); A.equal(last.ms,432n);
  A.deepEqual(render(last),{q:5,l:[O(1n), W(4n), Z(1n), W(1n), Z(1n), W(P),...carry],
    r:[Z(1n),O(1n),W(X-14n),O(2n),W(Y+56n)]});
  A.deepEqual(literal(second,432),render(last));
  console.log(`${path}: both F banks, the W6 A bank, and the 11,817- and 572-macro literal connectors match`);
}
A(process.argv.length>=3, "pass one or more complete pre-donor JSON files");
process.argv.slice(2).forEach(check);
