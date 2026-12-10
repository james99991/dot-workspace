"use strict";
// Arguments: model directory, exact final-tape audit JSONL.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const cv=xs=>xs.map(([t,w])=>[t,BigInt(w)]);
for(const row of fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse)){
  let s={q:1,l:cv(row.finalLeft),r:cv(row.finalRight)};
  A.equal(row.matched,516);
  A.deepEqual(s.r[3],["W",12n]);
  A.equal(s.r.filter(([t])=>t==="W").length,4);
  const a=skip(s);
  A.equal(a.ms,4589n);
  let u=s;
  for(let i=0n;i<a.ms;i++) {u=step(u);A(u);}
  A.deepEqual([a.q,a.l,a.r],[u.q,u.l,u.r]);
  A.deepEqual(a.r[0],["W",9n]);
  console.log(row.label,"4589 literal stack macros agree with the first tall exit W12 to W9");
}
