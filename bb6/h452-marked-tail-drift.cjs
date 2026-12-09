"use strict";
// Audit projected/counted donor ledgers, not certified blank-orbit steps.
// Generate a ledger with h452-depletion-calendar.cjs and use the exact
// input rows listed in the matching projection, e.g. 12, 21, 30.
const fs = require("node:fs");
const A = require("node:assert/strict");
const [path, ...args] = process.argv.slice(2);
A(path && args.length >= 2, "usage: node bb6/h452-marked-tail-drift.cjs LEDGER ROW1 ROW2 [ROW3...]");
const selected = args.map(Number);
A(selected.every(Number.isSafeInteger));
const rows = new Map(fs.readFileSync(path, "utf8").trim().split("\n").map(line => {
  const x = JSON.parse(line);
  return [x.index, x];
}));
const bits = n => BigInt(n).toString(2).length-1;
const widths = (x,k) => x[k].map(BigInt).reverse();
const D = k => 4n ** BigInt(k);
function drift(a,b) {
  A(a.length>1 && b.length>1);
  A.equal(a[0], b[0]);
  A.equal((a[1]-b[1])%4n, 0n);
  const c = (a[1]-b[1])/4n;
  let i=1;
  for (;i<Math.min(a.length,b.length) && a[i]-b[i]===c*D(i);i++);
  return {rate:c,through:i-1};
}
for (let p=1;p<selected.length;p++) {
  const i=selected[p-1], j=selected[p];
  A(i<j && rows.has(i) && rows.has(j));
  const a=rows.get(i), b=rows.get(j);
  const before=drift(widths(a,"before"),widths(b,"before"));
  const after=drift(widths(a,"after"),widths(b,"after"));
  const stages=[];
  for (let k=i+1;k<=j;k++) {
    const x=rows.get(k), previous=rows.get(k-1);
    A(x && previous);
    const m=widths(previous,"after"), n=widths(x,"before"), z=widths(x,"after");
    stages.push({row:k,cycles:(bits(x.beforeScale)-bits(previous.afterScale))/2,
      scaleShift:bits(x.afterScale)-bits(x.beforeScale),
      ordinary:drift(m,n),exception:drift(n,z)});
  }
  const ordinaryRate=stages.reduce((s,t)=>s+t.ordinary.rate,0n);
  const exceptionRate=stages.reduce((s,t)=>s+t.exception.rate,0n);
  A.equal(before.rate,ordinaryRate+exceptionRate);
  const w = widths(b,"before")[1], spend=4n*before.rate;
  const conditionalBudget=spend>0n ? (w-2n)/spend : null;
  console.log(JSON.stringify({from:i,to:j,scaleShift:bits(b.beforeScale)-bits(a.beforeScale),
    added:b.before.length-a.before.length,before,after,ordinaryRate,exceptionRate,stages,
    nextDepth1:w,conditionalBudget},(_,v)=>typeof v==="bigint"?v.toString():v));
}
