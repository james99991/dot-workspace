'use strict';
const assert = require('node:assert/strict');
const coeffs = [25370689600n, 38055493712n];
const mod = (x,k) => (x%k+k)%k;
const W = (h,g) => 9513796623n*h+38054412336n*g+313965297372n;
const rng = (() => { let s=132050359; return () => (s=(Math.imul(s,1664525)+1013904223)>>>0); })();
let windows=[0,0], residues=0;
for (let i=0;i<4096;i++) {
  const g=1n+BigInt(rng()%192), q=1n+BigInt(rng()%48), r=BigInt(rng())%g, h=q*g+r;
  const d=coeffs[i%2], k=3n*2n**g+1n, R=2n**r, w=W(h,g);
  const B=3n**q*w, perturb=q%2n===1n ? -B : B;
  const residue=mod(d*R+perturb,k);
  assert.equal(mod(((-3n)**q)*(d*2n**h+w),k),residue);
  const div=3n*2n**(g-r), t=d/div, a=d%div;
  assert.equal(mod(a*R+perturb-t,k),residue);
  residues++;
  if (d*(B+d)+B<k) {
    if (R<=B+d) {
      const x=d*R+perturb;
      assert.ok(-k<x && x<k && x%3n!==0n);
      windows[0]++;
    } else {
      const x=a*R+perturb-t;
      assert.ok(0n<x && x<k);
      windows[1]++;
    }
    assert.notEqual(residue,0n);
  }
}
assert.ok(windows.every(x=>x>0));
function excludes(h,g,d) {
  const k=3n*2n**g+1n, B=3n**(h/g)*W(h,g);
  return d*(B+d)+B<k;
}
// Once this inequality holds, it holds at all larger g<=h: W
// grows by a fixed positive amount and at most doubles, q cannot
// increase, and the next modulus is twice the old one minus one.
const thresholds = [
  [20892n,227n,227n],[143753628n,15141n,15142n]
].map(([h,...bounds])=>{
  bounds.forEach((g,i)=>{
    assert.ok(!excludes(h,g-1n,coeffs[i]));
    assert.ok(excludes(h,g,coeffs[i]));
  });
  return {h:String(h),firstExcluded:bounds.map(String)};
});
console.log(JSON.stringify({residues,windows,thresholds}));
