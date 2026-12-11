'use strict';
const assert=require('node:assert/strict');
const mod=(a,k)=>(a%k+k)%k;
function powMod(a,n,k) {
  let x=1n;
  for (a=mod(a,k);n>0n;n>>=1n,a=a*a%k)
    if (n&1n) x=x*a%k;
  return x;
}
function scan(j) {
  const h=20892n+32256n*j;
  const S=12684804112n;
  const D=[25370689600n,38055493712n], weak=[], lower=[], higher=[], checked=[0,0], firstExclusion=[null,null];
  for(let g=1n;firstExclusion.some(x=>x===null);g++) {
    // At fixed h, both phase bounds are monotone once they fail:
    // W grows by at most 2 each time, 3^(h/g) cannot grow, and
    // K(g+1)=2K(g)-1. Test the first failure of each phase.
    const k=3n*2n**g+1n, q=h/g, r=h%g;
    const w=9513796623n*h+38054412336n*g+313965297372n;
    for(let i=0;i<2;i++) {
      if(firstExclusion[i]!==null) continue;
      // When q>g, 3^q>2^g and the inequality cannot yet fail.
      // Avoid constructing an enormous integer at these small g.
      if(q<=g) {
        const B=3n**q*w;
        if(D[i]*(B+D[i])+B<k) {
          firstExclusion[i]=Number(g);
          continue;
        }
      }
      if(Number(g%2n)!==i) continue; // lower High depth h-2 is even
      checked[i]++;
      const rem=mod(D[i]*2n**r+powMod(-3n,q,k)*w,k);
      if(rem===0n) {
        const full=mod(D[i]*powMod(2n,h,S*k)+w,S*k);
        const row={phase:i+1,g:Number(g),fullResidue:String(full)};
        weak.push(row);
        if(full===0n) lower.push(row);
      }
    }
  }
  for(const g of [3n,11n]) {
    const k=3n*2n**g+1n, w=9513796623n*h+38054412336n*g+313965297372n;
    const full=mod((D[0]+4n*S)*powMod(2n,h,S*k)+w,S*k);
    if(full===0n) higher.push(Number(g));
  }
  return {j:String(j),h:String(h),firstExclusion,checked,weak,lower,higher};
}
const indices=(process.argv.slice(2).length?process.argv.slice(2):['4456']).map(BigInt);
for(const j of indices) {
  assert.ok(j>=0n);
  console.log(JSON.stringify(scan(j)));
}
