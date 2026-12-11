'use strict';
const assert=require('node:assert/strict');
const S=12684804112n, A=3171201028n;
const mod=(a,k)=>(a%k+k)%k;
function powMod(a,n,k) {
  let x=1n;
  for (a=mod(a,k);n>0n;n>>=1n,a=a*a%k)
    if (n&1n) x=x*a%k;
  return x;
}
function scan(j) {
  const h=20892n+32256n*j, counts=[], survivors=[];
  for(let k=1n;k<=12n;k++) {
    const Q=2n**k, l=3n*(4n*Q+1n);
    const D=A*(96n*Q-8n)+(4n*Q+1n)*1081376n;
    const W=g=>(4n*Q+1n)*(9513796623n*h+38054412336n*g+16395600n)+
      A*(48n*Q*k+684n*Q+99n);
    assert.ok(D>0n && D%3n!==0n && l%3n===0n);
    // For fixed k and h, once this cut excludes a length it excludes
    // every larger g<=h: W grows by at most twice, h/g cannot grow,
    // and K(g+1)=2K(g)-1.
    const excludes=g=>{
      if(h/g>g) return false;
      const B=l**(h/g)*W(g);
      return D*(B+D)+B<l*2n**g+1n;
    };
    let lo=1n, hi=2n;
    while(hi<h && !excludes(hi)) hi*=2n;
    if(hi>h) hi=h;
    assert.ok(!excludes(lo) && excludes(hi));
    while(lo+1n<hi) {
      const m=(lo+hi)/2n;
      if(excludes(m)) hi=m;
      else lo=m;
    }
    let tested=0, reduced=0;
    for(let g=1n;g<hi;g++) {
      if(g>=3n && (k+g)%8n!==5n && (k+g)%24n!==11n) continue;
      tested++;
      const K=l*2n**g+1n, q=h/g, r=h%g, w=W(g);
      if(mod(D*2n**r+powMod(-l,q,K)*w,K)!==0n) continue;
      reduced++;
      const residue=mod(D*powMod(2n,h,S*K)+w,S*K);
      if(residue===0n) survivors.push({k:Number(k),g:Number(g)});
    }
    counts.push({k:Number(k),firstExcluded:Number(hi),tested,reduced});
  }
  return {j:String(j),h:String(h),counts,survivors};
}
for(const j of (process.argv.slice(2).length?process.argv.slice(2):['4456']).map(BigInt))
  console.log(JSON.stringify(scan(j)));
