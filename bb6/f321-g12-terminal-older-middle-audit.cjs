'use strict';
// Independent modular audit; 2^h is evaluated only modulo small integers.
const assert=require('node:assert/strict');
const h0=20892n, dh=32256n, j0=35269n, jStep=49156n, basePeriod=19981n;
const uDen=258052n, bankDen=12289n, zDen=1537n;
const jClasses=[4456n,24219n,30454n,35269n];
const mod=(a,m)=>(a%m+m)%m;
const pow=(a,n,m)=>{let r=1n;for(;n;n>>=1n,a=a*a%m) if(n&1n) r=r*a%m; return r;};
const div=(a,d)=>{assert.equal(a%d,0n);return a/d;};
function stages(h,m) {
  const P=pow(2n,h, m*uDen*bankDen*64n*zDen);
  const U=div(327680n*P-64513n*h-304160n,uDen);
  const Y=div(8n*P+60n-3n*U,bankDen);
  const W=div(U+4096n*Y-h-21n,16n);
  const zn=8n*P+51n-3n*W;
  assert.equal(zn%zDen,0n);
  const Z=zn/zDen;
  const V=div(W+512n*Z-h-18n,4n);
  assert.equal(mod(12n*V+Z+3n*h+3n-8n*P,m),0n);
  return {P,V,Z};
}
function isNine(h){
  return mod(380545204736n*pow(2n,h,zDen)+9513796623n*h+2597230037532n,zDen)===0n;
}
assert.equal(mod(dh*jStep*basePeriod,zDen),0n);
assert.equal(pow(2n,dh*jStep*basePeriod,zDen),1n);
const slotRows=[];
let tBase;
for (const j of jClasses) {
  const h=t=>h0+dh*(j+jStep*t);
  const slots=[];
  for(let t=0n;t<basePeriod;t++) if(isNine(h(t))) slots.push(t);
  assert.equal(slots.length,13);
  for(const t of slots) {
    const {V}=stages(h(t),24n);
    assert.equal(mod(V,8n),2n*(j%4n));
    assert.equal(mod(V,3n),0n);
  }
  slotRows.push({j0:Number(j),baseSlots:slots.length,Vmod8:Number(2n*(j%4n))});
  if (j===j0) tBase=slots;
}

// One full combined period for the candidate gaps modulo their
// divisors, also preserving the old Equal image's v2 test mod 32.
// Certify the period against the full integer-division denominator.
const trials=[];
for(const g of [3n,5n]){
  const R=2n**g, K=3n*R+1n, m=K*96n;
  const den=311944702722304n;
  const a=207836286746624n, b=-77989346946117n, c=-78851919026420n;
  const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
  const modulus=m*den;
  const dhBase=dh*jStep*basePeriod;
  // h is already at least 64, so the 2-adic part is identically zero.
  let odd=modulus/gcd(modulus,a);
  while (odd%2n===0n) odd/=2n;
  const period=4n*K;
  assert.equal(mod(b*dhBase*period,modulus),0n);
  assert.equal(m%32n,0n);
  assert.equal((m/32n)%2n,1n);
  assert.equal(pow(2n,dhBase*period,m/32n),1n);
  assert.equal(pow(2n,dhBase*period,odd),1n);
  let completions=0, bad24=0, impossibleEqualValuation=0, least=null;
  for(const slot of tBase) for(let u=0n;u<period;u++){
    const t=slot+basePeriod*u, h=h0+dh*(j0+jStep*t);
    const {P,V}=stages(h,m);
    const num=a*pow(2n,h,modulus)+b*h+c;
    assert.equal(mod(div(num,den)-V,m),0n);
    const n=8n*P+3n*g+24n-3n*V;
    if(n%K!==0n) continue;
    const Q=n/K, X=R*Q;
    if(mod(X,3n)!==1n) continue;
    completions++;
    const old=V+X-h-g-11n;
    if(mod(old,24n)!==(g===3n?8n:6n)){bad24++;continue;}
    if(g===3n && mod(old,32n)===16n){impossibleEqualValuation++;continue;}
    if(least===null || t<least) least=t;
  }
  trials.push({g:Number(g),tLiftPeriod:Number(period),completions,bad24,
    impossibleEqualValuation,firstRemainingLift:least===null?null:String(least)});
}
console.log(JSON.stringify({slotRows,trials,blankReachabilityEstablished:false}));
