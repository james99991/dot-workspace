'use strict';
const assert=require('node:assert/strict');
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m){
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
function qrem(f,d,m) {
  const N=mod(f(d*m),d*m);
  assert.equal(N%d,0n);
  return N/d;
}
const K8=3841n,D8=380549530240n,H8=47568983115n,C8=190272061680n*8n+2483132382924n;
const stride=32256n*49156n,period=913n;
const coeff=mod(H8*stride*period,K8);
let inv=0n;
for(let a=1n;a<K8;a++) if(a*coeff%K8===1n){inv=a;break;}
assert.ok(inv!==0n);
function adjAnchor(h,m) {
  const vNeed=4n*m*K8,wNeed=12n*vNeed,uNeed=12289n*wNeed;
  const P=b=>pm(2n,h,b);
  const u=qrem(b=>327680n*P(b)-64513n*h-304160n,258052n,uNeed);
  const w=qrem(b=>8n*P(b)+60n-3n*u,12289n,wNeed);
  const V=qrem(b=>8n*P(b)-w-3n*h-3n,12n,vNeed);
  const Z=qrem(b=>40n*P(b)+312n-15n*V,K8,4n*m);
  return qrem(()=>V+256n*Z-h-24n,4n,m);
}
function ledger(h,g,c,leading) {
  const Q=2n**g,K=3n*Q+1n,m=48n*K;
  const V=adjAnchor(h,m);
  const R=mod(leading*pm(2n,h,m)+3n*g+24n-3n*V,m);
  if(R%K!==0n) return null;
  const Z=R/K,X=Q*Z;
  // high: r=h-1; low: r=h-2
  const depth=leading===8n?1n:2n;
  const pre=mod(V+X-(h-depth)-g-c-11n,48n);
  return pre;
}
const high=Array.from({length:5},(_,i)=>({g:2+2*i,integer:0,passesPhaseOne:0}));
const low=[
  {c:1,g:11,integer:0,passesMask:0,first:null},
  {c:1,g:21,integer:0,passesMask:0,first:null},
  {c:2,g:8,integer:0,passesMask:0,first:null},
  {c:2,g:20,integer:0,passesMask:0,first:null}
];
let cases=0;
for(const j0 of [4456n,24219n,30454n,35269n]){
  const h0=20892n+32256n*j0;
  for(let r=0n;r<period;r++){
    const E=mod(D8*pm(2n,h0+stride*r,K8)+H8*(h0+stride*r)+C8,K8);
    const t=r+period*mod(-E*inv,K8),j=j0+49156n*t,h=20892n+32256n*j;
    const V=adjAnchor(h,336n);
    assert.equal(V%8n,1n); assert.equal(V%7n,5n); assert.equal(V%3n,0n);
    assert.equal(V%16n,j%2n===0n?1n:9n);
    for(const row of high){
      const pre=ledger(h,BigInt(row.g),1n,8n);
      if(pre===null) continue;
      row.integer++;
      if(pre%8n===6n || pre%24n===8n) row.passesPhaseOne++;
    }
    for(const row of low){
      const pre=ledger(h,BigInt(row.g),BigInt(row.c),BigInt(row.c+3));
      if(pre===null) continue;
      row.integer++;
      const A=mod(pre+2n,16n);
      const passes=row.c===1?(pre%8n===6n||pre%24n===8n):(A===4n||A===12n);
      if(passes){
        row.passesMask++;
        if(row.first===null) row.first={j:String(j),h:String(h),pMod48:Number(pre)};
      }
    }
    cases++;
  }
}
assert.equal(cases,3652);
assert.ok(high.every(x=>x.passesPhaseOne===0));
assert.ok(high[1].integer===0 && high[4].integer===0);
console.log(JSON.stringify({cases,high,low}));
