#!/usr/bin/env node
// Construct a false F321 terminal residue in every fixed modulus.
// Each High edge is legal from some lift, not from one shared exact orbit.
"use strict";
const assert = require("node:assert/strict");
const mod=(x,m)=>((x%m)+m)%m;
function powMod(x,n,m) {
  let out=1n%m;
  for(x=mod(x,m);n>0n;n>>=1n,x=x*x%m) if(n&1n) out=out*x%m;
  return out;
}
function factors(m) {
  const out=[];
  for(let p=2n;p*p<=m;p=p===2n?3n:p+2n){
    if(m%p!==0n) continue;
    let e=0,q=1n;
    do { m/=p; e++; q*=p; } while(m%p===0n);
    out.push({p,e,q});
  }
  if(m>1n) out.push({p:m,e:1,q:m});
  return out;
}
function gap(h,m,a,d) {
  return mod(a+d+5n+h-2n*(d+3n)*powMod(2n,h,m),m);
}
function witness(m,a=6n,d=1n,want=0n) {
  if(m<1n||a<0n||d<0n) throw Error("positive modulus and natural counters required");
  const fs=factors(m);
  const two=fs[0]?.p===2n?fs.shift():{e:0,q:1n};
  const v=BigInt(two.e);
  let h=v+mod(want-a-d-5n-v,two.q);
  let period=two.q, fixed=two.q;
  assert.equal(gap(h,fixed,a,d),mod(want,fixed));
  for (const {p,e,q} of fs) {
    // All prime factors of period are strictly below p.
    const stride=period*(p-1n);
    assert.notEqual(stride%p,0n);
    const inverse=powMod(stride,p-2n,p);
    let pk=1n;
    for(let i=0;i<e;i++){
      const pk1=pk*p;
      const err=mod(gap(h,pk1,a,d)-want,pk1);
      assert.equal(err%pk,0n);
      const digit=mod(-(err/pk)*inverse,p);
      h+=digit*stride*pk;
      pk=pk1;
      assert.equal(gap(h,pk,a,d),mod(want,pk));
    }
    fixed*=q;
    period=stride*q;
    assert.equal(gap(h,fixed,a,d),mod(want,fixed));
  }
  assert.equal(gap(h,m,a,d),mod(want,m));
  return h;
}
function residues(h,m,a=6n,d=1n) {
  const D=mod((d+3n)*powMod(2n,h,m),m);
  return [mod(a+d+3n+h-D,m),mod(D-3n,m)];
}
function regress(h,m,a,d) {
  if(h>100n) return;
  let [x,y]=[mod(a,m),mod(d,m)];
  for(let n=0n;n<h;n++){
    // Explicitly re-lift the predecessor into the real High guard.
    const X=x+(y+2n)*m, Y=y;
    assert(X>=Y+2n);
    [x,y]=[mod(X-Y-2n,m),mod(2n*Y+3n,m)];
  }
  assert.deepEqual([x,y],residues(h,m,a,d));
}
if(require.main===module){
  for(let m=1n;m<=2048n;m++){
    const a=6n,d=1n,h=witness(m,a,d);
    regress(h,m,a,d);
    const [x,y]=residues(h,m,a,d);
    assert.equal(x,mod(y+1n,m));
    const a2=2n*m+7n,d2=(m%9n)+2n,want=1n-m;
    regress(witness(m,a2,d2,want),m,a2,d2);
  }
  const specs=process.argv.slice(2);
  const moduli=specs.length ? specs.map(BigInt) :
    [16n,27n,35n,42n,3n*7n*31n,2n**256n*3n**17n*7n**13n*31n**4n];
  for(const m of moduli){
    const h=witness(m), [a,d]=residues(h,m);
    console.log(JSON.stringify({modulus:String(m),abstractHighMoves:String(h),terminalA:String(a),terminalD:String(d)}));
  }
}
module.exports={witness,residues};
