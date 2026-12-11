'use strict';
const assert=require('node:assert/strict');
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m){
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
let checked=0;
for(let w=1n;w<=18n;w++) for(let h=1n;h<=42n;h+=4n) for(let d=1n;d<=12n;d++){
  if(d%3n===0n) continue;
  const c=3n*2n**(w%7n)+1n,m=12n*2n**w+c;
  const W0=mod(-d*pm(2n,h,m),m),W=W0+mod(-W0,3n)*m;
  assert.equal(W%3n,0n);
  assert.equal(mod(d*pm(2n,h,m)+W,m),0n);
  const q=h/w,r=h%w,u=2n**r,v=2n**(w-r),a=d*c**q,b=12n**q*W,t=q%2n===1n?-b:b;
  const first=a*u+t, second=-a*c+12n*v*t;
  assert.equal(first%m,0n); assert.equal(second%m,0n);
  assert.notEqual(first%3n,0n); assert.notEqual(second%3n,0n);
  assert.ok(m<=a*(c+b)+b);
  checked++;
}
// The higher adjacent phase-two g=8 arm at j=j0+49156t.
// Split the exponent period and the linear coefficient using CRT.
const S=12684804112n,K=3841n,D=380549530240n,H=47568983115n;
const C=190272061680n*8n+2483132382924n,stride=32256n*49156n,order=913n;
const step=pm(2n,stride,K);
let x=1n,period=0n;
do { x=x*step%K; period++; } while(x!==1n && period<=K);
assert.equal(period,order);
const linear=mod(H*stride*order,K);
let inv=0n;
for(let a=1n;a<K;a++) if(a*linear%K===1n){inv=a; break;}
assert.ok(inv!==0n);
function qrem(numerator,d,m) {
  const N=mod(numerator(d*m),d*m);
  assert.equal(N%d,0n);
  return N/d;
}
let exactPreparedResidues=0;
const lifts=[];
for(const [j0,expected] of [[4456n,1642n],[24219n,1080n],[30454n,1583n],[35269n,311n]]){
  const h0=20892n+32256n*j0;
  let min=order*K;
  for(let r=0n;r<order;r++){
    const affine=mod(D*pm(2n,h0+stride*r,K)+H*(h0+stride*r)+C,K);
    const t=r+order*mod(-affine*inv,K), h=h0+stride*t;
    assert.equal(mod(D*pm(2n,h,S*K)+H*h+C,S*K),0n);
    const vNeed=16n*K,wNeed=12n*vNeed,uNeed=12289n*wNeed;
    const P=m=>pm(2n,h,m);
    const U=qrem(m=>327680n*P(m)-64513n*h-304160n,258052n,uNeed);
    const W=qrem(m=>8n*P(m)+60n-3n*U,12289n,wNeed);
    const V=qrem(m=>8n*P(m)-W-3n*h-3n,12n,vNeed);
    const Z=qrem(m=>40n*P(m)+312n-15n*V,K,16n);
    assert.equal(V%16n,8n);
    assert.equal(Z,0n);
    assert.equal(mod(V+256n*Z-h-24n,16n),4n);
    exactPreparedResidues++;
    if(t<min) min=t;
  }
  assert.equal(min,expected);
  lifts.push({j0:String(j0),min:String(min),count:Number(order),tPeriod:String(order*K)});
}
console.log(JSON.stringify({complementaryDivisors:checked,exactPreparedResidues,lifts}));
