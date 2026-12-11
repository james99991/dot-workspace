'use strict';
const assert=require('node:assert/strict');
const S=12684804112n,A=3171201028n;
const mod=(a,m)=>(a%m+m)%m;
function powMod(a,n,m) {
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
function actualHigh(a,d) {
  let n=0n;
  while(d+2n<=a) {
    [a,d]=[a-d-2n,2n*d+3n];
    n++;
  }
  return {a,d,n};
}
function actualFar(a,d) {
  if(d<3n*a+1n) return null;
  return {a:4n*a+6n,d:d-3n*a};
}
let guarded=0,separated=0,middle=0;
for(let c of [1n,2n]) for(let b=1n;b<=16000n;b++){
  const first=actualHigh(b,c);
  const F=actualFar(first.a,first.d);
  if(!F) continue;
  const second=actualHigh(F.a,F.d);
  const G=actualFar(second.a,second.d);
  if(!G) continue;
  const final=actualHigh(G.a,G.d);
  const R=F.d+3n,Z=G.d+3n,i=first.n,k=second.n;
  for(let v=G.a,y=G.d,g=0n;g<=final.n;g++){
    const Q=2n**k,K=3n*(4n*Q+1n)*2n**g+1n;
    assert.equal(y+3n,2n**g*Z);
    assert.equal(4n*Q*R+3n*g+24n,3n*(v+2n)+3n*(y+3n)+Z);
    assert.equal(4n*(c+3n)*2n**i+3n*g+3n*k+42n,R+3n*(v+2n)+3n*(y+3n));
    assert.equal(b+c+i+k+g+12n,v+y);
    assert.equal(K*Z+3n*(4n*Q+1n)*(v+2n),
      16n*Q*(c+3n)*2n**i+12n*Q*(g+k)+168n*Q+3n*g+24n);
    guarded++;
    if(k>0n) separated++;
    if(k>0n && v<y&&y<=3n*v&&(y-v)%2n===1n) middle++;
    [v,y]=[v-y-2n,2n*y+3n];
  }
}
assert.ok(guarded>0 && separated>0 && middle>0);
let determinant=0,reserveCongruences=0;
for(const m of [1009n,10007n,65537n]) {
  const inv=x=>{
    const f=powMod(x,m-2n,m);
    assert.equal(mod(x*f,m),1n);
    return f;
  };
  for(const j of [0n,4456n,24219n,30454n,35269n]){
    const h=20892n+32256n*j, P=powMod(2n,h,m);
    const U=mod((327680n*P-64513n*h-304160n)*inv(258052n),m);
    const W=mod((8n*P+60n-3n*U)*inv(12289n),m);
    const V=mod((8n*P-W-3n*h-3n)*inv(12n),m);
    for(const n of [16n,20n,32n]) for(const k of [1n,3n,12n,25n]) for(const g of [0n,2n,3n,11n,31n]) {
      const Q=2n**k,L=4n*Q+1n,D=A*(4n*n*Q-8n*L)+L*1081376n;
      const updated=L*(9513796623n*h+38054412336n*g+16395600n)+A*(48n*Q*k+684n*Q+99n);
      const old=n*Q*P+12n*Q*(g+k)+168n*Q+3n*g+24n-3n*L*V;
      assert.equal(mod(S*old,m),mod(D*P+updated,m));
      const G=2n**g,T=powMod(2n,h-g,m), Z=37n+k;
      const R=(n/4n)*P+3n*g+3n*k+42n-3n*V-3n*G*Z;
      const reserve=12684804112n*(3n*g+3n*k+42n)+9513796623n*h+9529998684n;
      const dual=(S*(n/4n)-25368526848n)*T-38054412336n*Z;
      assert.equal(mod(S*R,m),mod(reserve+G*dual,m));
      assert.equal(reserve%64513n,9298n);
      reserveCongruences++;
      determinant++;
    }
  }
}
console.log(JSON.stringify({guarded,separated,middle,determinant,reserveCongruences}));
