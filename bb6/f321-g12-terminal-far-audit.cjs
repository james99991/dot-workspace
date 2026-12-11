'use strict';
const assert=require('node:assert/strict');
const hs=20892n,ds=32256n,jPeriod=49156n,K=1537n;
const tPeriod=19981n,S=12684804112n;
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m){
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n)x=x*a%m;
  return x;
}
function exact(num,d){assert.equal(num%d,0n);return num/d;}
const con=n=>[0n,n,1n], scale=(x,k)=>[x[0]*k,x[1]*k,x[2]];
const add=(x,y)=>[x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]];
const sub=(x,y)=>add(x,scale(y,-1n));
const div=(x,k)=>[x[0],x[1],x[2]*k];
function same(x,y) { const z=sub(x,y);assert.equal(z[0],0n);assert.equal(z[1],0n); }
function atLeast(x,n=0n) {
  assert.ok(x[0]>=0n && x[0]*(1n<<64n)+x[1]>=n*x[2]);
}
assert.equal(pm(2n,ds*jPeriod*13n,K),1n);
assert.notEqual(pm(2n,ds*jPeriod,K),1n);
assert.equal(tPeriod,13n*K);
const rows=[];
for(const [j0,expected] of [[4456n,158n],[24219n,86n],[30454n,144n],[35269n,5711n]]){
  const rs=[];
  for(let t=0n;t<tPeriod;t++){
    const h=hs+ds*(j0+jPeriod*t);
    if(mod(380545204736n*pm(2n,h,K)+9513796623n*h+2597230037532n,K)===0n)rs.push(t);
  }
  assert.equal(rs.length,13);
  assert.equal(rs[0],expected);
  // Reconstruct all of the exact quotients modulo their residue requirements.
  const h=hs+ds*(j0+jPeriod*expected), n=258052n*12289n*16n*K*384n;
  const P=pm(2n,h,n);
  const U=exact(327680n*P-64513n*h-304160n,258052n);
  const Y=exact(8n*P+60n-3n*U,12289n);
  const W=exact(U+4096n*Y-h-21n,16n);
  const Z=exact(8n*P+51n-3n*W,K);
  const A=exact(W+511n*Z-9n,4n);
  const B=W+512n*Z-h-20n;
  const X=512n*Z-3n*W+6n;
  assert.equal(mod(W,24n),14n);
  assert.equal(mod(Z,4n),1n);
  assert.equal(mod(B,24n),22n);
  assert.equal(mod(X,2n),0n);
  assert.equal(mod(Z+3n*A-2n*P-6n,384n),0n);
  // Symbolic physical guards and exact ledgers, with no huge P materialized.
  const pL=[1n,0n,1n],uL=[327680n,-64513n*h-304160n,258052n];
  const yL=div(sub(add(scale(pL,8n),con(60n)),scale(uL,3n)),12289n);
  const wL=div(sub(add(uL,scale(yL,4096n)),con(h+21n)),16n);
  const zL=div(sub(add(scale(pL,8n),con(51n)),scale(wL,3n)),K);
  const aL=div(sub(add(wL,scale(zL,511n)),con(9n)),4n);
  const xL=add(sub(scale(zL,512n),scale(wL,3n)),con(6n));
  const bL=sub(add(wL,scale(zL,512n)),con(h+20n));
  same(add(add(scale(wL,48n),yL),con(3n*h+3n)),scale(pL,8n));
  same(add(zL,scale(aL,3n)),add(scale(pL,2n),con(6n)));
  same(scale(zL,4n*S*K),[380545204736n,9513796623n*h+2597230037532n,1n]);
  atLeast(aL,2n);atLeast(wL,2n);atLeast(zL,4n);atLeast(bL);
  atLeast(sub(xL,scale(wL,4n)),2n);
  atLeast(sub(scale(wL,12n),xL),3n);
  rows.push({j0:Number(j0),period:Number(tPeriod),count:rs.length,minLift:Number(expected),
    parentFirstMod24:Number(mod(W,24n)),sourceFirstMod24:Number(mod(B,24n)),
    preparedGuardsVerified:true,blankReachabilityEstablished:false});
}
console.log(JSON.stringify({tested:Number(tPeriod)*4,rows}));
