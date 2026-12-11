'use strict';
const assert=require('node:assert/strict');
const mod=(a,m)=>(a%m+m)%m;
const abs=x=>x<0n?-x:x;
function gcd(a,b){ a=abs(a);b=abs(b);while(b!==0n) [a,b]=[b,a%b];return a; }
function pm(a,n,m){
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
// Exact affine forms (a P+b)/d in the symbolic P=2^h.
function form(a,b,d=1n) {
  assert.ok(d>0n);
  const k=gcd(gcd(a,b),d);
  return [a/k,b/k,d/k];
}
const con=b=>form(0n,b);
const P=form(1n,0n);
const plus=(x,y)=>form(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]);
const times=(k,x)=>form(k*x[0],k*x[1],x[2]);
const sub=(x,y)=>plus(x,times(-1n,y));
const div=(x,k)=>form(x[0],x[1],x[2]*k);
function rm([a,b,d],h,m){
  const k=d*m,R=mod(a*pm(2n,h,k)+b,k);
  assert.equal(R%d,0n);
  return R/d;
}
function nonnegative([a,b],h){
  // If a>=0, positivity at 2^256 suffices at the much larger true P.
  assert.ok(h>=256n && a>=0n && a*2n**256n+b>=0n);
}
const samples=[[16777094724n,1n,11n,32n],[59927607892n,2n,8n,34n]];
const rows=[];
for(const [j,c,g,expected] of samples) {
  const h=20892n+32256n*j,r=h-2n;
  const U0=div(sub(times(327680n,P),con(64513n*h+304160n)),258052n);
  const W=div(sub(plus(times(8n,P),con(60n)),times(3n,U0)),12289n);
  const V0=div(sub(times(8n,P),plus(W,con(3n*h+3n))),12n);
  const pG12=plus(times(4n,V0),con(-2n));
  assert.deepEqual(pG12,plus(plus(U0,times(4096n,W)),con(-h-23n)));
  const Z8=div(sub(plus(times(40n,P),con(312n)),times(15n,V0)),3841n);
  const X8=times(256n,Z8);
  const b=plus(plus(V0,X8),con(-h-26n));
  const V=div(plus(b,con(2n)),4n);
  const K=3n*2n**g+1n;
  const Z=div(sub(plus(times(c+3n,P),con(3n*g+24n)),times(3n,V)),K);
  const X=times(2n**g,Z);
  const A=div(plus(sub(plus(V,X),Z),con(-g)),4n);
  const D=div(times(c+3n,P),4n);
  const old=plus(plus(V,X),con(-c-r-g-11n));
  for(const x of [U0,W,V0,pG12,Z8,b,V,Z,A,D,old]) {
    assert.equal(rm(x,h,1n),0n);
    nonnegative(x,h);
  }
  assert.equal(rm(V,h,8n),1n);
  assert.equal(rm(X,h,2n),0n);
  assert.equal(rm(old,h,48n),expected);
  assert.equal(j%4n,0n);
  const old32=rm(old,h,32n);
  assert.equal(old32,c===1n?16n:18n);
  nonnegative(sub(V,con(2n)),h);
  nonnegative(sub(Z,con(4n)),h);
  nonnegative(sub(X,plus(V,con(3n))),h);
  nonnegative(sub(times(3n,V),plus(X,con(3n))),h);
  nonnegative(sub(A,con(2n)),h);
  nonnegative(sub(D,con(3n)),h);
  assert.deepEqual(plus(D,con(6n)),plus(times(3n,A),Z));
  assert.deepEqual(plus(old,con(c+r+5n)),plus(A,D));
  rows.push({j:String(j),h:String(h),c:Number(c),g:Number(g),preparedAnchorMod48:Number(expected),preparedAnchorMod32:Number(old32)});
}
console.log(JSON.stringify({symbolicPreparedSegments:rows}));
