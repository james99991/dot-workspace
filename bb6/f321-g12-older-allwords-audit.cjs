'use strict';
// Independent arithmetic: rational endpoints and affine elimination
// in the symbols P and h. No enormous tape or power is materialized.
const assert=require('node:assert/strict');
const gcd=(x,y)=>y===0n?(x<0n?-x:x):gcd(y,x%y);
function f(n,d=1n){const g=gcd(n,d);return [n/g,d/g];}
function a([n,d],[m,e]){return f(n*e+m*d,d*e);}
function m([n,d],q){return f(n*q,d);}
function s(x,y){return a(x,m(y,-1n));}
function less([n,d],[q,e]){return n*e<q*d;}
function eql(x,y){assert.deepEqual(x,y);}
const p=[f(1n),f(0n),f(0n),f(0n)],h=[f(0n),f(1n),f(0n),f(0n)],c=[f(0n),f(0n),f(1n),f(0n)],sigma=[f(0n),f(0n),f(0n),f(1n)];
const add=(x,y)=>x.map((v,i)=>a(v,y[i]));
const mul=(x,q)=>x.map(v=>m(v,q));
const sub=(x,y)=>x.map((v,i)=>s(v,y[i]));
const div=(x,q)=>x.map(([n,d])=>f(n,d*q));
const U=div(sub(sub(mul(p,327680n),mul(h,64513n)),mul(c,304160n)),258052n);
const Y=div(sub(add(mul(p,8n),mul(c,60n)),mul(U,3n)),12289n);
const W=div(sub(sub(sub(mul(p,8n),Y),mul(h,3n)),mul(c,3n)),48n);
const Z=div(sub(add(mul(p,8n),mul(c,51n)),mul(W,3n)),1537n);
const den=77986175680576n;
assert.deepEqual(mul(Z,den),[f(380545204736n),f(9513796623n),f(2597230037532n),f(0n)]);
const V=div(sub(sub(add(W,mul(Z,512n)),h),mul(c,18n)),4n);
const X=sub(mul(V,3n),mul(c,2n)), T=add(V,X);
const B=add(add(Z,mul(h,3n)),mul(c,9n));
assert.deepEqual(add(mul(T,3n),B),mul(p,8n));
const Q0=sub(add(mul(B,2049n),mul(c,159777n-18441n)),mul(p,8n));
const slack=mul(sub(X,Q0),4n);
assert.deepEqual(mul(slack,den),[f(117984002048n),f(-1917836030751963147n),f(-49863736109411702348n),f(0n)]);
// h>=64 is a valid induction base for the scale-vs-index bound.
assert.ok(1000000000n*(64n+1000n)<2n**64n);
const [aP,aH,aC]=mul(slack,den).map(([v,d])=>{assert.equal(d,1n);return v;});
assert.ok(aP*1000000000n>-aH && aP*1000000000n*1000n>-aC);
const coeff=1000n*aP-den;
assert.ok(coeff*1000000000n> -1000n*aH);
assert.ok(coeff*1000000000n*1000n> -1000n*aC);
assert.ok(1000n*24591n<33554432n);
// Derive the first physical step in the second Far group using
// shifted counter mass and the independent linear step rule.
const far=([S,D])=>[add(S,mul(c,6n)),add(sub(mul(D,4n),mul(S,3n)),mul(c,6n))];
const high=([S,D],n)=>[add(S,mul(c,n)),mul(D,2n**n)];
const [M,D]=far(high(far([sub(T,sigma),mul(p,2n)]),9n));
assert.deepEqual(M,add(sub(T,sigma),mul(c,21n)));
assert.deepEqual(D,add(add(sub(mul(B,2049n),mul(p,8n)),mul(sigma,6147n)),mul(c,12249n)));
const margin=sub(mul(M,3n),mul(D,4n));
assert.deepEqual(margin,sub(add(slack,mul(c,516413n)),mul(sigma,24591n)));
// Independent boundary cuts for the two possible leading towers.
const bMin=f(1n,210n),bMax=f(1n,199n),tMin=f(259n,100n),tMax=f(8n,3n),sMax=f(1n,131072n);
const range=(q,a0,f0)=>a(m(bMax,4n*a0*q),m(sMax,4n*f0*q));
assert.ok(less(range(256n,1n,4n),m(tMin,3n)));
assert.ok(less(tMax,m(bMin,1024n)));
assert.ok(less(range(64n,5n,16n),m(tMin,3n)));
assert.ok(less(tMax,m(bMin,5n*128n)));
// These inequalities alone admit the nine-High prefix; they aren't
// a contradiction and do not claim a reachable tape.
const b=f(48796495n,10000000000n);
const [tn,td]=s(f(8n),b);
const q=512n;
assert.ok(less(bMin,b)&&less(b,bMax));
assert.ok(less(m(b,q),f(tn,3n*td)));
assert.ok(less(s(f(8n),b),m(b,4n*q)));
console.log(JSON.stringify({determinantVerified:true,positiveZeroGapSlack:true,smallMassBudget:33554432,
  farPairFirstGap:{phase1:9,phase2:null},
  arithmeticWindowAloneAdmitsGap9:true,blankReachabilityEstablished:false}));
