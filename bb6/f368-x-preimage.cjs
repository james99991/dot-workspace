// Exact X-adic backward cylinders for a specified sequence of capped blocks.
// Relies on the independently checked grammar, not on a long root scan.
"use strict";
const assert=require("node:assert/strict");
const {norm,polyStep,preparedCylinder,replayPreparedPrefix}=require("./f368-replay.cjs");
const mask=k=>(1n<<BigInt(k))-1n;
function changeBasis(f){
  // z -> 1+X (or X -> 1+z); involution over F2.
  let t=1n,out=0n;
  for(;f;f>>=1n,t^=t<<1n) if(f&1n) out^=t;
  return out;
}
function divideZPower(f,e,k){
  // Work in F2[X]/X^k. For each set binary digit in e, invert
  // (1+X)^(2^j)=1+X^(2^j) by the finite geometric product.
  const bound=mask(k);
  let u=f&bound;
  for(let j=1;e>0;e>>=1,j*=2) if(e&1){
    for(let d=j;d<k;d*=2) u=(u^(u<<BigInt(d)))&bound;
  }
  return u;
}
function edge(s,r){
  assert(Number.isSafeInteger(r)&&r>=0&&r<=302);
  let M=0,t=s,k=0;
  while(k++<r){
    const p=norm(true,t);
    assert(p&&/^U+$/.test(p.lead));
    M+=p.lead.length;t=p.suffix;
  }
  const q=norm(false,t);
  assert(q);
  const m=q.lead.length, e=M+m+1;
  let V=0n;
  for(const a of q.lead) V=(V<<1n)^BigInt(a==="V");
  const L=V^(((1n<<BigInt(M+1))-1n)<<BigInt(m));
  return {source:s,target:q.suffix,r,e,L};
}
function preimage(rule,Q,k){
  assert(Q>=0n&&Q<=mask(k));
  const H=divideZPower(Q^changeBasis(rule.L),rule.e,k);
  return {residue:(1n<<BigInt(rule.r))^(H<<BigInt(rule.r+1)),
          bits:k+rule.r+1};
}
function pullback(path,residue,bits){
  let x={residue,bits};
  for(let j=path.length-1;j>=0;j--){
    if(j+1<path.length) assert.equal(path[j].target,path[j+1].source);
    x=preimage(path[j],x.residue,x.bits);
  }
  return x;
}
function forwardBlock(P,s,r){
  for(let i=0;i<=r;i++){
    const step=polyStep(P,s);
    assert(step&&step.pending===(i<r));
    P=step.P;s=step.suffix;
  }
  return {P,s};
}
function isVal(P,k) {
  const x=changeBasis(P);
  return (x & mask(k+1))===(1n<<BigInt(k));
}
if(require.main===module){
  // Check exact cylinder bijections on both minimum representatives
  // and samples with a change above the entire cylinder.
  for(const r of [0,1,3,14,222,302]){
    const er=edge("",r);
    const Q=37n,k=13;
    const c=preimage(er,Q,k);
    for(const high of [0n,1n,69n]){
      const P=changeBasis(c.residue^(high<<BigInt(c.bits)));
      const a=forwardBlock(P,"",r);
      assert.equal(changeBasis(a.P)&mask(k),Q);
      assert.equal(a.s,er.target);
    }
  }
  // Danger precursor: P^3 D P^222 D before a final valuation 303.
  const e0=edge("",3),e1=edge(e0.target,222);
  const cap=pullback([e0,e1],0n,303);
  const fatal=pullback([e0,e1],1n<<303n,304);
  assert.equal(cap.bits,530);
  assert.equal(fatal.bits,531);
  assert.equal(fatal.residue&mask(cap.bits),cap.residue);
  assert.notEqual(fatal.residue,1n);
  const P=changeBasis(fatal.residue);
  assert.equal(P.toString(2).length-1,530);
  const known="1110"+"1".repeat(222)+"0"+"1".repeat(303)+"0";
  assert.equal(P,preparedCylinder(known));
  let end=forwardBlock(P,"",3);
  end=forwardBlock(end.P,end.s,222);
  assert(isVal(end.P,303));
  for(let i=0;i<303;i++){
    const a=polyStep(end.P,end.s);
    assert(a&&a.pending);
    end={P:a.P,s:a.suffix};
  }
  assert.equal(polyStep(end.P,end.s),null);
  const survivor=changeBasis(cap.residue);
  assert.equal(survivor.toString(2).length-1,524);
  let live=forwardBlock(survivor,"",3);
  live=forwardBlock(live.P,live.s,222);
  assert(isVal(live.P,304));
  forwardBlock(live.P,live.s,304);
  const verified=replayPreparedPrefix(survivor,532);
  assert.deepEqual(verified,{ordinaryTicks:15145130,degree:1019,suffix:"CUVUVUVU"});
  console.log("Exact X-adic preimage:", {firstCapBits:cap.bits,leastCapHitDegree:524,
    sharpFatalBits:fatal.bits,leastFatalItineraryDegree:530,blankExcludedForThisItinerary:true});
  console.log("Prepared cap hit survives 304 pending returns and the following clean boundary",
    {valuation:304,checkedReturns:532,...verified});
}
module.exports={edge,preimage,pullback,changeBasis};
