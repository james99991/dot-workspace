#!/usr/bin/env node
// Explicit terminal points in every full-rank additive grid of prepared counters.
// This is an obstruction to an invariant, not a blank-tape halt certificate.
"use strict";
const assert = require("node:assert/strict");
const {witness,residues} = require("./f321-congruence-obstruction.cjs");
const add=([a,b],[c,d])=>[a+c,b+d], mul=(k,[a,b])=>[k*a,k*b];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const abs=a=>a<0n?-a:a;
const sum=([a,d])=>a+d;
function interiorHole(u,v) {
  // Strictly interior dyadic cell, then a suffix that forces a 01 token.
  if(u[0]*sum(v)>v[0]*sum(u))[u,v]=[v,u];
  assert(u[0]*sum(v)<v[0]*sum(u));
  let Q=2n,k=1,P;
  for(;;Q*=2n,k++){
    P=Q*u[0]/sum(u)+1n;
    if((P+1n)*sum(v)<Q*v[0]) break;
  }
  let bits=P.toString(2).padStart(k,"0"),i=0;
  while(i<bits.length&&bits.slice(i,i+2)!=="01"){
    if(bits[i]==="1")i++;
    else if(i+1<bits.length)i+=2;
    else break;
  }
  if(bits.slice(i,i+2)!=="01")bits+=i<bits.length?"1":"01";
  // Midpoint; cannot be an endpoint under any earlier shift.
  const n=2n*BigInt("0b"+bits)+1n, d=1n<<BigInt(bits.length+1);
  assert(u[0]*d<n*sum(u)&&n*sum(v)<v[0]*d);
  return [n,d];
}

function regularResetRay(base,u,v) {
  assert([...base,...u,...v].every(x=>x>=0n));
  const [p,q]=interiorHole(u,v);
  const x=abs(q*v[0]-p*sum(v)), y=abs(q*u[0]-p*sum(u)),g=gcd(x,y);
  const weights=[x/g,y/g], dir=add(mul(weights[0],u),mul(weights[1],v));
  let [a,d]=base,[da,dd]=dir, floor=0n, word="";
  const ensure=(offset,slope,threshold)=>{
    assert(slope>0n);
    if(offset<threshold){
      const f=(threshold-offset+slope-1n)/slope;
      if(f>floor)floor=f;
    }
  };
  for(;;){
    if(da>dd){
      ensure(a-d,da-dd,2n);
      [a,d]=[a-d-2n,2n*d+3n];
      [da,dd]=[da-dd,2n*dd];
      word+="H";
    }else if(dd>3n*da){
      ensure(d-3n*a,dd-3n*da,1n);
      [a,d]=[4n*a+6n,d-3n*a];
      [da,dd]=[4n*da,dd-3n*da];
      word+="F";
    }else {
      ensure(d-a,dd-da,1n);
      ensure(3n*a-d,3n*da-dd,0n);
      break;
    }
    assert(word.length<=2*q.toString(2).length,"hole construction must terminate");
  }
  const [A,D]=[a+floor*da,d+floor*dd];
  const phase=(D-A)%2n===0n?2n:1n;
  const anchor=4n*A+6n, stride=8n*da;
  assert(anchor>=0n&&stride>0n);
  return {floor,weights,dir,word,phase,anchor,stride};
}

function step(a,d) {
  if(a>=d+2n) return ["H",a-d-2n,2n*d+3n];
  if(a===d+1n) return ["!"];
  if(a===d) return ["E",2n*a+4n,1n];
  if(d>=3n*a+1n) return ["F",4n*a+6n,d-3n*a];
  return ["M",4n*a+6n,(d-a)%2n===0n?2n:1n];
}
function replayToAnchor(base,ray,k) {
  let [a,d]=add(base,mul(ray.floor+2n*k,ray.dir));
  let T=a+d+4n,A=a+2n,V=0n,n=0n,ones=0n;
  const T0=T,A0=A;
  for(const z of ray.word+"M"){
    const [branch,x,y]=step(a,d);
    assert.equal(branch,z);
    if(z==="H"||z==="F"){
      for(const b of z==="H"?[1n]:[0n,0n]){
        V=2n*V+b*T;A=2n*A-b*T;T+=3n-2n*b;n++;ones+=b;
      }
      assert.equal(T,x+y+4n);
      assert.equal(A,x+2n);
      assert.equal(T,T0+3n*n-2n*ones);
      assert.equal(A+V,A0<<n);
      assert.equal(2n*A===T+1n,(A0<<(n+1n))===T+1n+2n*V);
    }
    [a,d]=[x,y];
  }
  assert.deepEqual([a,d],[ray.anchor+k*ray.stride,ray.phase]);
  return [a,d];
}

function gridWitness(base,u,v,maxReplay=50000n) {
  const ray=regularResetRay(base,u,v);
  for(const k of [0n,1n,29n])replayToAnchor(base,ray,k);
  // R_h(c) >= 2^h for h>=2 and c>=0, so this lower bound suffices.
  const h=witness(ray.stride,ray.anchor,ray.phase,0n,BigInt(ray.anchor.toString(2).length+2));
  const [x,y]=residues(h,ray.stride,ray.anchor,ray.phase);
  assert.equal((x-y-1n)%ray.stride,0n);
  if(h>maxReplay)return {ray,h,replayed:false};
  const real=2n*(ray.phase+3n)*(1n<<h)-ray.phase-5n-h;
  assert(real>=ray.anchor&&(real-ray.anchor)%ray.stride===0n);
  const k=(real-ray.anchor)/ray.stride;
  let [a,d]=replayToAnchor(base,ray,k);
  for(let i=0n;i<h;i++){
    const [z,x,y]=step(a,d);
    assert.equal(z,"H");
    [a,d]=[x,y];
  }
  assert.deepEqual(step(a,d),["!"]);
  return {ray,h,replayed:true};
}

// The exact necessary and sufficient line test for a perpetual H/F word.
// Coordinates here are (sum, a); M,C,B give a' = M a + C sum + B.
function wordForm(word) {
  assert(/^[HF]+$/.test(word));
  let M=1n,C=0n,B=0n,delta=0n;
  const phases=[];
  for(const z of word){
    phases.push({M,C,B,delta,z});
    if(z==="H"){[M,C,B]=[2n*M,2n*C-1n,2n*B-delta-2n];delta+=1n;}
    else {[M,C,B]=[4n*M,4n*C,4n*B+6n];delta+=6n;}
  }
  return {M,C,B,delta,phases};
}
function perpetual(word,a,d) {
  const {M,C,B,delta,phases}=wordForm(word);
  const S=a+d,e=M-1n;
  if(e*(e*a+C*S+B)+C*delta!==0n)return false;
  for(const p of phases){
    const t=S+p.delta,b=p.M*a+p.C*S+p.B;
    const derivative=-p.M*C+p.C*e;
    if(p.z==="H"&&(2n*b-t<2n||2n*derivative<e))return false;
    if(p.z==="F"&&(t-4n*b<1n||4n*derivative>e))return false;
    if(b<0n||b>t||derivative<0n||derivative>e)return false;
  }
  return true;
}
// Independent finite square sieve, factoring q instead of enumerating primes.
function smallPeriodicSieve() {
  const miss=[], eligible=[];
  const inHole=(q,x)=>5*q<8*x&&8*x<6*q;
  for(let q=3;q<2048;q+=2){
    let p=3;
    while(p*p<=q&&q%p!==0)p+=2;
    if(p*p>q)p=q;
    if(p%4!==3)continue;
    let u=q;while(u%p===0)u/=p;
    if(u!==1)continue;
    eligible.push(q);
    let pos=false,neg=false;
    for(let i=1;i<q&&!(pos&&neg);i++) if(i%p!==0){
      const sq=i*i%q;
      pos||=inHole(q,sq);neg||=inHole(q,q-sq);
    }
    if(!pos||!neg)miss.push(q);
  }
  assert.equal(eligible.length,172);
  assert.deepEqual(miss,[3,7,9,11,19]);
  for(const [q,e] of [[3,1],[9,3],[11,5],[19,9]])assert.equal(2**e%q,q-1);
  assert.deepEqual([1,2,4].map(x=>2*x%7),[2,4,1]);
  // The other coset, {3,5,6}, contains 5/7 in the forbidden interval.
  assert(inHole(7,5));
  return eligible.length;
}
if(require.main===module){
  const cases=[
    [[0n,0n],[1n,0n],[0n,1n]],
    [[2n,1n],[7n,1n],[2n,6n]],
    [[17n,29n],[14n,5n],[7n,12n]],
    [[15n,8n],[100n,101n],[101n,102n]], // narrow cone, many exact H/F steps
    [[1n,2n],[1n,13n],[2n,27n]], 
  ];
  for(let i=1n;i<=48n;i++)cases.push([[i*i,3n*i],[i+1n,i],[i,i+1n]]);
  let replayed=0;
  for(const spec of cases){const w=gridWitness(...spec);replayed+=Number(w.replayed);}
  assert(replayed>0);
  assert(perpetual("HF",6n,3n));
  assert(perpetual("FH",1n,9n));
  assert(!perpetual("HF",6n,4n));
  console.log({grids:cases.length,replayed,symbolic:cases.length-replayed,smallDenominators:smallPeriodicSieve()});
}
module.exports={regularResetRay,gridWitness,wordForm,perpetual};
