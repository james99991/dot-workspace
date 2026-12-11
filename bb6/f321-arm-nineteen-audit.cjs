"use strict";
const A=require("node:assert/strict");
const {armNineteenBands}=require("./f321-arm-nineteen.cjs");
const {phaseTwoPieces}=require("./f321-phase-two-pieces.cjs");
const {fullStep,checkRoute}=require("./f321-backward-reset.cjs");
const {prepared,rootAncestry}=require("./f321-affine-ancestry.cjs");
function exact(U,z){
 let V=U+(3n*z+5n)/2n,k=0n;
 while(V%4n===0n){V/=4n;k++;}
 if(V<3n||V%2n===0n||(V+2n*k)%4n!==3n)return null;
 const w=U+2n*z+1n-V-6n*k,q=(w-3n)/2n;
 A.equal(w%4n,1n);
 return {a:V+q,d:q,word:"H"+"F".repeat(Number(k))+"H"};
}
const audit={tested:0,survivors:0,fixedRejected:0,maxBands:0,authenticNineteen:0,authenticMiddleRangeNineteen:0,authenticStrictRangeNineteen:0,
 authenticStrictRangeThirteen:0,authenticThirteenFar:0,authenticThirteenTwoFar:0};
for(let U=145n;U<25100n;U+=128n){
 const lo=(U-3n)/2n,hi=3n*lo,first=19n+24n*((lo-19n+23n)/24n);
 const bands=armNineteenBands(U,first,(hi-first)/24n),found=new Map();
 audit.maxBands=Math.max(audit.maxBands,bands.length);
 for(const p of bands)for(let k=0n;k<=p.len;k++){
  const z=p.z+k*p.dz, a=p.a+k*p.da,d=p.d+k*p.dd;
  A(z>=first&&z<=hi&&z%24n===19n&&!found.has(z));
  A.deepEqual(checkRoute(a,d,p.word),[U+z,z]);
  found.set(z,{a,d,word:p.word});
 }
 for(let z=first;z<=hi;z+=24n){
  audit.tested++;
  const q=exact(U,z);
  A.deepEqual(found.get(z)??null,q);
  if(q)audit.survivors++;
  const t=(z-19n)/24n;
  if(t%4n>=2n||t%16n===8n||t%16n===12n){A(!q);audit.fixedRejected++;}
 }
}
let a=1n,d=1n,history=[];
for(let i=0;i<2000000;i++){
 const U=a-d, lo=(U-3n)/2n, inRange=lo<=d&&d<=3n*lo;
 if(U%128n===17n&&inRange&&d%24n===13n)audit.authenticStrictRangeThirteen++;
 if(U>0n&&U%8n===1n&&d%24n===19n){
  const q=exact(U,d),B=armNineteenBands(U,d,0n);
  A(q&&B.length===1);
  const old=history.at(-q.word.length);
  A.deepEqual(old.slice(0,2),[q.a,q.d]);
  A.deepEqual(checkRoute(q.a,q.d,q.word),[a,d]);audit.authenticNineteen++;
  if(inRange){audit.authenticMiddleRangeNineteen++;if(U%128n===17n)audit.authenticStrictRangeNineteen++;}
 }
 if(U>0n&&U%8n===1n&&d%24n===13n){
  const t=(d-13n)/24n;
  if(t>0n&&t%4n===0n){A.equal(history.at(-1)[2],"F");audit.authenticThirteenFar++;}
  if(U%128n===17n&&t%16n===4n){A.equal(history.at(-2)[2],"F");audit.authenticThirteenTwoFar++;}
 }
 const q=fullStep(a,d);A(q);
 history.push([a,d,q[2]]);if(history.length>128)history.shift();[a,d]=q;
}
const T=prepared([3,9,2,20892,32256]),U=(T.a+2n)/4n,lo=(U-3n)/2n,hi=3n*lo;
A.equal(U%128n,17n);
const f=19n+24n*((lo-19n+23n)/24n),bands=armNineteenBands(U,f,(hi-f)/24n);
const pieces=phaseTwoPieces(T.a,"",true,true);
for(const p of [pieces[0],pieces[1],pieces[Math.floor(pieces.length/2)],pieces.at(-2),pieces.at(-1)])for(const i of [0n,p.len]){
 A.deepEqual(checkRoute(p.a+i*p.da,p.d+i*p.dd,p.word),[T.a,2n]);
}
let queries=0;
for(let a=0n;a<=2400n;a++){
 const x=rootAncestry(a,2n),y=rootAncestry(a,2n,{phaseTwo:true});
 A(x.complete&&y.complete);A.equal(x.root,y.root);queries++;
}
console.log(JSON.stringify({model:"F321 counter model; not a blank-tape verdict",...audit,
 queries,largeFamily:{h:Number(T.h),armCandidateDecimalDigits:((hi-f)/24n+1n).toString().length,
  affineBands:bands.length,allPhaseTwoPieces:pieces.length,furthestFarDepth:Number(bands.at(-1).k)}}));
