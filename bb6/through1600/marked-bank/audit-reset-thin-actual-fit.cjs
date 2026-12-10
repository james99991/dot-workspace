"use strict";
// Locate the next structurally matching reset on the narrow prepared arm.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(dir+"/h452-frontier-big.cjs"),{skipCountOnly:sk}=require(dir+"/h452-fast-counted.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8"))[0];
const parse=a=>a.map(([k,w])=>[k,BigInt(w)]);
const s0={q:raw.q,l:parse(raw.l),r:parse(raw.r)};
const run=(s,n)=>{for(let i=0;i<n;i++){s=step(s);A(s,"missing step "+(i+1));}return s;};
const is=(a,i,k,n)=>a[i]?.[0]===k&&(n===undefined||a[i][1]===BigInt(n));
const F=({q,l,r})=>q===5&&is(l,0,"O",3)&&is(l,1,"W",1)&&is(l,2,"O",2)&&is(l,3,"W",1)&&is(l,4,"Z",1)&&
 r.length===6&&is(r,0,"Z",1)&&is(r,1,"W")&&is(r,2,"O",2)&&is(r,3,"W",2)&&is(r,4,"O",2)&&is(r,5,"W");
let s=run(s0,578), i=0, jumps=0,clock=0n;
while(!F(s)&&i<1000){
 const u=sk(s);s=u??step(s);A(s);clock+=u?.ms??1n;jumps+=Number(!!u);i++;
}
A.equal(i,53); A(F(s));
const L=s.l.slice(5),x=s.r[1][1],z=s.r[5][1],C=run(s,322);
A.equal(C.q,2);A.deepEqual(C.l,L);A.deepEqual(C.r,[O(1),W(3),O(2),W(x-3n),O(2),W(z+18n)]);
A(is(L,0,"W")&&L[0][1]>1n&&is(L,1,"O",2));
const check=run(C,3);A.equal(check.q,1);
let checked=0;
for(let x=5n;x<=77n;x+=2n)for(const z of [2n,6n,20n,100n]){
 const l=[W(701),O(2),W(3)],start={q:5,l:[O(3),W(1),O(2),W(1),Z(1),...l],r:[Z(1),W(x),O(2),W(2),O(2),W(z)]};
 const out=run(start,322);
 A.deepEqual([out.q,out.l,out.r],[2,l,[O(1),W(3),O(2),W(x-3n),O(2),W(z+18n)]]);
 checked++;
}
console.log(JSON.stringify({modelOnly:true,thinFForkAtDispatch:i,accelerations:jumps,elapsedMacroClockBits:clock.toString(2).length,
  narrowExposedAt:322,hiddenWidthBits:L[0][1].toString(2).length,nextOnesWidth:Number(L[1][1]),wideTailSafelyContinuesTo:"B",literalMacroSamples:checked}));
