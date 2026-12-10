"use strict";
// Affine probes synthesize proposed statements only. Every literal
// transition must still be checked in Lean before claiming a theorem.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const out=path.resolve(process.argv[3]??".");
const span=Number(process.argv[4]??32);
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const LS=[O(1n),W(808n),Z(2n),W(2n),O(2n)];
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const TS=([p,q,r,u],wide)=>({q:5,l:[O(3n),W(wide?2n*u+3n:1n),O(2n),W(1n),Z(1n),...LS],
 r:[Z(1n),W(2n*p+5n),O(2n),W(2n*q+10n),O(2n),W(2n*r+2n)]});
const vars=["p","q","r","u"];
const knobs=[Array(4).fill(0n),...vars.map((_,j)=>vars.map((_,i)=>i===j?1n:0n)),[5n,13n,7n,11n]];
function affine(v,checks){
 const terms=[];
 for(let i=0;i<4;i++){const c=checks[i][1]-v;A(c>=0n);if(c)terms.push(c===1n?vars[i]:`${c}*${vars[i]}`);}
 if(v>1n||!terms.length)terms.push(String(v-1n));
 return terms.join("+");
}
function half(states,k){
 const a=states.map(s=>s[k]);
 if(k==="l")for(const x of a)A.deepEqual(x.slice(-LS.length),LS);
 const T=k==="l"?a[0].length-LS.length:a[0].length;
 for(const x of a)A.deepEqual(x.map(x=>x[0]),a[0].map(x=>x[0]));
 const list=a[0].slice(0,T).map(([t,v],i)=>{
  const tail=a.slice(1).map(z=>z[i]);
  A.equal(tail[4][1],v+tail.slice(0,4).reduce((s,w,j)=>s+(w[1]-v)*knobs[5][j],0n));
  return `(.${t},${affine(v,tail)})`;
 });
 return k==="l"?list.map(s=>s+"::").join("")+"L":"["+list.join(",")+"]";
}
const cfg=states=>{
 for(const x of states)A.equal(x.q,states[0].q);
 return `⟨.${mode[states[0].q]},${half(states,"l")},${half(states,"r")}⟩`;
};
let narrow=knobs.map(x=>TS(x,false)),wide=knobs.map(x=>TS(x,true)),parts=0;
for(let start=0;start<578;start+=span){
 const end=Math.min(start+span,578);
 const C=[cfg(narrow)],D=[cfg(wide)];
 for(let i=start;i<end;i++){narrow=narrow.map(step);wide=wide.map(step);C.push(cfg(narrow));D.push(cfg(wide));}
 const unit=`H452Reset578Shard${parts}`;parts++;
 const source=["import H452ResetFFork","namespace BB6.H452","set_option maxHeartbeats 1500000"];
 for(const [arm,x] of [["Narrow",C],["Wide",D]]){
  const name=`h452Reset${arm}Piece${start}`;
  source.push(`theorem ${name} {n : Nat} (p q r ${arm==="Wide"?"u ":""}: Nat) (L : List (TokL × Nat))
    (H0 : MacroAt n ${x[0]}) : MacroAt (n+${end-start}) ${x.at(-1)} := by`);
  for(let i=1;i<x.length;i++)source.push(`  have H${i} : MacroAt (n+${i}) ${x[i]} := .next H${i-1} (by core_step)`);
  source.push(`  exact H${end-start}`,`#print axioms ${name}`);
 }
 source.push("end BB6.H452");
 fs.writeFileSync(path.join(out,unit+".lean"),source.join("\n")+"\n");
}
console.log({parts,span,wideOutput:cfg(wide),narrowOutput:cfg(narrow)});
