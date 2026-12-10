"use strict";
// Generate exact local proof candidates. Numeric probes discover affine
// expressions only; the Lean kernel subsequently checks every step.
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const LS=[O(1n),W(808n),Z(2n),W(2n),O(2n)],RS=[W(904n),O(2n),W(2n)];
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const TS=(p,u,wide)=>({q:5,l:[O(3n),W(wide?2n*u+3n:1n),O(2n),W(1n),Z(1n),...LS],
  r:[Z(1n),W(2n*p+(process.argv[3]==="odd"?3n:2n)),O(2n),...RS]});
const affine=(b,d,e)=> {
 const c=b-6n*d-2n*e;
 A(d>=0n&&e>=0n&&c>=0n);
 const terms=[];
 if(d)terms.push(`${d===1n?"":d+"*"}p`);
 if(e)terms.push(`${e===1n?"":e+"*"}u`);
 if(c||!terms.length)terms.push(String(c));
 return terms.join("+");
};
const ser=(v,x,y,side)=>{
 const tail=side==="L"?LS:RS;
 A.deepEqual(v.slice(-tail.length),tail);A.deepEqual(x.slice(-tail.length),tail);A.deepEqual(y.slice(-tail.length),tail);
 const a=v.slice(0,-tail.length),b=x.slice(0,-tail.length),c=y.slice(0,-tail.length);
 A.deepEqual(a.map(x=>x[0]),b.map(x=>x[0]));A.deepEqual(a.map(x=>x[0]),c.map(x=>x[0]));
 return a.map(([k,w],i)=>`(.${k},${affine(w-1n,b[i][1]-w,c[i][1]-w)})::`).join("")+side;
};
const cfg=([v,x,y])=>{
 A.equal(v.q,x.q);A.equal(v.q,y.q);
 return `⟨.${mode[v.q]},${ser(v.l,x.l,y.l,"L")},${ser(v.r,x.r,y.r,"R")}⟩`;
};
console.log("import H452ResetFFork\nnamespace BB6.H452\nset_option maxHeartbeats 1500000");
for(const wide of [false,true]){
 let s=[TS(6n,2n,wide),TS(7n,2n,wide),TS(6n,3n,wide)];
 const lines=[cfg(s)];
 for(let i=0;i<17;i++){s=s.map(step);lines.push(cfg(s));}
 const name=(wide?"h452ResetWideShared17":"h452ResetNarrowShared17")+(process.argv[3]==="odd"?"Odd":"");
 console.log(`theorem ${name} {n : Nat} (p ${wide?"u ":""}: Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ${lines[0]}) :
    MacroAt (n+17) ${lines[17]} := by`);
 for(let i=1;i<=17;i++)console.log(`  have H${i} : MacroAt (n+${i}) ${lines[i]} := .next H${i-1} (by core_step)`);
 console.log("  exact H17\n#print axioms "+name);
}
console.log("end BB6.H452");
