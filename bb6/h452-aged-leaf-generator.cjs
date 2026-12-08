"use strict";
const A=require("node:assert/strict"),{step}=require("./h452-frontier-big.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const LM=O(147187n),RM=O(147191n);
const m=["mAR","mBR","mCL",null,"mEL","mFL"];
const VS=["a","b","c"];
function seed(which,[a,b,c]) {
 a=2n*a+3n;b=2n*b+4n;c=2n*c+2n;
 if(which===0)return {q:1,l:[O(3),W(a),Z(1),LM],r:[O(1),Z(1),O(1),W(2),O(2),W(b),O(2),W(c),RM]};
 if(which===1)return {q:1,l:[O(2),W(b-1n),O(2),W(2),O(2),W(a),Z(1),LM],r:[W(c+1n),RM]};
 return {q:1,l:[O(2),W(b-2n),Z(1),W(2),O(2),W(a),Z(1),LM],r:[W(c+1n),RM]};
}
function sequence(i,x,t){
 let s=seed(i,x), v=[s];
 for(let k=0;k<t;k++){s=step(s);A(s);v.push(s);}
 return v;
}
const names=["bAgedHeadTwoEntersFirstCore","bAgedHeadTwoTurnsSecondCore","bAgedHeadTwoLeavesAtF"];
for(const [id,len] of [14,7,6].entries()){
 const base=sequence(id,[0n,0n,0n],len), shifts=VS.map((_,k)=>sequence(id,VS.map((_,j)=>BigInt(k===j)),len));
 const control=[23n,91n,19n],more=sequence(id,control,len);
 const part=(side,i)=>{
  const terms=base[i][side].map(([tag,w],j)=>{
   if(w===LM[1]||w===RM[1])return side==="l"?"T":"R";
   const c=shifts.map(z=>z[i][side][j][1]-w);
   A.deepEqual(more[i][side][j],[tag,w+c.reduce((s,v,k)=>s+v*control[k],0n)]);
   A(w>=1n&&c.every(x=>x>=0n));
   return "(."+tag+","+c.flatMap((x,k)=>x?[(x!==1n?x+"*":"")+VS[k]]:[]).concat([String(w-1n)]).join("+")+")";
  });
  A.equal(terms.at(-1),side==="l"?"T":"R");
  return terms.join("::");
 };
 const cfg=i=>"⟨."+m[base[i].q]+","+part("l",i)+","+part("r",i)+"⟩";
 console.log(`set_option maxRecDepth 8192 in
theorem ${names[id]} {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h0 : MacroAt n ${cfg(0)}) :
    MacroAt (n+${len}) ${cfg(len)} := by`);
 for(let i=1;i<=len;i++)console.log("  have h"+i+" : MacroAt (n+"+i+") "+cfg(i)+" := .next h"+(i-1)+" (by core_step)");
 console.log("  exact h"+len+"\n\n#print axioms "+names[id]+"\n");
}
