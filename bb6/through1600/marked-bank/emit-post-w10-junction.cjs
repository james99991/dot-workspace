"use strict";
// Affine literal certificate for the shared A-to-B junction.
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const run=(a,b)=>{
 let s={q:0,l:[["O",1n],["W",1n],["Z",2n],["W",a],["O",141n]],r:[["W",b]]};
 const tr=[s];
 for(let i=0;i<105;i++){s=step(s);A(s,`stopped at ${i}`);tr.push(s);}
 return tr;
};
const base=run(2n,5n), xa=run(4n,5n), xb=run(2n,7n), probe=run(618n,411n);
const tape=(d,a,b,p,tail)=>{
 A(d.length===a.length&&d.length===b.length&&d.length===p.length);
 if(tail==="L")for(const q of [d,a,b,p])A.deepEqual(q.at(-1),["O",141n]);
 return d.slice(0,tail==="L"?-1:undefined).map(([k,x],i)=>{
  A(a[i][0]===k&&b[i][0]===k&&p[i][0]===k);
  const c=a[i][1]-x,e=b[i][1]-x;
  A(x>=1n&&c>=0n&&e>=0n&&p[i][1]===x+c*308n+e*203n);
  return `(.${k},${[[c,"a"],[e,"b"]].flatMap(([m,v])=>m===0n?[]:[m===1n?v:`${m}*${v}`]).concat(String(x-1n)).join("+")})::`;
 }).join("")+(tail==="L"?"L":"[]");
};
const frames=base.map((t,i)=>{
 const a=xa[i],b=xb[i],p=probe[i];
 A(t.q===a.q&&t.q===b.q&&t.q===p.q);
 return `⟨.${modes[t.q]},${tape(t.l,a.l,b.l,p.l,"L")},${tape(t.r,a.r,b.r,p.r,"R")}⟩`;
});
console.log(`import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 2000000
/-- The shared 53-dispatch A-to-B junction, expanded to 105 stack
macros. Only the two exposed width parameters depend on the input. -/
theorem h452PostW10ReverseToTransfer {n : Nat} (a b : Nat)
    (L : List (TokL × Nat))
    (H0 : MacroAt n ${frames[0]}) :
    MacroAt (n+105) ${frames.at(-1)} := by`);
for(let i=1;i<frames.length;i++)console.log(
 `  have H${i} : MacroAt (n+${i}) ${frames[i]} := .next H${i-1} (${i===1?`by
    simp [stepMacro,pushWL,pushOL,pushZ1L,pushZL,pushOR,Nat.add_mod,
      show (2*b+4)/2=b+2 by omega,Nat.mul_add]
    <;> omega`:"by core_step"})`);
console.log(`  exact H105
#print axioms h452PostW10ReverseToTransfer
end BB6.H452`);
