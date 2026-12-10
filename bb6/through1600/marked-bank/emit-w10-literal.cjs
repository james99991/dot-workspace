"use strict";
const A=require("node:assert/strict"),path=require("node:path");
const model=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const tok=(e,w)=>[e,BigInt(w)];
const run=(a,b,c)=>{
 let s={q:1,l:[tok("O",2),tok("W",2*a+2),tok("Z",1),tok("W",2*b+4),tok("O",788)],r:[tok("W",3),tok("O",2),tok("W",2*c+2),tok("O",2),tok("W",888)]};
 let states=[s];
 for(let i=0;i<39;i++) {s=model.step(s);A(s);states.push(s);}
 return states;
};
const base=run(0,0,0), basis=[run(1,0,0),run(0,1,0),run(0,0,1)], probe=run(7,11,101);
function tape(t,e,p,tail){
 const cut=t.at(-1), sentinel=tail=="L"?788n:888n;
 A.equal(cut[1],sentinel);A.equal(e.at(-1)[1],sentinel);
 A(e.length===t.length&&p.every(q=>q.length===t.length));
 return t.slice(0,-1).map(([k,x],i)=>{
  A(e[i][0]===k&&p.every(q=>q[i][0]===k));
  let c=p.map(q=>q[i][1]-x);
  A.equal(e[i][1],x+c[0]*7n+c[1]*11n+c[2]*101n);
  A(c.every(y=>y>=0n));
  let f=c.map((g,j)=>!g?"":g===1n?"abc"[j]:g+"*"+"abc"[j]).filter(Boolean);
  if(x>1n||!f.length)f.push(String(x-1n));
  return "(."+k+","+f.join("+")+")::";
 }).join("")+tail;
}
const layout=base.map((t,i)=>{
 let e=probe[i],p=basis.map(s=>s[i]);A(e.q===t.q&&p.every(s=>s.q===t.q));
 return "⟨."+mode[t.q]+","+tape(t.l,e.l,p.map(s=>s.l),"L")+","+tape(t.r,e.r,p.map(s=>s.r),"R")+"⟩";
});
console.log(`import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
/-- The W10 exit after its two paid tall cores: a 39-literal handoff,
with both deep tapes opaque. Widths here are stored, not physical. -/
theorem h452W10LiteralExit {n : Nat} (a b c : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ${layout[0]}) :
    MacroAt (n+39) ${layout.at(-1)} := by`);
for(let i=1;i<40;i++)console.log(`  have H${i} : MacroAt (n+${i}) ${layout[i]} := .next H${i-1} (by core_step)`);
console.log(`  exact H39
#print axioms h452W10LiteralExit
end BB6.H452`);
