"use strict";
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const names="abep";
const toT=xs=>xs.map(([k,w])=>[k,BigInt(w)]);
function build(id,num,frame){
 const run=(a,b,e,p)=>{
   const [L,R]=frame(a,b,e,p);
   let s={q:1,l:toT(L.concat([["O",141]])),r:toT(R.concat([["O",241]]))},trace=[s];
   for(let i=0;i<num;i++){s=step(s);A(s);trace.push(s);}
   return trace;
 };
 const base=run(0,0,0,0), basis=[run(1,0,0,0),run(0,1,0,0),run(0,0,1,0),run(0,0,0,1)], probe=run(7,11,101,43);
 function tape(t,e,p,tail){
   const check=tail==="L"?141n:241n;
   A.equal(t.at(-1)[1],check);A.equal(e.at(-1)[1],check);
   A(e.length===t.length&&p.every(q=>q.length===t.length&&q.at(-1)[1]===check));
   return t.slice(0,-1).map(([k,x],i)=>{
     A(e[i][0]===k&&p.every(q=>q[i][0]===k));
     let c=p.map(q=>q[i][1]-x);
     A.equal(e[i][1],x+c[0]*7n+c[1]*11n+c[2]*101n+c[3]*43n);
     A(c.every(y=>y>=0n));
     let v=c.map((g,j)=>!g?"":g===1n?names[j]:g+"*"+names[j]).filter(Boolean);
     if(x>1n||!v.length)v.push(String(x-1n));
     return "(."+k+","+v.join("+")+")::";
   }).join("")+tail;
 }
 const frames=base.map((t,i)=>{
   let e=probe[i],p=basis.map(s=>s[i]);A(e.q===t.q&&p.every(s=>s.q===t.q));
   return "⟨."+modes[t.q]+","+tape(t.l,e.l,p.map(s=>s.l),"L")+","+tape(t.r,e.r,p.map(s=>s.r),"R")+"⟩";
 });
 console.log(`theorem h452PostW10TransferLiteral${id} {n : Nat} (a b e p : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ${frames[0]}) :
    MacroAt (n+${num}) ${frames.at(-1)} := by`);
 for(let i=1;i<=num;i++) console.log(`  have H${i} : MacroAt (n+${i}) ${frames[i]} := .next H${i-1} (${id==="BeforeTall"&&i===9?"by simp [stepMacro, pushWL, pushOL, pushZ1L, pushOR, Nat.mul_succ] <;> omega":"by core_step"})`);
 console.log(`  exact H${num}
#print axioms h452PostW10TransferLiteral${id}`);
}
console.log("import CanonicalRenewal\nnamespace BB6.H452\nset_option maxHeartbeats 1500000");
build("BeforeTall",13,(a,b,e,p)=>[[["O",2],["W",2*a+5],["O",1],["W",2*b+3],["Z",2],["W",2*e+2]],[["W",2*p+3]]]);
build("BeforeShort",18,(a,b,e,p)=>[[["O",2],["W",2*a+4],["Z",1],["W",2*b+4],["O",1],["W",2*e+1]],[["W",2*p+7]]]);
console.log("end BB6.H452");
