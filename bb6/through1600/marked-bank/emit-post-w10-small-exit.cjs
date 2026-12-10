"use strict";
// Literal prefix/suffix of the W1 exception after reversal.
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const tail=[["Z",2n],["W",802n],["O",141n]];
const parts=[
 [13,(a,b)=>[["O",2n],["W",2n*a+5n],["O",1n],["W",1n],["Z",2n],["W",2n*b+2n]],7n],
 [14,(a,b)=>[["O",2n],["W",2n*a+4n],["Z",1n],["W",2n],["O",1n],["W",2n*b+1n]],11n]
];
console.log("import CanonicalRenewal\nnamespace BB6.H452\nset_option maxHeartbeats 1500000");
for(const [[lam,l0,r0],j] of parts.map((p,j)=>[p,j])){
 const run=(a,b)=>{
  let s={q:1,l:[...l0(a,b),...tail],r:[["W",r0]]},tr=[s];
  for(let i=0;i<lam;i++){s=step(s);A(s);tr.push(s);}
  return tr;
 };
 const base=run(0n,0n),xa=run(1n,0n),xb=run(0n,1n),probe=run(37n,57n);
 const tape=(d,a,b,q,left)=>{
   A(d.length===a.length&&d.length===b.length&&d.length===q.length);
   if(left)for(const h of [d,a,b,q])A.deepEqual(h.slice(-tail.length),tail);
   const v=left?d.slice(0,-tail.length):d;
   return v.map(([k,w],i)=>{
    A(a[i][0]===k&&b[i][0]===k&&q[i][0]===k);
    const f=a[i][1]-w,g=b[i][1]-w;
    A(w>0n&&f>=0n&&g>=0n&&q[i][1]===w+37n*f+57n*g);
    return `(.${k},${[[f,"a"],[g,"b"]].flatMap(([m,x])=>m===0n?[]:[m===1n?x:`${m}*${x}`]).concat(String(w-1n)).join("+")})::`;
   }).join("")+(left?"L":"[]");
 };
 const cfg=base.map((x,i)=>{
  const a=xa[i],b=xb[i],q=probe[i];A(x.q===a.q&&x.q===b.q&&x.q===q.q);
  return `⟨.${modes[x.q]},${tape(x.l,a.l,b.l,q.l,true)},${tape(x.r,a.r,b.r,q.r,false)}⟩`;
 });
 console.log(`theorem h452PostW10SmallExitLiteral${j} {n : Nat} (a b : Nat)
    (L : List (TokL × Nat)) (H0 : MacroAt n ${cfg[0]}) :
    MacroAt (n+${lam}) ${cfg.at(-1)} := by`);
 for(let i=1;i<cfg.length;i++)console.log(
  `  have H${i} : MacroAt (n+${i}) ${cfg[i]} := .next H${i-1} (by core_step)`);
 console.log(`  exact H${lam}\n#print axioms h452PostW10SmallExitLiteral${j}`);
}
console.log("end BB6.H452");
