"use strict";
// Produce the 76 literal moves of the shared B-to-A connector.
// The three intervening tall cores are applied separately in Lean.
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const tail=[["O",2n],["W",10024n],["O",2n],["W",24243n]];
const parts=[
 [10,[["O",2],["W",7],["O",1],["W",1],["O",2]],15],
 [29,[["O",2],["W",6],["Z",1],["W",1]],11],
 [7,[["O",2],["W",5],["O",2],["W",1],["Z",1],["O",1]],7],
 [30,[["O",2],["W",4],["Z",1],["W",1],["Z",1],["O",1]],3]
];
console.log("import CanonicalRenewal\nnamespace BB6.H452\nset_option maxHeartbeats 1800000");
for(const [[lam,l0,r0],j] of parts.map((p,j)=>[p,j])){
 const run=(a,p)=>{
  const l=l0.map(([k,w],i)=>[k,BigInt(w)+(i===1?2n*a:0n)]);
  let s={q:1,l,r:[["W",BigInt(r0)+2n*p],...tail]},tr=[s];
  for(let i=0;i<lam;i++){s=step(s);A(s);tr.push(s);}
  return tr;
 };
 const base=run(0n,0n),xa=run(1n,0n),xp=run(0n,1n),probe=run(37n,57n);
 const tape=(d,a,p,q,right)=>{
   A(d.length===a.length&&d.length===p.length&&d.length===q.length);
   if(right)for(const h of [d,a,p,q])A.deepEqual(h.slice(-tail.length),tail);
   const v=right?d.slice(0,-tail.length):d;
   return v.map(([k,w],i)=>{
    A(a[i][0]===k&&p[i][0]===k&&q[i][0]===k);
    const f=a[i][1]-w,g=p[i][1]-w;
    A(w>0n&&f>=0n&&g>=0n&&q[i][1]===w+37n*f+57n*g);
    return `(.${k},${[[f,"a"],[g,"p"]].flatMap(([m,x])=>m===0n?[]:[m===1n?x:`${m}*${x}`]).concat(String(w-1n)).join("+")})::`;
   }).join("")+(right?"R":"[]");
 };
 const cfg=base.map((x,i)=>{
  const a=xa[i],p=xp[i],q=probe[i];A(x.q===a.q&&x.q===p.q&&x.q===q.q);
  return `⟨.${modes[x.q]},${tape(x.l,a.l,p.l,q.l,false)},${tape(x.r,a.r,p.r,q.r,true)}⟩`;
 });
 console.log(`theorem h452PostW10ReturnLiteral${j} {n : Nat} (a p : Nat)
    (R : List (TokR × Nat)) (H0 : MacroAt n ${cfg[0]}) :
    MacroAt (n+${lam}) ${cfg.at(-1)} := by`);
 for(let i=1;i<cfg.length;i++)console.log(
  `  have H${i} : MacroAt (n+${i}) ${cfg[i]} := .next H${i-1} (by core_step)`);
 console.log(`  exact H${lam}\n#print axioms h452PostW10ReturnLiteral${j}`);
}
console.log("end BB6.H452");
