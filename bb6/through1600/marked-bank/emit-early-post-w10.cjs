"use strict";
// Affine literal certificates. The 19-block's short core is applied separately.
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"], marks=[["O",141n],["O",241n]];
const parts=[
 ["BeforeShort",18,(a,b)=>[["O",2n],["W",2n*a+4n],["Z",1n],["W",2n*b+3n]],p=>2n*p+3n],
 ["Eleven",11,(a,b)=>[["O",2n],["W",2n*a+2n],["Z",1n],["W",1n],["Z",1n],["W",2n*b+1n]],p=>2n*p+3n],
 ["ToReverse",30,(a,b)=>[["O",2n],["W",2n*a+2n],["Z",1n],["W",1n],["Z",1n],["O",1n]],p=>2n*p+3n]
];
console.log("import CanonicalRenewal\nnamespace BB6.H452\nset_option maxHeartbeats 1500000");
for(const [id,lam,l0,r0] of parts){
 const leftOpen=id!=="ToReverse";
 const run=(a,b,p)=>{
  let s={q:1,l:[...l0(a,b),...(leftOpen?[marks[0]]:[])],r:[["W",r0(p)],marks[1]]},tr=[s];
  for(let i=0;i<lam;i++){s=step(s);A(s);tr.push(s);}
  return tr;
 };
 const base=run(0n,0n,0n),xa=run(1n,0n,0n),xb=run(0n,1n,0n),xp=run(0n,0n,1n),probe=run(37n,57n,85n);
 const tape=(d,a,b,p,q,left)=>{
   const end=marks[left?0:1];
   A(d.length===a.length&&d.length===b.length&&d.length===p.length&&d.length===q.length);
   const open=!left||leftOpen;
   if(open)for(const h of [d,a,b,p,q])A.deepEqual(h.at(-1),end);
   return d.slice(0,open?-1:undefined).map(([k,w],i)=>{
    A(a[i][0]===k&&b[i][0]===k&&p[i][0]===k&&q[i][0]===k);
    const f=a[i][1]-w,g=b[i][1]-w,h=p[i][1]-w;
    A(w>0n&&f>=0n&&g>=0n&&h>=0n&&q[i][1]===w+37n*f+57n*g+85n*h);
    return `(.${k},${[[f,"a"],[g,"b"],[h,"p"]].flatMap(([m,x])=>m===0n?[]:[m===1n?x:`${m}*${x}`]).concat(String(w-1n)).join("+")})::`;
   }).join("")+(left?(open?"L":"[]"):"R");
 };
 const cfg=base.map((x,i)=>{
  const a=xa[i],b=xb[i],p=xp[i],q=probe[i];A(x.q===a.q&&x.q===b.q&&x.q===p.q&&x.q===q.q);
  return `⟨.${modes[x.q]},${tape(x.l,a.l,b.l,p.l,q.l,true)},${tape(x.r,a.r,b.r,p.r,q.r,false)}⟩`;
 });
 console.log(`theorem h452EarlyPostW10${id} {n : Nat} (${leftOpen?"a b p":"a p"} : Nat)
    ${leftOpen?"(L : List (TokL × Nat)) ":""}(R : List (TokR × Nat)) (H0 : MacroAt n ${cfg[0]}) :
    MacroAt (n+${lam}) ${cfg.at(-1)} := by`);
 for(let i=1;i<cfg.length;i++)console.log(
  `  have H${i} : MacroAt (n+${i}) ${cfg[i]} := .next H${i-1} (by core_step)`);
 console.log(`  exact H${lam}\n#print axioms h452EarlyPostW10${id}`);
}
console.log("end BB6.H452");
