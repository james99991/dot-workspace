"use strict";
const A=require("node:assert/strict");const m=12289n;
const exps=[20892,20892+32256,20892+2*32256,20892+3*32256,129024];
const vals=Array.from({length:18},(_,i)=>(({n:1<<i,r:0n})));
for(let i=0;i<vals.length;i++)vals[i].r=i?vals[i-1].r**2n%m:2n;
function emit(){
 const lines=["import F321DirectReset","","namespace BB6.F321","",
 "@[irreducible] def g12pow (n : Nat) : Nat := 2^n%12289",
 "theorem g12pow_eq (n : Nat) : g12pow n = 2^n%12289 := by unfold g12pow; rfl","",
 `private theorem powJoin {a b x y : Nat}
    (h : g12pow a=x) (g : g12pow b=y) :
    g12pow (a+b)=(x*y)%12289 := by
  simp only [g12pow_eq] at h g ⊢
  rw [Nat.pow_add,Nat.mul_mod,h,g]`,""];
 for(const v of vals){
  // Do not compile a needless 2^131072 theorem.
  if(v.n>65536)break;
  if(v.n===1){lines.push("private theorem r1 : g12pow 1=2 := by rw [g12pow_eq]");continue;}
  lines.push(`private theorem r${v.n} : g12pow ${v.n}=${v.r} := by`,
   `  have h := powJoin r${v.n/2} r${v.n/2}`, `  exact h`);
 }
 for(const e of exps){
  let sum=0,r=1n,last;
  for(const v of vals)if(e&v.n){
   if(!sum){sum=v.n;r=v.r;last="r"+v.n;continue;}
   const name=`piece${e}_${sum+v.n}`;
   lines.push(`private theorem ${name} : g12pow ${sum+v.n}=${(r*v.r)%m} := by`,
    `  exact powJoin ${last} r${v.n}`);
   sum+=v.n;last=name;r=r*v.r%m;
  }
  A.equal(sum,e);
  lines.push(`theorem g12Power${e} : g12pow ${e}=${r} := ${last}`,"");
 }
 lines.push("end BB6.F321","");
 console.log(lines.join("\n"));
}
if(require.main===module)emit();
