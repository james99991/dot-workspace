"use strict";
const A=require("node:assert/strict");
const {climb,generate,at}=require("./f321-affine-branch.cjs");
const {exactParents}=require("./f321-moving-high.cjs");
const {fullStep}=require("./f321-backward-reset.cjs");
function build(){
 const rows=[];
 for(let j=0;j<64;j++){
  if(j%4===1||j%4===2)continue;
  const n=(842+336*j)%1024;
  let b=n+1024;while(b%3!==2)b+=1024;
  const t=climb([BigInt(b),3072n,BigInt(b),3072n],14);
  if(t)rows.push({j,n,b,t});
 }
 return rows;
}
function emit(){
 const lines=["import F321G12Equal","","set_option maxRecDepth 8192","set_option maxHeartbeats 2000000","","namespace BB6.F321","",
 `private theorem equalBand {n b : Nat} (big : b≤n)
    (m : n%1024=b%1024) (q : n%3=b%3) :
    ∃ k, n=3072*k+b := by
  have E : 1024 ∣ n-b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have F : 3 ∣ n-b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k,K⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 1024 3) E F
  exact ⟨k,by omega⟩

private theorem indexEval {j r : Nat} (h : j%64=r) :
    (842+336*j)%1024=(842+336*r)%1024 := by
  have E : 842+336*j=(842+336*r)+1024*(21*(j/64)) := by omega
  calc
    _ = ((842+336*r)+1024*(21*(j/64)))%1024 := congrArg (·%1024) E
    _ = _ := by
      rw [Nat.add_mod (842+336*r) (1024*(21*(j/64))) 1024,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
`];
 const rows=build(), seen=new Set();
 for(const {n,b,t} of rows){
  if(seen.has(n))continue;seen.add(n);
  lines.push(`private theorem noEqual${n} (j : Nat) : ¬ CounterReach (3072*j+${b}) (3072*j+${b}) := by`,...generate(t,2),"");
  lines.push(`private theorem noEqualClass${n} {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=${n}) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=${b}) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual${n} j`,"");
 }
 const rejected=new Set(rows.map(x=>x.j)),live=Array.from({length:64},(_,i)=>i).filter(i=>i%4!==1&&i%4!==2&&!rejected.has(i));
 const T=live.map(i=>`j%64=${i}`).join(" ∨ ");
 lines.push(`private theorem rejectTwoOldClasses {j n : Nat}
    (res : n%1024=(842+336*j)%1024) (hit : CounterReach n n) :
    j%4≠1 ∧ j%4≠2 := by
  have E : CounterReach (2*n+4) 1 := by
    apply CounterReach.next hit
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have C : n%64=(842+336*j)%64 := by
    have H := congrArg (·%64) res
    change (n%1024)%64=((842+336*j)%1024)%64 at H
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 64∣1024)] using H
  constructor
  · intro jOne
    have S : n%64=26 := by clear res E hit; omega
    exact phaseOne56NoReach (by clear res C hit; omega) E
  · intro jTwo
    have S : n%64=42 := by clear res E hit; omega
    exact phaseOne88NoReach (by clear res C hit; omega) E
`,"");
 lines.push(`theorem g12EqualAllowed64 {j n : Nat} (big : 4096≤n) (phase : n%3=2)
    (res : n%1024=(842+336*j)%1024) (reach : CounterReach n n) :
    ${T} := by
  apply Classical.byContradiction
  intro neg
  have forbid := rejectTwoOldClasses res reach
  have src : ${rows.map(x=>`j%64=${x.j}`).join(" ∨ ")} := by
    have B : j%64<64 := Nat.mod_lt _ (by decide)
    have E : j%4=(j%64)%4 := (Nat.mod_mod_of_dvd _ (by decide : 4∣64)).symm
    rw [E] at forbid
    clear res phase reach big E
    generalize j%64=r at B forbid neg ⊢
    omega
  rcases src with ${rows.map(()=>"r").join(" | ")}`);
 for(const {n} of rows){
  lines.push(`  · have R := indexEval r
    rw [R] at res
    exact noEqualClass${n} big phase res reach`);
 }
 lines.push("","#print axioms g12EqualAllowed64","end BB6.F321","");
 console.log(lines.join("\n"));
}
function audit(){
 let n=0,steps=0;
 function check(c,k){
  if(c.l)return;
  const v=at(c.x,k),p=[];
  if(c.H)p.push([...at(c.H.x,k),"H"]);
  if(c.F)p.push([...at(c.F.x,k),"F"]);
  A.deepEqual(exactParents(...v),p);
  for(const [a,d,z] of p){A.deepEqual(fullStep(a,d),[...v,z]);steps++;}
  if(c.H)check(c.H,k);if(c.F)check(c.F,k);
 }
 for(const v of build())for(const k of [...Array.from({length:24},(_,i)=>BigInt(i)),2n**192n,10n**400n]){
  n++;check(v.t,k);
 }
 console.log(JSON.stringify({classes:build().length,parameterSamples:n,guardedEdges:steps}));
}
if(require.main===module){
 if(process.argv.includes("--lean"))emit();
 else audit();
}
