"use strict";
const cp=require("node:child_process");
const ls=["110010","1100111","1110010","11100111"], rs=["1001100","1001101","1011001","1011011","1011110"];
const alt=[];
const name=(l,r)=>"BB6.H452.OtherGate.L"+l+".R"+r;
console.log(`import H452DeepGate
import H452GateTileOrigin
import H452ShortRailSupport`);
for(const l of ls)for(const r of rs.filter(r=>r!=="1011001")){
 console.log("import H452OtherGate"+l+"R"+r);
 const a=cp.spawnSync("node",[__dirname+"/h452-other-gate-proof.cjs",l,r],{encoding:"utf8"});
 if(a.status)throw Error(a.stderr);
 alt.push(JSON.parse(a.stderr.trim()));
}
const emit=console.log;
emit(`
namespace BB6.H452.AllGateOrigin
open BB6.H452.Backward BB6.H452.DeepGate BB6.H452.ShortRail
open BB6.H452.GateRightPrefix BB6.H452.GateTileOrigin
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def otherCuts : List (Nat × Pat) := [${alt.flatMap(({id,R,leaves})=>leaves.map(([d,p,i])=>`(${d},${name(id,R)}.p${i})`)).join(",\n")}]

def OtherEarlier (s : Cfg) : Prop :=
  ∃ (d : Nat) (p : Pat) (u : Cfg), (d,p) ∈ otherCuts ∧ Reach u ∧ patternHolds p u ∧ walk d u=some s
`);
for(const [i,l] of ls.entries()){
 emit(`private theorem cut${i} {T : Int → Bool} (hr : Reach ⟨.C,T⟩) (right : L${l}.Allowed T)`);
 for(const [j,b] of [...l].entries())emit(`    (h${j} : T (${-j})=${b==="1"?"true":"false"})`);
 emit(`    : AtGateArm ⟨.C,T⟩ ∨ OtherEarlier ⟨.C,T⟩ := by
  simp only [L${l}.Allowed,List.mem_cons,List.mem_nil_iff,or_false,List.cons.injEq,and_true] at right
  rcases right with ${rs.map(()=>("⟨"+Array.from({length:7},(_,k)=>"r"+(k+1)).join(",")+"⟩")).join("|")}`);
 for(const r of rs){
  const row=alt.find(a=>a.id===l&&a.R===r);
  const ns=r==="1011001"?`BB6.H452.DeepGate.Origin.L${l}`:name(l,r);
  emit(`  · have H : patternHolds ${ns}.p0 ⟨.C,T⟩ := by
      refine ⟨rfl,?_⟩
      intro c hc
      simp only [${ns}.p0,List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with ${Array.from({length:l.length+7},()=>"rfl").join("|")} <;> assumption`);
  if(!row){
   let claim="Or.inl H";for(let j=0;j<i;j++)claim="Or.inr ("+claim+")";
   // AtGateArm uses this same left ordering.
   emit("    exact Or.inl ("+(i===ls.length-1? "Or.inr (Or.inr (Or.inr H))":claim)+")");continue;
  }
  emit(`    obtain ${row.leaves.map(()=> "⟨u,ru,p,w⟩").join("|")} := ${ns}.origins0 hr H`);
  for(const [d,_,k] of row.leaves)emit(`    ${row.leaves.length>1?"· ":""}exact Or.inr ⟨${d},${ns}.p${k},u,by decide,ru,p,w⟩`);
 }
}
emit(`
/-- Every halt has a reachable C origin in the W arm or a checked short list of
older C configurations in the other four arms, all on the same blank run. -/
theorem haltNeedsEarlier :
    (∃ s, Reach s ∧ step s = none) →
    ∃ T, Reach ⟨.C,T⟩ ∧ (AtGateArm ⟨.C,T⟩ ∨ OtherEarlier ⟨.C,T⟩) := by
  intro halt
  obtain ⟨T,hr,⟨left,right⟩|⟨left,right⟩⟩ := literal_halt_iff_reachable_deep_c.mp halt
  · obtain ⟨h0,h1,h2,h3,k,run,stop⟩ := left
    have h4 : T (-4) = true := run 0 (by omega)
    cases k with
    | zero => exact ⟨T,hr,cut0 hr right h0 h1 h2 h3 h4 stop⟩
    | succ k =>
      have h5 : T (-5) = true := run 1 (by omega)
      have h6 : T (-6) = true := run 2 (by omega)
      exact ⟨T,hr,cut1 hr right h0 h1 h2 h3 h4 h5 h6⟩
  · obtain ⟨h0,h1,h2,h3,h4,k,run,stop⟩ := left
    have h5 : T (-5) = true := run 0 (by omega)
    cases k with
    | zero => exact ⟨T,hr,cut2 hr right h0 h1 h2 h3 h4 h5 stop⟩
    | succ k =>
      have h6 : T (-6) = true := run 1 (by omega)
      have h7 : T (-7) = true := run 2 (by omega)
      exact ⟨T,hr,cut3 hr right h0 h1 h2 h3 h4 h5 h6 h7⟩
theorem haltNeedsEarlierC :
    (∃ s, Reach s ∧ step s = none) →
    ∃ T, Reach ⟨.C,T⟩ ∧
      ((∃ u, Reach u ∧ BB6.H452.ShortOriginTransport.CHeadSeven u ∧
        (∀ i ≥ 1, u.tape i=T (i+7)) ∧ walk 7 u=some ⟨.C,T⟩) ∨ OtherEarlier ⟨.C,T⟩) := by
  intro halt
  obtain ⟨T,hr,arm|O⟩ := haltNeedsEarlier halt
  · exact ⟨T,hr,Or.inl (gateFirstPeelSeven hr arm)⟩
  · exact ⟨T,hr,Or.inr O⟩
#print axioms haltNeedsEarlierC
#print axioms haltNeedsEarlier
end BB6.H452.AllGateOrigin`);
