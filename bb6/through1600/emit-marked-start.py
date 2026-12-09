"""Generate exact Lean obligations to apply the guarded marked theorem to a rooted donor."""
from pathlib import Path
import contextlib,runpy,sys,io
here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    data=runpy.run_path(str(here/'check-marked-start.py'))
assert all(data["checks"].values())
z,s1,s2,s3,s4,s5,s6=data["v"][1:8]
get=lambda k:data[k]
print("""import H452MarkedSuffixSpend
import H452Through2298FromE2
import H452RootedMark2298Lineage
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance

private def scanBudget (ok : Nat → Nat → Bool) (start : Nat) : List Nat → Bool
  | [] => true
  | w::R => ok start w && scanBudget ok (start+1) R

private theorem scanBudgetSound (ok : Nat → Nat → Bool) (start : Nat)
    (R : List Nat) (H : scanBudget ok start R = true) (i : Nat) (I : i<R.length) :
    ok (start+i) R[i]=true := by
  induction R generalizing start i with
  | nil => simp at I
  | cons w R ih =>
    have J : ok start w = true ∧ scanBudget ok (start+1) R = true :=
      by simpa only [scanBudget,Bool.and_eq_true] using H
    cases i with
    | zero => simpa only [Nat.add_zero,List.getElem_cons_zero] using J.1
    | succ i =>
      have E : start+(i+1)=start+1+i := by omega
      simp only [List.getElem_cons_succ,E]
      exact ih (start+1) J.2 i (by simp at I; omega)
""")
for k,val in {'J':get('j'),'X':get('x'),'Y':get('y'),'Z':z,'S1':s1,'S2':s2,'S3':s3,'S4':s4,'S5':s5,'S6':s6,'H':get('h'),'G':get('g'),'B':get('l'),'U':get('U'),'L':get('L'),'R':get('R')}.items():
    if isinstance(val,list):
        print(f'private def q{k} : List Nat := '+str(val))
    else:
        print(f'private def q{k} : Nat := {val}')
print("""
private def deep2298 (i t : Nat) : Bool :=
  decide (10≤i → 17*4^(i+3)+2≤44*4^(i+2)+2*t+2)
private def bottom2298 (i t : Nat) : Bool :=
  decide (i<11 → 7*4^(i+4)/2+67108868≤44*4^(i+2)+2*t+2)
private def older2298 (i t : Nat) : Bool :=
  decide (13*4^(qJ+16+i)+2≤44*4^(qJ+15+i)+2*t+2)

private theorem deep2298Checked : scanBudget deep2298 0 qR.reverse = true := by decide +kernel
private theorem bottom2298Checked : scanBudget bottom2298 0 qR.reverse = true := by decide +kernel
private theorem older2298Checked : scanBudget older2298 0 qL.reverse = true := by decide +kernel

private theorem deep2298Guard (i : Nat) (I : i<qR.reverse.length) (D : 10≤i) :
    h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*qR.reverse[i]+2) := by
  rw [show i+4=(i+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  have C := scanBudgetSound _ _ _ deep2298Checked i I
  simp only [Nat.zero_add,deep2298,decide_eq_true_eq] at C
  exact C D

private theorem bottom2298Guard (i : Nat) (I : i<qR.reverse.length) (D : i<11) :
    7*4^(i+4)/2+67108868≤44*4^(i+2)+2*qR.reverse[i]+2 := by
  have C := scanBudgetSound _ _ _ bottom2298Checked i I
  simp only [Nat.zero_add,bottom2298,decide_eq_true_eq] at C
  exact C D

private theorem older2298Guard (i : Nat) (I : i<qL.reverse.length) :
    h452QuarterCredit 13 (qJ+17+i) (44*4^(qJ+15+i)+2*qL.reverse[i]+2) := by
  rw [show qJ+17+i=(qJ+16+i)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)]
  have C := scanBudgetSound _ _ _ older2298Checked i I
  simpa only [Nat.zero_add,older2298,decide_eq_true_eq] using C

def h452Marked2298Start : Config :=
  let Q := 4^(qU.length+6); let N := 1024*Q
  ⟨.mEL,(.O,2)::(.W,1216*Q+2*qX-2)::(.Z,1)::
       passWidthStack (geoWidths 44 (qY::qZ::qS1::qS2::qS3::qS4::qS5::qS6::qU)) passBase,
       [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩

private theorem h452Marked2298TapeEq :
    h452Late2298O2P2Target.config = h452Marked2298Start := by decide +kernel

private theorem h452Marked2298Mark :
    3*(44*4^(qJ+14)+2*qH+2)+76250530=136*4^(qJ+14) := by
  have E : markRightWidth h452Late2298O2P2Target.config marked2298PhysicalCoordinate =
      44*4^(qJ+14)+2*qH+2 := by decide +kernel
  have M := h452RootedMark2298Exact
  rw [E] at M
  simpa only [qJ] using M

/-- The guarded marked repair now has an authentic blank-tape input. -/
theorem blankH452ThroughMarked2298 :
    H452LateFundedReturn h452Late2298O2P2Target.time qJ qG qB
      ((qY::qL).reverse.map (fun v => 2*v-1)) (qR.reverse.map (fun v => 2*v-1)) := by
  have H := blankH452Through2298FromE2
  rw [h452Marked2298TapeEq] at H
  exact bH452MarkedD2CompleteReturn qJ qX qY qZ qS1 qS2 qS3 qS4 qS5 qS6 qH qG qB qU qL qR
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h452Marked2298Mark (by decide +kernel) deep2298Guard bottom2298Guard older2298Guard
    (by decide +kernel) H

/-- A normalized scale-2300 donor is reached on the authentic run.
The clock and width witnesses here are existential, not values taken
from the independent counted proposal. -/
theorem blankH452HasScale2300Donor :
    ∃ (m h : Nat) (T : List (TokL × Nat)), h452Late2298O2P2Target.time<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
        [(.W,1),(.O,1),(.W,4^1150-1),(.O,1),(.W,9)]⟩ := by
  obtain ⟨m,h,T,Past,Reached,_⟩ := blankH452ThroughMarked2298
  exact ⟨m,h,T,Past,by simpa only [qJ,show (784:Nat)+366=1150 by decide] using Reached⟩

private def suffix2298 (d w : Nat) : Bool :=
  decide (1≤d ∧ d≤785 → (17+14*123296)*4^d+2≤w ∧ w%2=0)
private theorem suffix2298Checked :
    scanBudget suffix2298 0 (h452StoredPhysicalWidths h452Marked2298Start.L).reverse=true := by
  decide +kernel

/-- This authentic marked repair debits exactly seventeen quarter-units
at the 785 retained positive depths. Each of those actual output
widths individually funds 123,296 ordinary debit units of 14 quarters.
This does not say the rest of the tape permits even one such span. -/
theorem blankH452Marked2300RetainedFunds :
    ∃ (m h : Nat) (T : List (TokL × Nat)), h452Late2298O2P2Target.time<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
        [(.W,1),(.O,1),(.W,4^1150-1),(.O,1),(.W,9)]⟩ ∧
      DTwoSuffixSpent 17 785 (h452StoredPhysicalWidths h452Marked2298Start.L)
        (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)) ∧
      ∀ d : Nat, 1≤d → d≤785 → ∃ w,
        (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)).reverse[d]?=some w ∧
          14*123296*4^d+2≤w ∧ w%2=0 := by
  have H := blankH452Through2298FromE2
  rw [h452Marked2298TapeEq] at H
  obtain ⟨m,h,T,Past,Reached,F⟩ :=
    bH452MarkedD2CompleteSuffixTransport qJ qX qY qZ qS1 qS2 qS3 qS4 qS5 qS6 qH qG qB qU qL qR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h452Marked2298Mark (by decide +kernel) deep2298Guard bottom2298Guard older2298Guard
      (by decide +kernel) H
  have FF : DTwoSuffixSpent 17 785 (h452StoredPhysicalWidths h452Marked2298Start.L)
      (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)) := F
  refine ⟨m,h,T,Past,?_,FF,?_⟩
  · simpa only [qJ,show (784:Nat)+366=1150 by decide] using Reached
  · intro d D E
    obtain ⟨u,v,U,V,Spent⟩ := FF d D E
    obtain ⟨I,UI⟩ := List.getElem_of_getElem? U
    have B := scanBudgetSound _ _ _ suffix2298Checked d I
    simp only [Nat.zero_add,suffix2298,decide_eq_true_eq,UI] at B
    have L := B ⟨D,E⟩
    rw [Nat.pow_succ] at Spent
    have K : 17*(4^d*4)=68*4^d := by
      calc
        _ = (17*4)*4^d := by ac_rfl
        _ = _ := rfl
    rw [K] at Spent
    have Even : ((4:Nat)^d)%2=0 := by
      rw [show d=(d-1)+1 by omega,Nat.pow_succ]
      omega
    exact ⟨v,V,by have B0 := L.1; omega,by have B1 := L.2; omega⟩

#print axioms blankH452Marked2300RetainedFunds
#print axioms blankH452ThroughMarked2298
#print axioms blankH452HasScale2300Donor
end BB6.H452""")
