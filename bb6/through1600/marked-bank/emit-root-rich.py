"""Generate kernel checks of all three width ranges on H452's authentic marked repair."""
from pathlib import Path
import subprocess,sys
src=Path(sys.argv[1]);proposal=Path(sys.argv[2])
text=subprocess.check_output([sys.executable,str(src/'emit-marked-start.py'),str(proposal/'ordinary2.jsonl')],text=True)
text=text.split('/-- The guarded marked repair now has an authentic blank-tape input.')[0]
assert 'private theorem h452Marked2298Mark' in text
with_residual='--with-residual' in sys.argv
print(('import H452MarkedOrdinaryResidual\n' if with_residual else 'import H452MarkedFullOrdinary\n')+text)
payload='''
private def rawOld2298 : List Nat := (qY::qL).reverse.map (fun v => 2*v-1)
private def rawNew2298 : List Nat := qR.reverse.map (fun v => 2*v-1)
private def protected2298 : List Nat := h452MarkedYoungWidths qJ qG qB rawNew2298

private def frontOK (i : Nat) : Bool :=
  decide (14*146*4^(qJ+17+i)+2≤h452LateBankPhysical qJ qX qY rawOld2298 i)
private def expoOK (i : Nat) : Bool :=
  decide (14*146*4^(qJ+2+i)+2≤h452LateExposedPhysicalFloor qJ rawNew2298 rawOld2298 i)
private def backOK (d v : Nat) : Bool :=
  decide (1≤d → d≤qJ+1 → (17+14*146)*4^d+2≤v)

private theorem frontReady : (List.range 347).all frontOK=true := by decide +kernel
private theorem expoReady : (List.range 15).all expoOK=true := by decide +kernel
private theorem backReady : scanBudget backOK 0 protected2298.reverse=true := by decide +kernel

/-- The actual donor after the marked repair can take exactly 146 weak
ordinary returns before the next weak guard fails. This is a finite
statement on the authentic machine, not a halting verdict. -/
theorem blankH452MarkedThrough2592 :
    ∃ (p r : DTwoArithmetic), h452Late2298O2P2Target.time<p.time ∧
      MacroAt p.time p.config ∧ p.tailWidths.length=1147 ∧
      dTwoCheckedOrdinaryRunWeak 146 p=some r ∧ MacroAt r.time r.config ∧
      r.N=4^1296 ∧ r.checkWeak=false ∧
      r.tailWidths.reverse[1146]?=some (4^1147-MarkedBankArithmetic.h452MarkedPenultFixedDebit) ∧
      10^784≤r.time := by
  have H := blankH452Through2298FromE2
  rw [h452Marked2298TapeEq] at H
  obtain ⟨m,h,T,Past,Reached,F,Head,e,u,v,w,V,W,Y,_,_,_,_,_,WL,RL,_,Readout,Deep,Shallow,Expo,Lower⟩ :=
    bH452MarkedD2CompleteRichReturn qJ qX qY qZ qS1 qS2 qS3 qS4 qS5 qS6 qH qG qB qU qL qR
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h452Marked2298Mark (by decide +kernel) deep2298Guard bottom2298Guard older2298Guard
      (by decide +kernel) H
  obtain ⟨p0,Time0,At0,Len0,_,_,Shape⟩ :=
    h452MarkedReadoutArithmetic qJ m h T Y W u v w (by decide) WL RL Readout Reached
  let Tape := (.O,2)::(.W,2*h)::T
  have Len : (h452StoredPhysicalWidths Tape).length=qJ+365 := by
    change (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T)).length=qJ+365
    rw [Shape]
    simp only [List.length_append,List.length_cons,List.length_nil,Len0]
  have Prot : DTwoSuffixSpent 17 (qJ+1) protected2298 (h452StoredPhysicalWidths Tape) := by
    change DTwoSuffixSpent 17 (qJ+1) protected2298 (h452StoredPhysicalWidths ((.O,2)::(.W,2*h)::T))
    rw [h452LateDonorPhysicalTape Y W u v w h T Readout]
    exact h452MarkedYoungReadoutSpend qJ qG qB u v w h rawNew2298 Y W (by decide) WL (by omega) Shallow Deep
  have Bk (d v : Nat) (D : 1≤d) (E : d≤qJ+1) (V0 : protected2298.reverse[d]?=some v) :
      (17+14*146)*4^d+2≤v := by
    obtain ⟨I,UI⟩ := List.getElem_of_getElem? V0
    have B := scanBudgetSound _ _ _ backReady d I
    simp only [Nat.zero_add,backOK,decide_eq_true_eq,UI] at B
    exact B D E
  have Fr (i : Nat) (I : i<347) : 14*146*4^(qJ+17+i)+2≤h452LateBankPhysical qJ qX qY rawOld2298 i := by
    have B := List.all_eq_true.mp frontReady i (List.mem_range.mpr I)
    simpa only [frontOK,decide_eq_true_eq] using B
  have Ex (i : Nat) (I : i<15) : 14*146*4^(qJ+2+i)+2≤h452LateExposedPhysicalFloor qJ rawNew2298 rawOld2298 i := by
    have B := List.all_eq_true.mp expoReady i (List.mem_range.mpr I)
    simpa only [expoOK,decide_eq_true_eq] using B
  have Funds := h452RichDonorAllFunds qJ qX qY rawNew2298 rawOld2298 V protected2298 Tape Len F Expo Lower Prot Bk Ex Fr
  have Cap : (h452StoredPhysicalWidths Tape)[1]?=some (h452MarkedPenultWidth qJ) := by
    have R := F 346 (by decide)
    exact R
  obtain ⟨p,r,Time,A,LP,PN,WP,Run,B,N,Fail⟩ :=
    h452RichDonorOrdinary146 qJ m h T Y W u v w (by decide) WL RL Readout Head Funds Cap Reached
  have P0 : p.N=4^1150 := PN
  have N0 : r.N=4^1296 := N
  have L0 : p.tailWidths.length=1147 := LP
  have C := (h452WeakOrdinaryClosedClock 146 p r (by omega) Run).2.2
  rw [P0,N0] at C
  have K : 3*10^784+29988*4^1150≤29988*4^1296 := by decide +kernel
  have G : 3*10^784≤3*r.time := by omega
  have Resid := h452MarkedBankResidual146 qJ (by decide) p r LP WP Run
  exact ⟨p,r,Time.symm ▸ Past,A,L0,Run,B,N0,Fail,Resid,Nat.le_of_mul_le_mul_left G (by decide)⟩

#print axioms blankH452MarkedThrough2592
end BB6.H452
'''
if not with_residual:
    payload='\n'.join(line for line in payload.split('\n') if not line.startswith(('      r.tailWidths.reverse[1146]', '  have Resid :=')))
    payload=payload.replace('Fail,Resid,Nat','Fail,Nat')
print(payload)
