import F368NestedOrigin
import F368PhasePairedCut

namespace BB6.F368.NestedOriginGuard
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.CompactProduct (CompactDFA)
open BB6.F368.PhasePairedCutCertificate (safe)
open BB6.F368.PhaseParser (Packet wire bankWire inputWord)
open BB6.F368.LateDoubleKClock (p pair)
open BB6.F368.EvenPackets (tag)
open BB6.F368.NestedOrigin (carrierLeft)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def active : List Nat := [3,25,22,156,173,152,1101,1111,1100]
private def reject : List Nat := [1,407,555,541,270,387]
private def leftWord : List Bool := p++tag++pair++p
private def ending : List Nat := [1,0,1,2,0]++bits leftWord
private def revWire (w : List Packet) : List Nat :=
  w.flatMap (fun f => bits (wire f).reverse)

private theorem activeStart : safe.read 0 [1,0]∈active := by decide
private theorem activeB : active.all
    (fun q => decide (safe.read q [1,0,1,0,1,0] ∈ active))=true := by decide
private theorem activeK : active.all
    (fun q => decide (safe.read q [1,0,1,1,1,0] ∈ active))=true := by decide
private theorem activeEnd : active.all
    (fun q => decide (safe.read q ending∈reject))=true := by decide
private theorem rejectStep : reject.all (fun q => decide (safe.next q 0∈reject))=true := by decide
private theorem rejectAccept : reject.all (fun q => !safe.accept q)=true := by decide

private theorem readAppend (d : CompactDFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem activeRead (w : List Packet) (q : Nat) (Q : q∈active) :
    safe.read q (revWire w) ∈ active := by
  induction w generalizing q with
  | nil => exact Q
  | cons f w ih =>
    rw [show revWire (f::w)=bits (wire f).reverse++revWire w from rfl,readAppend]
    apply ih
    cases f with
    | bank => exact of_decide_eq_true (List.all_eq_true.mp activeB _ Q)
    | tagged => exact of_decide_eq_true (List.all_eq_true.mp activeK _ Q)

private theorem reverseBank (w : List Packet) :
    bits (bankWire w).reverse=revWire w.reverse := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [show bankWire (f::w)=wire f++bankWire w from rfl,List.reverse_append,bits,
      List.map_append,←show bits (bankWire w).reverse=List.map bit (bankWire w).reverse from rfl,ih,
      List.reverse_cons]
    simp [revWire,List.flatMap_append,bits]

private theorem encodeEmptyCarrier (w : List Packet) :
    encode false leftWord (inputWord w)=([1,0]++revWire w.reverse)++ending := by
  unfold encode inputWord
  simp only [List.reverse_append, bits,List.map_append,List.append_assoc]
  have E := reverseBank w
  unfold bits at E
  rw [E]
  rfl

private theorem zerosReject (j q : Nat) (Q : q∈reject) :
    safe.accept (safe.read q (zeros j))=false := by
  induction j generalizing q with
  | zero =>
    change safe.accept q=false
    simpa using List.all_eq_true.mp rejectAccept q Q
  | succ j ih =>
    change safe.accept (safe.read (safe.next q 0) (zeros j))=false
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp rejectStep _ Q))

theorem emptyCarrierAbsent (w : List Packet) :
    ¬ BB6.F368.PhasePairedCut.Stable
      (a false (carrierLeft zeroSide) (pre (inputWord w) zeroSide)) := by
  change ¬ BB6.F368.PhasePairedCut.Stable
    (a false (pre leftWord zeroSide) (pre (inputWord w) zeroSide))
  refine BB6.F368.PhasePairedCut.liftFrame false leftWord (inputWord w) ?_ ?_ ?_
  · exact Or.inr ⟨p++tag++pair++[true,false],rfl⟩
  · refine Or.inr ⟨p++bankWire w++[false],?_⟩
    simp [inputWord,pair,List.append_assoc]
  · intro j
    rw [encodeEmptyCarrier,readAppend,readAppend,readAppend]
    have Q := activeRead w.reverse _ activeStart
    exact zerosReject j _ (of_decide_eq_true (List.all_eq_true.mp activeEnd _ Q))

private def initialOld : List Nat := [1,407]
private def allOld : List Nat := [1,407,555,394,541,386,563,266,270,389,387]
private def failOld : List Nat := [1,394,266,389,407,563,387,270,555,541]
private theorem startOld : active.all (fun q => decide (safe.read q ending∈initialOld))=true := by decide
private theorem initialSubset : initialOld.all (fun q => decide (q∈allOld))=true := by decide
private theorem allStep (b : Bool) :
    allOld.all (fun q => decide (safe.next q (bit b)∈allOld))=true := by cases b <;> decide
private theorem badFour (a b c : Bool) (H : [a,b,c,true]≠[false,true,false,true]) :
    allOld.all (fun q => decide (safe.read q (bits [a,b,c,true])∈failOld))=true := by
  cases a <;> cases b <;> cases c <;> first | exact False.elim (H rfl) | decide
private theorem badThree (a b : Bool) :
    initialOld.all (fun q => decide (safe.read q (bits [a,b,true])∈failOld))=true := by
  cases a <;> cases b <;> decide
private theorem badOne : initialOld.all
    (fun q => decide (safe.read q [1]∈failOld))=true := by decide
private theorem badTwo : initialOld.all
    (fun q => decide (safe.read q [1,1]∈failOld))=true := by decide
private theorem failZero : failOld.all (fun q => decide (safe.next q 0∈failOld))=true := by decide
private theorem failAccept : failOld.all (fun q => !safe.accept q)=true := by decide

private theorem allRead (w : List Bool) (q : Nat) (Q : q∈allOld) :
    safe.read q (bits w)∈allOld := by
  induction w generalizing q with
  | nil => exact Q
  | cons b w ih =>
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp (allStep b) _ Q))

private theorem failPadding (n q : Nat) (Q : q∈failOld) :
    safe.accept (safe.read q (zeros n))=false := by
  induction n generalizing q with
  | zero =>
    change safe.accept q=false
    simpa using List.all_eq_true.mp failAccept q Q
  | succ n ih =>
    change safe.accept (safe.read (safe.next q 0) (zeros n))=false
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp failZero _ Q))

private theorem allowedOld (old : List Bool) (C : Canonical old) (q : Nat) (Q : q∈initialOld)
    (n : Nat) (T : safe.accept (safe.read (safe.read q (bits old)) (zeros n))=true) :
    old=pair ∨ ∃ u : List Bool, old=u++[false,true,false,true] := by
  rcases C with E|⟨stem,E⟩
  · subst old
    have H := failPadding n q (List.all_eq_true.mp (show initialOld.all (fun t => decide (t∈failOld))=true by decide) q Q |> of_decide_eq_true)
    exact False.elim (Bool.noConfusion (H.symm.trans T))
  · subst old
    have E : stem=stem.reverse.reverse := (List.reverse_reverse _).symm
    rw [E] at T ⊢
    revert T
    cases L : stem.reverse with
    | nil =>
      intro T
      have H := failPadding n _ (of_decide_eq_true (List.all_eq_true.mp badOne q Q))
      exact False.elim (Bool.noConfusion (H.symm.trans T))
    | cons a xs =>
      cases xs with
      | nil =>
        intro T
        cases a
        · exact Or.inl rfl
        · have H := failPadding n _ (of_decide_eq_true (List.all_eq_true.mp badTwo q Q))
          exact False.elim (Bool.noConfusion (H.symm.trans T))
      | cons b ys =>
        cases ys with
        | nil =>
          intro T
          have H := failPadding n _ (of_decide_eq_true (List.all_eq_true.mp (badThree b a) q Q))
          exact False.elim (Bool.noConfusion (H.symm.trans T))
        | cons c rest =>
          intro T
          have F : (a::b::c::rest).reverse++[true]=rest.reverse++[c,b,a,true] := by
            simp [List.reverse_cons,List.append_assoc]
          rw [F] at T ⊢
          by_cases H : [c,b,a,true]=[false,true,false,true]
          · exact Or.inr ⟨rest.reverse,by rw [H]⟩
          · have U := allRead rest.reverse q (of_decide_eq_true (List.all_eq_true.mp initialSubset q Q))
            have G := failPadding n _ (of_decide_eq_true (List.all_eq_true.mp (badFour c b a H) _ U))
            simp only [bits,List.map_append] at T
            rw [←show bits rest.reverse=List.map bit rest.reverse from rfl,readAppend] at T
            exact False.elim (Bool.noConfusion (G.symm.trans T))

private theorem encodeOld (w : List Packet) (old : List Bool) :
    encode false (leftWord++old) (inputWord w)=((([1,0]++revWire w.reverse)++ending)++bits old) := by
  unfold encode inputWord
  simp only [List.reverse_append, bits,List.map_append,List.append_assoc]
  have E := reverseBank w
  unfold bits at E
  rw [E]
  rfl

theorem carrierOldSuffix (w : List Packet) (old : List Bool) (C : Canonical old)
    (S : BB6.F368.PhasePairedCut.Stable
      (a false (carrierLeft (pre old zeroSide)) (pre (inputWord w) zeroSide))) :
    old=pair ∨ ∃ u : List Bool, old=u++[false,true,false,true] := by
  have E : carrierLeft (pre old zeroSide)=pre (leftWord++old) zeroSide := by
    simp only [carrierLeft,leftWord,preAppend]
  have CL : Canonical (leftWord++old) := by
    rcases C with rfl|⟨stem,rfl⟩
    · exact Or.inr ⟨p++tag++pair++[true,false],rfl⟩
    · exact Or.inr ⟨leftWord++stem,by simp [List.append_assoc]⟩
  have CR : Canonical (inputWord w) := by
    refine Or.inr ⟨p++bankWire w++[false],?_⟩
    simp [inputWord,pair,List.append_assoc]
  classical
  by_cases H : old=pair ∨ ∃ u : List Bool, old=u++[false,true,false,true]
  · exact H
  · rw [E] at S
    refine False.elim (BB6.F368.PhasePairedCut.liftFrame false _ _ CL CR ?_ S)
    intro j
    rw [encodeOld,readAppend,readAppend,readAppend,readAppend]
    have U := activeRead w.reverse _ activeStart
    have Q := of_decide_eq_true (List.all_eq_true.mp startOld _ U)
    cases T : safe.accept (safe.read (safe.read (safe.read (safe.read 0 [1,0]) (revWire w.reverse)) ending) (bits old) |> fun q=>safe.read q (zeros j))
    · rfl
    · exact False.elim (H (allowedOld old C _ Q j T))

#print axioms carrierOldSuffix
#print axioms emptyCarrierAbsent
end BB6.F368.NestedOriginGuard
