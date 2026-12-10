import H452LeftPrimitivesFrame
namespace BB6.H452.Symbolic

private theorem pushOL_length (n : Nat) (L : SL) : L.length≤(spushOL n L).length := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ k =>
    cases L with
    | nil => simp [spushOL]
    | cons h T =>
      obtain ⟨tag,d,vs⟩ := h
      cases tag <;> simp [spushOL]

private theorem pushZL_nonempty (n : Nat) (L : SL) (H : L≠[]) :
    spushZL n L≠[] := by
  cases n with
  | zero => exact H
  | succ k =>
    cases k with
    | zero => exact spushZ1L_nonempty L H
    | succ k =>
      have N := spushZ1L_nonempty L H
      cases V : spushZ1L L with
      | nil => exact (N V).elim
      | cons h T =>
        obtain ⟨tag,d,vs⟩ := h
        cases tag <;> simp [spushZL,V]

private theorem pushZthenO (n d : Nat) (L U : SL) (H : 2≤L.length) :
    spushOL n (spushZL d (L++U))=spushOL n (spushZL d L)++U := by
  have N : L≠[] := by intro V; simp [V] at H
  rw [spushZL_append _ _ _ H,spushOL_append _ _ _ (pushZL_nonempty _ _ N)]

private theorem countPushFrame (d : Nat) (vs : List Nat) (L U : SL) (H : L≠[]) :
    sPushCountWL d vs (L++U) = (sPushCountWL d vs L).map (·++U) := by
  cases d with
  | zero => cases vs <;> rfl
  | succ d =>
    simp only [sPushCountWL,Option.map_some,Option.some.injEq]
    exact sPushWL_append _ _ _ _ H

private theorem countPushNonempty (d : Nat) (vs : List Nat) {L V : SL} (H : L≠[])
    (Q : sPushCountWL d vs L = some V) : V≠[] := by
  cases d with
  | zero =>
    cases vs with
    | nil => simpa [sPushCountWL] using (show some L = some V → V≠[] by intro E; cases E; exact H) Q
    | cons h t => simp [sPushCountWL] at Q
  | succ d =>
    simp only [sPushCountWL,Option.some.injEq] at Q
    subst V
    cases L with
    | nil => simp [sPushWL]
    | cons h T =>
      obtain ⟨tag,k,ws⟩ := h
      cases tag <;> simp [sPushWL]

theorem literalAR_addLeftContext (L U : SL) (R : SR) (H : 2≤L.length) :
    literal ⟨.mAR,L++U,R⟩ = (literal ⟨.mAR,L,R⟩).map (addLeftContext U) := by
  have N : L≠[] := by intro E; simp [E] at H
  cases R with
  | nil => simp [literal,addLeftContext,spushOL_append 1 L U N]
  | cons h R =>
    obtain ⟨tag,d,vs⟩ := h
    cases tag with
    | O => rfl
    | Z =>
      cases d <;> simp [literal,addLeftContext,spushOL_append 1 L U N]
    | W =>
      have P : 2≤(spushOL 1 L).length := Nat.le_trans H (pushOL_length 1 L)
      have V : spushOL 1 L≠[] := by intro E; simp [E] at P
      let S := spushZ1L (spushOL 1 L)
      have SN : S≠[] := spushZ1L_nonempty _ V
      simp only [literal,spushOL_append 1 L U N,spushZ1L_append _ U P]
      change (do
        let l ← sPushCountWL d vs (S++U)
        if d%2==0 then some (⟨.mBR,l,spushOR 1 R⟩ : SymConfig)
        else some ⟨.mAR,spushOL 1 l,R⟩) =
        (do
          let l ← sPushCountWL d vs S
          if d%2==0 then some (⟨.mBR,l,spushOR 1 R⟩ : SymConfig)
          else some ⟨.mAR,spushOL 1 l,R⟩).map (addLeftContext U)
      rw [countPushFrame _ _ _ _ SN]
      cases D : sPushCountWL d vs S with
      | none => rfl
      | some T =>
        have TN := countPushNonempty _ _ SN D
        simp only [Option.map_some,Option.bind_some]
        split <;> simp [addLeftContext,spushOL_append 1 T U TN, *]

theorem literalBR_addLeftContext (L U : SL) (R : SR) (H : 2≤L.length) :
    literal ⟨.mBR,L++U,R⟩ = (literal ⟨.mBR,L,R⟩).map (addLeftContext U) := by
  cases R with
  | nil => rfl
  | cons h T =>
    obtain ⟨tag,d,vs⟩ := h
    cases tag with
    | Z => rfl
    | W => simp [literal,Option.map_map,Function.comp_def,addLeftContext]
    | O =>
      cases T with
      | nil => simp [literal,addLeftContext,pushZthenO _ _ _ _ H]
      | cons h V =>
        obtain ⟨tag,w,ws⟩ := h
        cases tag with
        | O => rfl
        | Z =>
          cases w with
          | zero => simp [literal,addLeftContext,pushZthenO _ _ _ _ H]
          | succ w =>
            cases w <;> simp [literal,addLeftContext,pushZthenO _ _ _ _ H]
        | W =>
          cases L with
          | nil => simp at H
          | cons h L =>
            simpa only [literal,List.cons_append,Option.map_map,Function.comp_def,addLeftContext]
              using congrArg (fun l => (sTailWR w ws V).map (fun r =>
                (⟨.mFL,l,spushZ1R (spushOR 1 r)⟩ : SymConfig))) (pushZthenO 1 (d+1) (h::L) U H)

#print axioms literalAR_addLeftContext
#print axioms literalBR_addLeftContext
end BB6.H452.Symbolic
