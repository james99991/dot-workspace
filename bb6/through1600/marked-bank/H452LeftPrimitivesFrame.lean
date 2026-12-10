import H452SymbolicContextReplay
namespace BB6.H452.Symbolic

theorem spushOL_append (n : Nat) (L U : SL) (H : L≠[]) :
    spushOL n (L++U)=spushOL n L++U := by
  cases L with
  | nil => contradiction
  | cons h T =>
    obtain ⟨tag,k,vs⟩ := h
    cases n <;> cases tag <;> rfl

theorem sPushWL_append (n : Nat) (vs : List Nat) (L U : SL) (H : L≠[]) :
    sPushWL n vs (L++U)=sPushWL n vs L++U := by
  cases L with
  | nil => contradiction
  | cons h T =>
    obtain ⟨tag,k,ws⟩ := h
    cases tag <;> rfl

theorem spushZ1L_append (L U : SL) (H : 2≤L.length) :
    spushZ1L (L++U)=spushZ1L L++U := by
  cases L with
  | nil => simp at H
  | cons h T =>
    obtain ⟨tag,k,vs⟩ := h
    cases tag with
    | W => rfl
    | Z => rfl
    | O =>
      cases k with
      | zero => rfl
      | succ n =>
        cases n with
        | zero =>
          change sPushWL 0 [] (T++U)=sPushWL 0 [] T++U
          apply sPushWL_append
          intro E
          subst T
          simp at H
        | succ k => rfl

theorem spushZ1L_nonempty (L : SL) (H : L≠[]) : spushZ1L L≠[] := by
  cases L with
  | nil => contradiction
  | cons h T =>
    obtain ⟨tag,k,vs⟩ := h
    cases tag with
    | W => simp [spushZ1L]
    | Z => simp [spushZ1L]
    | O =>
      cases k with
      | zero => simp [spushZ1L]
      | succ n =>
        cases n with
        | zero =>
          cases T with
          | nil => simp [spushZ1L,sPushWL]
          | cons h T =>
            obtain ⟨tag,w,ws⟩ := h
            cases tag <;> simp [spushZ1L,sPushWL]
        | succ k => simp [spushZ1L]

theorem spushZL_append (n : Nat) (L U : SL) (H : 2≤L.length) :
    spushZL n (L++U)=spushZL n L++U := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact spushZ1L_append L U H
    | succ k =>
      simp only [spushZL,spushZ1L_append L U H]
      have N : spushZ1L L≠[] := spushZ1L_nonempty L (by intro E; simp [E] at H)
      cases V : spushZ1L L with
      | nil => exact (N V).elim
      | cons h T =>
        obtain ⟨tag,w,vs⟩ := h
        cases tag <;> rfl

theorem sTailOL_append (n : Nat) (L U : SL) :
    sTailOL n (L++U)=sTailOL n L++U := by cases n <;> rfl

theorem sTailZL_append (n : Nat) (L U : SL) :
    sTailZL n (L++U)=sTailZL n L++U := by cases n <;> rfl

theorem sTailWL_append (n : Nat) (vs : List Nat) (L U : SL) :
    sTailWL n vs (L++U)=(sTailWL n vs L).map (·++U) := by
  cases n with
  | zero => cases vs <;> rfl
  | succ n => rfl

#print axioms spushZL_append
#print axioms sTailWL_append
end BB6.H452.Symbolic
