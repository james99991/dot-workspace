import H452LeftPrimitivesFrame
namespace BB6.H452.Symbolic

private theorem shoveZ (n d : Nat) (L U : SL) (H : L≠[]) :
    spushOL n (sTailZL d (L++U))=spushOL n (sTailZL d L)++U := by
  rw [sTailZL_append,spushOL_append]
  cases d <;> simp [sTailZL,H]

private theorem shoveO (n d : Nat) (L U : SL) (H : 2≤L.length) :
    spushOL n (spushZ1L (sTailOL d (L++U)))=spushOL n (spushZ1L (sTailOL d L))++U := by
  have K : 2≤(sTailOL d L).length := by cases d <;> simp [sTailOL] <;> omega
  have N : sTailOL d L≠[] := by intro V; simp [V] at K
  rw [sTailOL_append,spushZ1L_append _ _ K,spushOL_append _ _ _ (spushZ1L_nonempty _ N)]

theorem literalEL_addLeftContext (L U : SL) (R : SR) (H : 3≤L.length) :
    literal ⟨.mEL,L++U,R⟩ = (literal ⟨.mEL,L,R⟩).map (addLeftContext U) := by
  cases L with
  | nil => simp at H
  | cons h T =>
    obtain ⟨tag,d,vs⟩ := h
    have H2 : 2≤T.length := by simpa using H
    have N : T≠[] := by intro V; simp [V] at H2
    cases tag with
    | W => rfl
    | Z =>
      cases d with
      | zero => rfl
      | succ d =>
        simp only [List.cons_append,literal,Option.map_some,addLeftContext]
        rw [shoveZ _ _ _ _ N]
    | O =>
      cases d with
      | zero =>
        cases T with
        | nil => simp at H2
        | cons h V =>
          obtain ⟨tag,w,ws⟩ := h
          have NV : V≠[] := by intro J; simp [J] at H2
          cases tag with
          | O => rfl
          | W => rfl
          | Z =>
            cases w with
            | zero => rfl
            | succ w =>
              simp only [List.cons_append,literal,Option.map_some,addLeftContext]
              rw [shoveZ _ _ _ _ NV]
      | succ d =>
        simp only [List.cons_append,literal,Option.map_some,addLeftContext]
        rw [shoveO _ _ _ _ H2]

private theorem shoveW (n d : Nat) (vs : List Nat) (L U : SL) (H : L≠[]) :
    ((sTailWL d vs (L++U)).map (spushOL n)) =
      ((sTailWL d vs L).map (fun l => spushOL n l ++ U)) := by
  cases d with
  | zero =>
    cases vs with
    | nil =>
      simp only [sTailWL,Option.map_some,Option.some.injEq]
      exact spushOL_append _ _ _ H
    | cons h t => rfl
  | succ k =>
    simp only [sTailWL,Option.map_some,Option.some.injEq]
    exact spushOL_append n ((.W,k,vs)::L) U (by simp)

theorem literalCL_addLeftContext (L U : SL) (R : SR) (H : 3≤L.length) :
    literal ⟨.mCL,L++U,R⟩ = (literal ⟨.mCL,L,R⟩).map (addLeftContext U) := by
  cases L with
  | nil => simp at H
  | cons h T =>
    obtain ⟨tag,d,vs⟩ := h
    have H2 : 2≤T.length := by simpa using H
    have N : T≠[] := by intro V; simp [V] at H2
    cases tag with
    | Z =>
      simp only [List.cons_append,literal,Option.map_some,addLeftContext]
      rw [shoveZ _ _ _ _ N]
    | W =>
      simp only [List.cons_append,literal,Option.map_map,Function.comp_def,addLeftContext]
      have J := congrArg (Option.map (fun l => (⟨.mAR,l,R⟩ : SymConfig))) (shoveW 3 d vs T U N)
      simpa only [Option.map_map,Function.comp_def] using J
    | O =>
      cases d with
      | zero => rfl
      | succ d =>
        cases d with
        | zero => rfl
        | succ d =>
          cases d with
          | zero =>
            cases T with
            | nil => simp at H2
            | cons h V =>
              obtain ⟨tag,w,ws⟩ := h
              have NV : V≠[] := by intro J; simp [J] at H2
              cases tag with
              | O => rfl
              | W => rfl
              | Z =>
                cases w with
                | zero => rfl
                | succ w =>
                  simp only [List.cons_append,literal,Option.map_some,addLeftContext]
                  rw [shoveZ _ _ _ _ NV]
          | succ d =>
            simp only [List.cons_append,literal,Option.map_some,addLeftContext]
            rw [shoveO _ _ _ _ H2]

theorem literalFL_addLeftContext (L U : SL) (R : SR) (H : 3≤L.length) :
    literal ⟨.mFL,L++U,R⟩ = (literal ⟨.mFL,L,R⟩).map (addLeftContext U) := by
  cases L with
  | nil => simp at H
  | cons h T =>
    obtain ⟨tag,d,vs⟩ := h
    have H2 : 2≤T.length := by simpa using H
    cases tag with
    | Z => rfl
    | W => rfl
    | O =>
      by_cases P : (d%2 == 1)=true
      · simp only [List.cons_append,literal,P,ite_true,Option.map_some,addLeftContext]
      · have P' : (d%2 == 1)=false := Bool.eq_false_iff.mpr P
        cases T with
        | nil => simp at H2
        | cons h V =>
          obtain ⟨tag,w,ws⟩ := h
          have NV : V≠[] := by intro J; simp [J] at H2
          cases tag with
          | O => simp only [List.cons_append,literal,P',Bool.false_eq_true,ite_false,Option.map_none]
          | Z =>
            simp only [List.cons_append,literal,P',Bool.false_eq_true,ite_false,Option.map_some,addLeftContext]
            rw [shoveZ _ _ _ _ NV]
          | W =>
            simp only [List.cons_append,literal,P',Bool.false_eq_true,ite_false,Option.map_map,Function.comp_def,addLeftContext]
            have J := congrArg (Option.map (fun l =>
              (⟨.mBR,l,spushOR 1 (sPushPairsR (d/2) R)⟩ : SymConfig))) (shoveW 3 w ws V U NV)
            simpa only [Option.map_map,Function.comp_def] using J

#print axioms literalFL_addLeftContext
#print axioms literalEL_addLeftContext
#print axioms literalCL_addLeftContext
end BB6.H452.Symbolic
