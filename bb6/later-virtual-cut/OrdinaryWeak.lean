import SixthOrdinaryWeak
import SeventhRechargeWeak
namespace BB6.H452
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem dFourDeepOrdinaryToD2Weak {n : Nat}
    (f x y z u v t a b c g l s0 t0 : Nat) (U A : List Nat)
    (hf : 18≤f) (Ud : 1≤U.length)
    (HK : y::z::u::v::t::a::b::c::U=(A++[s0,t0]).reverse++[g,l])
    (HR : let Q := arcPow (A++[s0,t0]); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤(16*(f-12)-32)*Q+(x+1)+1434)
    (h : MacroAt n ⟨.mEL,(.O,2)::
      (.W,256*arcPow (v::t::a::b::c::U)+2*(f*4^(y::z::u::v::t::a::b::c::U).length+x))::(.Z,1)::
      passWidthStack (geoWidths (4+2*f) (y::z::u::v::t::a::b::c::U)) passBase,
      [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
        (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩) :
    let Q := arcPow (A++[s0,t0])
    let N := 1024*Q
    let m := 16*(f-12)-32
    let p0 := m*Q+(x+1)+1433-(122*N-767210)/6-N
    let X := p0+1-64*Q
    MacroAt (n+(29538*N+60*U.length+137247092))
      ⟨.mEL,(.O,2)::(.W,1179136*Q+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths (2*(f-18)) ((t0::s0::A.reverse)++[g,l])) passBase,
      [(.W,1),(.O,1),(.W,4096*Q-1),(.O,1),(.W,9)]⟩ := by
  let Q := arcPow (A++[s0,t0])
  let N := 1024*Q
  let P := 4^(U.length+1)
  have L := congrArg List.length HK
  simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at L
  have LR : (A++[s0,t0]).length=U.length+6 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have QP : Q=1024*P := by
    change 4^(A++[s0,t0]).length=1024*4^(U.length+1)
    rw [LR,show U.length+6=U.length+1+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide]
    exact Nat.mul_comm _ _
  have NQ : 1048576*P=N := by dsimp only [N]; rw [QP,←Nat.mul_assoc]
  have Slack : ∀ (V : List Nat), dTwoP6SlackFrom 0 V := by
    intro V
    induction V with
    | nil => trivial
    | cons h V ih => exact ⟨Nat.zero_le _,ih⟩
  have B : 88≤2*(16*(f-8)-24+0) := by omega
  have F := dFourClosedPasses17DeepLowWeak f x y z u v t a b c U (by omega) Ud
    (by intro V g l E; exact p6PrefixBudgetMono _ _ _ B (dTwoP6LowBudget _ 0 V (Slack V))) h
  have R := phase7Restart_stackWeak (f-12) (x+1) g l s0 t0 A (by omega)
  change phase7Restart (f-12) (x+1) g l s0 t0 A =
      ⟨.mBR,passWidthStack
        ([65536*Q+2783241,245760*Q-881249,28672*Q-34801,9216*Q-317,256*Q-25]++
          geoWidths (2*(f-12)) (((x+1)::(A++[s0,t0]).reverse)++[g,l])) passBase,[(.O,0)]⟩ at R
  have HL : ((x+1)::(A++[s0,t0]).reverse)++[g,l] =
      (x+1)::y::z::u::v::t::a::b::c::U := by
    simpa only [List.cons_append] using congrArg (fun J => (x+1)::J) HK.symm
  rw [HL,QP,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at R
  have E : phase7Restart (f-12) (x+1) g l s0 t0 A =
      ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
          geoWidths (2*f-24) ((x+1)::y::z::u::v::t::a::b::c::U)) passBase,[(.O,0)]⟩ := by
    simpa only [p7SealRightEndSpent,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      show 2*(f-12)=2*f-24 by omega] using R
  change MacroAt (n+(8712*(1048576*P)+42*U.length+50400904))
      ⟨.mBR,passWidthStack ((p7SealRightEndSpent P).reverse++
          geoWidths (2*f-24) ((x+1)::y::z::u::v::t::a::b::c::U)) passBase,[(.O,0)]⟩ at F
  rw [←E,NQ] at F
  have K := bP7RestartGeoToD2Weak (f-12) (x+1) g l s0 t0 A (by omega) HR (p7RestartScaleMod s0 t0 A) F
  have Tm : (n+(8712*N+42*U.length+50400904))+(20826*N+18*(A++[s0,t0]).length+86846080)=
      n+(29538*N+60*U.length+137247092) := by rw [LR]; omega
  change MacroAt ((n+(8712*N+42*U.length+50400904))+(20826*N+18*(A++[s0,t0]).length+86846080)) _ at K
  rw [Tm,show 2*(f-12-6)=2*(f-18) by omega] at K
  exact K


#print axioms dFourDeepOrdinaryToD2Weak
section
private theorem dTwoOrdinaryPow (n k : Nat) : 4^(n+k)=4^k*4^n := by
  rw [Nat.pow_add,Nat.mul_comm]

/-- Compose both guarded arcs with the ordinary slack coordinate.
    This is one exact macro return, for an arbitrary stack depth,
    not a closure or blank-tape nonhalting theorem. -/
theorem dTwoOrdinaryCompactWeak {n : Nat}
    (x y z u v t a b c g l s0 t0 : Nat) (U A : List Nat) (Ud : 1≤U.length)
    (HK : y::z::u::v::t::a::b::c::U=(A++[s0,t0]).reverse++[g,l])
    (HR : let Q := 4^(U.length+6); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤224*Q+(x+1)+1434)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 56 (y::z::u::v::t::a::b::c::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let Q := 4^(U.length+6); let N := 1024*Q
    let X := 224*Q+(x+1)+1433-(122*N-767210)/6-N+1-64*Q
    MacroAt (n+(29988*N+84*(U.length+10)+137250930))
      ⟨.mEL,(.O,2)::(.W,1179136*Q+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths 0 (y::z::u::v::t::a::b::c::U)) passBase,
        [(.W,1),(.O,1),(.W,4*N-1),(.O,1),(.W,9)]⟩ := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let T := u::v::t::a::b::c::U
  let zs := dTwoSlackShift 20 T
  let zz := z+20*4^T.length
  let yy := y+20*4^(z::T).length
  let hx := 480*Q+x-1
  have HQ : 0<Q := Nat.pow_pos (by decide)
  have TZ : yy::zz::zs=dTwoSlackShift 20 (y::z::T) := by rfl
  have PL : (zz::zs).length=U.length+7 := by
    simp only [zs,dTwoSlackShift_length,T,List.length_cons]
    done
  have P : arcPow (zz::zs)=4*Q := by
    unfold arcPow
    rw [PL,show U.length+7=U.length+6+1 by omega,dTwoOrdinaryPow]
  have P' : 4*arcPow (v::t::a::b::c::U)=Q := by
    unfold arcPow
    simp only [List.length_cons]
    change 4*4^(U.length+1+1+1+1+1)=4^(U.length+6)
    rw [Nat.pow_succ _ (U.length+1+1+1+1+1),Nat.mul_comm]
  have P'' : 4^(y::z::T).length=16*Q := by
    simp only [T,List.length_cons]
    rw [show U.length+1+1+1+1+1+1+1+1=U.length+6+2 by omega,dTwoOrdinaryPow]
  have AR : arcPow (A++[s0,t0])=Q := by
    have L := congrArg List.length HK
    simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at L
    unfold arcPow Q
    rw [show (A++[s0,t0]).length=U.length+6 by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega]
  have first := dTwoToDFourGeometric (n:=n) hx yy zz zs (by
    rw [P,TZ,dTwoSlackShift_geo,show 16+2*20=56 by decide]
    rw [show 64*(4*Q)+2*hx=1216*Q+2*x-2 by dsimp [hx]; omega]
    rw [show 256*(4*Q)=N by dsimp [N]; omega]
    exact H)
  rw [P,PL,TZ,dTwoSlackShift_geo,show 0+2*20=40 by decide] at first
  have K := dFourDeepOrdinaryToD2Weak 18 (160*Q+x) y z u v t a b c g l s0 t0 U A
      (by decide) Ud HK (by
        dsimp only
        rw [AR]
        dsimp only at HR
        omega) (by
        change MacroAt _ ⟨.mEL,(.O,2)::(.W,256*arcPow (v::t::a::b::c::U)+
          2*(18*4^(y::z::T).length+(160*Q+x)))::(.Z,1):: passWidthStack (geoWidths 40 (y::z::T)) passBase,
          [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
            (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩
        rw [P'',
          show 256*arcPow (v::t::a::b::c::U)+2*(18*(16*Q)+(160*Q+x))=2*hx+2 by
            dsimp [hx]; omega,
          show 8192*arcPow (v::t::a::b::c::U)=512*(4*Q) by omega,
          show 65536*arcPow (v::t::a::b::c::U)=4096*(4*Q) by omega]
        exact first)
  have HT : (t0::s0::A.reverse)++[g,l]=y::z::u::v::t::a::b::c::U := by
    simpa [List.reverse_append] using HK.symm
  dsimp only at K
  rw [AR,HT] at K
  change MacroAt (n+(115200*(4*Q)+24*(U.length+7)+4510)+
      (29538*(1024*Q)+60*U.length+137247092)) _ at K
  rw [show n+(115200*(4*Q)+24*(U.length+7)+4510)+
      (29538*(1024*Q)+60*U.length+137247092)=
      n+(29988*(1024*Q)+84*(U.length+10)+137250930) by omega] at K
  rw [show (16*(18-12)-32:Nat)=64 by decide,show (2*(18-18):Nat)=0 by decide,
    show 4096*Q=4*(1024*Q) by omega] at K
  rw [show 64*Q+(160*Q+x+1)=224*Q+(x+1) by omega] at K
  exact K

#print axioms dTwoOrdinaryCompactWeak

end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem dTwoSplitLastTwo (T : List Nat) (h : 2≤T.length) :
    ∃ (g l : Nat) (J : List Nat), T=J++[g,l] := by
  let J := T.take (T.length-2)
  let K := T.drop (T.length-2)
  have e : J++K=T := List.take_append_drop _ _
  have lk : K.length=2 := by simp only [K,List.length_drop]; omega
  revert e lk
  generalize K=R
  intro e lk
  cases R with
  | nil => simp at lk
  | cons g S =>
    cases S with
    | nil => simp at lk
    | cons l S =>
      have hz : S.length=0 := by simp only [List.length_cons] at lk; omega
      rw [List.length_eq_zero_iff.mp hz] at e
      exact ⟨g,l,J,e.symm⟩

/-- One compact step needs only the chronological vector of slacks.
    The internal reverse decomposition is inferred from its length. -/
theorem dTwoOrdinaryVectorWeak {n : Nat}
    (x : Nat) (S : List Nat) (d : 9≤S.length)
    (HR : let Q := 4^(S.length-2); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤224*Q+(x+1)+1434)
    (H : let Q := 4^(S.length-2)
      MacroAt n (dTwoLogical (1024*Q) (1216*Q+2*x-2) (geoWidths 56 S))) :
    let Q := 4^(S.length-2); let N := 1024*Q
    let X := 224*Q+(x+1)+1433-(122*N-767210)/6-N+1-64*Q
    MacroAt (n+(29988*N+84*(S.length+2)+137250930))
      (dTwoLogical (4*N) (1179136*Q+4824758) ((2*X+1)::geoWidths 0 S)) := by
  obtain ⟨g,l,J,hJ⟩ := dTwoSplitLastTwo S (by omega)
  have Hlen : 2≤J.reverse.length := by
    simp only [hJ,List.length_append,List.length_cons,List.length_nil] at d
    simpa only [List.length_reverse] using (show 2≤J.length by omega)
  obtain ⟨s0,t0,A,hA⟩ := dTwoSplitLastTwo J.reverse Hlen
  have E : J=(A++[s0,t0]).reverse := by rw [←hA,List.reverse_reverse]
  rw [E] at hJ
  rcases S with _ | ⟨y,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨z,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨u,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨v,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨t,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨a,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨b,S⟩ <;> try (simp at d; done)
  rcases S with _ | ⟨c,U⟩ <;> try (simp at d; done)
  have L₁ : (y::z::u::v::t::a::b::c::U).length-2=U.length+6 := by simp <;> omega
  have L₂ : (y::z::u::v::t::a::b::c::U).length+2=U.length+10 := by simp <;> omega
  dsimp only at HR H ⊢
  rw [L₁] at HR H ⊢
  rw [L₂]
  exact dTwoOrdinaryCompactWeak x y z u v t a b c g l s0 t0 U A (by simp at d; omega) hJ HR H

/-- Encode a vector of physical even widths with the exact f=28
    threshold at each nonterminal coordinate. -/
def dTwoVectorGuardWeak : List Nat → Prop
  | [] => True
  | w::T => (56*4^T.length+2≤w ∧ w%2=0) ∧ dTwoVectorGuardWeak T

def dTwoVectorSlacksWeak : List Nat → List Nat
  | [] => []
  | w::T => (w-(56*4^T.length+2))/2 :: dTwoVectorSlacksWeak T

@[simp] theorem dTwoVectorSlacks_lengthWeak (T : List Nat) :
    (dTwoVectorSlacksWeak T).length=T.length := by
  induction T <;> simp [dTwoVectorSlacksWeak, *]

/-- Number of cells subtracted from each inherited width on an ordinary return. -/
theorem dTwoVectorGuardExactWeak (T : List Nat) (h : dTwoVectorGuardWeak T) :
    geoWidths 56 (dTwoVectorSlacksWeak T)=T.map (fun v => v-1) ∧
    geoWidths 0 (dTwoVectorSlacksWeak T)=dTwoVectorSpent T := by
  induction T with
  | nil => exact ⟨rfl,rfl⟩
  | cons w T ih =>
    obtain ⟨⟨hw,he⟩,ht⟩ := h
    obtain ⟨p,q⟩ := ih ht
    have H : 56*4^T.length % 2=0 := by omega
    constructor
    · simp only [dTwoVectorSlacksWeak,dTwoVectorSlacks_lengthWeak,geoWidths,List.map_cons,p,
        List.cons.injEq,and_true]
      omega
    · simp only [dTwoVectorSlacksWeak,dTwoVectorSlacks_lengthWeak,geoWidths,dTwoVectorSpent,q,
        List.cons.injEq,and_true]
      omega

#print axioms dTwoOrdinaryVectorWeak
#print axioms dTwoVectorGuardExactWeak
end
section
set_option maxHeartbeats 1500000

private theorem dTwoFourPowMod3 (k : Nat) : (4^k:Nat)%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- Single ordinary return directly in physical width coordinates.
    Local reserves are hypotheses, not claimed to be invariant. -/
theorem dTwoOrdinaryWidthsWeak {n : Nat}
    (w : Nat) (R : List Nat) (h : 9≤R.length)
    (G : dTwoVectorGuardWeak R) (odd : w%2=1)
    (pay : dTwoHeadCharge (4^(R.length-2))≤w)
    (H : MacroAt n (dTwoLogical (1024*4^(R.length-2)) (w-1) (R.map (fun v => v-1)))) :
    let Q := 4^(R.length-2); let N := 1024*Q
    MacroAt (n+(29988*N+84*(R.length+2)+137250930))
      (dTwoLogical (4*N) (1179136*Q+4824758)
        ((w+1-dTwoHeadCharge Q)::dTwoVectorSpent R)) := by
  let Q : Nat := 4^(R.length-2)
  have HQ : 4096≤Q := by
    change 4^6≤4^(R.length-2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨eqin,eqout⟩ := dTwoVectorGuardExactWeak R G
  let S := dTwoVectorSlacksWeak R
  let x := (w+1-1216*Q)/2
  obtain ⟨head,charge,retired⟩ := dTwoHeadSlackExact Q w HQ (dTwoFourPowMod3 _) odd pay
  have K := dTwoOrdinaryVectorWeak (n:=n) x S (by simpa [S] using h) (by
    simpa only [S,dTwoVectorSlacks_lengthWeak] using charge) (by
    simp only [S,dTwoVectorSlacks_lengthWeak]
    rw [head,eqin]
    exact H)
  dsimp only at K
  simp only [S,dTwoVectorSlacks_lengthWeak] at K
  change 2*(224*4^(R.length-2)+(x+1)+1433-
      (122*(1024*4^(R.length-2))-767210)/6-1024*4^(R.length-2)+1-
      64*4^(R.length-2))+1=w+1-dTwoHeadCharge Q at retired
  rw [retired,eqout] at K
  exact K

#print axioms dTwoOrdinaryWidthsWeak
end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

end

end BB6.H452
