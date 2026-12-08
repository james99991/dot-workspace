section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
/-- Re-express a geometric stack against a smaller per-depth reserve by
    carrying the difference in its free nonnegative slacks. -/
def dTwoSlackShift (a : Nat) : List Nat → List Nat
  | [] => []
  | v::T => (v+a*4^T.length)::dTwoSlackShift a T

@[simp] theorem dTwoSlackShift_length (a : Nat) (T : List Nat) :
    (dTwoSlackShift a T).length=T.length := by
  induction T <;> simp [dTwoSlackShift, *]

theorem dTwoSlackShift_geo (a b : Nat) (T : List Nat) :
    geoWidths b (dTwoSlackShift a T)=geoWidths (b+2*a) T := by
  induction T with
  | nil => rfl
  | cons v T ih =>
    simp only [dTwoSlackShift,geoWidths,dTwoSlackShift_length,ih,List.cons.injEq,and_true]
    rw [Nat.add_mul,Nat.mul_assoc]
    omega

private theorem dTwoOrdinaryPow (n k : Nat) : 4^(n+k)=4^k*4^n := by
  rw [Nat.pow_add,Nat.mul_comm]

/-- Compose both guarded arcs with the ordinary slack coordinate.
    This is one exact macro return, for an arbitrary stack depth,
    not a closure or blank-tape nonhalting theorem. -/
theorem dTwoOrdinaryCompact {n : Nat}
    (x y z u v t a b c g l s0 t0 : Nat) (U A : List Nat)
    (HK : y::z::u::v::t::a::b::c::U=(A++[s0,t0]).reverse++[g,l])
    (HR : let Q := 4^(U.length+6); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤224*Q+(x+1)+1434)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 76 (y::z::u::v::t::a::b::c::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let Q := 4^(U.length+6); let N := 1024*Q
    let X := 224*Q+(x+1)+1433-(122*N-767210)/6-N+1-64*Q
    MacroAt (n+(29988*N+84*(U.length+10)+137250930))
      ⟨.mEL,(.O,2)::(.W,1179136*Q+4824758)::(.Z,1)::
        passWidthStack ((2*X+1)::geoWidths 20 (y::z::u::v::t::a::b::c::U)) passBase,
        [(.W,1),(.O,1),(.W,4*N-1),(.O,1),(.W,9)]⟩ := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let T := u::v::t::a::b::c::U
  let zs := dTwoSlackShift 30 T
  let zz := z+30*4^T.length
  let yy := y+30*4^(z::T).length
  let hx := 480*Q+x-1
  have HQ : 0<Q := Nat.pow_pos (by decide)
  have TZ : yy::zz::zs=dTwoSlackShift 30 (y::z::T) := by rfl
  have PL : (zz::zs).length=U.length+7 := by
    simp only [zs,dTwoSlackShift_length,T,List.length_cons]
    done
  have P : arcPow (zz::zs)=4*Q := by
    unfold arcPow
    rw [PL,show U.length+7=U.length+6+1 by omega,dTwoOrdinaryPow] <;>
      rw [show (4:Nat)^1=4 by decide]
  have P' : 4*arcPow (v::t::a::b::c::U)=Q := by
    unfold arcPow
    simp only [List.length_cons]
    change 4*4^(U.length+1+1+1+1+1)=4^(U.length+6)
    rw [Nat.pow_succ _ (U.length+1+1+1+1+1),Nat.mul_comm]
  have P'' : 4^(y::z::T).length=16*Q := by
    simp only [T,List.length_cons]
    rw [show U.length+1+1+1+1+1+1+1+1=U.length+6+2 by omega,dTwoOrdinaryPow] <;>
      rw [show (4:Nat)^2=16 by decide]
  have AR : arcPow (A++[s0,t0])=Q := by
    have L := congrArg List.length HK
    simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at L
    unfold arcPow Q
    rw [show (A++[s0,t0]).length=U.length+6 by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega]
  have first := dTwoToDFourGeometric (n:=n) hx yy zz zs (by
    rw [P,TZ,dTwoSlackShift_geo,show 16+2*30=76 by decide]
    rw [show 64*(4*Q)+2*hx=1216*Q+2*x-2 by dsimp [hx]; omega]
    rw [show 256*(4*Q)=N by dsimp [N]; omega]
    exact H)
  rw [P,PL,TZ,dTwoSlackShift_geo,show 0+2*30=60 by decide] at first
  have K := dFourDeepOrdinaryToD2 28 x y z u v t a b c g l s0 t0 U A
      (by decide) HK (by
        dsimp only
        rw [AR]
        exact HR) (by
        change MacroAt _ ⟨.mEL,(.O,2)::(.W,256*arcPow (v::t::a::b::c::U)+
          2*(28*4^(y::z::T).length+x))::(.Z,1):: passWidthStack (geoWidths 60 (y::z::T)) passBase,
          [(.W,1),(.O,1),(.W,8192*arcPow (v::t::a::b::c::U)-27),(.O,1),(.W,97),(.O,1),
            (.W,65536*arcPow (v::t::a::b::c::U)-31),(.O,1),(.W,129)]⟩
        rw [P'',
          show 256*arcPow (v::t::a::b::c::U)+2*(28*(16*Q)+x)=2*hx+2 by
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
  rw [show (16*(28-12)-32:Nat)=224 by decide,show (2*(28-18):Nat)=20 by decide,
    show 4096*Q=4*(1024*Q) by omega] at K
  exact K

#print axioms dTwoOrdinaryCompact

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

/-- Input/output wrappers using stored widths (one less than physical W counts). -/
def dTwoLogical (N head : Nat) (R : List Nat) : Config :=
  ⟨.mEL,(.O,2)::(.W,head)::(.Z,1)::passWidthStack R passBase,
    [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩

/-- One compact step needs only the chronological vector of slacks.
    The internal reverse decomposition is inferred from its length. -/
theorem dTwoOrdinaryVector {n : Nat}
    (x : Nat) (S : List Nat) (d : 8≤S.length)
    (HR : let Q := 4^(S.length-2); let N := 1024*Q
      64*Q+(122*N-767210)/6+N≤224*Q+(x+1)+1434)
    (H : let Q := 4^(S.length-2)
      MacroAt n (dTwoLogical (1024*Q) (1216*Q+2*x-2) (geoWidths 76 S))) :
    let Q := 4^(S.length-2); let N := 1024*Q
    let X := 224*Q+(x+1)+1433-(122*N-767210)/6-N+1-64*Q
    MacroAt (n+(29988*N+84*(S.length+2)+137250930))
      (dTwoLogical (4*N) (1179136*Q+4824758) ((2*X+1)::geoWidths 20 S)) := by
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
  exact dTwoOrdinaryCompact x y z u v t a b c g l s0 t0 U A hJ HR H

/-- Encode a vector of physical even widths with the exact f=28
    threshold at each nonterminal coordinate. -/
def dTwoVectorGuard : List Nat → Prop
  | [] => True
  | w::T => (76*4^T.length+2≤w ∧ w%2=0) ∧ dTwoVectorGuard T

def dTwoVectorSlacks : List Nat → List Nat
  | [] => []
  | w::T => (w-(76*4^T.length+2))/2 :: dTwoVectorSlacks T

@[simp] theorem dTwoVectorSlacks_length (T : List Nat) :
    (dTwoVectorSlacks T).length=T.length := by
  induction T <;> simp [dTwoVectorSlacks, *]

/-- Number of cells subtracted from each inherited width on an ordinary return. -/
def dTwoVectorSpent : List Nat → List Nat
  | [] => []
  | w::T => (w-56*4^T.length-1)::dTwoVectorSpent T

theorem dTwoVectorGuardExact (T : List Nat) (h : dTwoVectorGuard T) :
    geoWidths 76 (dTwoVectorSlacks T)=T.map (fun v => v-1) ∧
    geoWidths 20 (dTwoVectorSlacks T)=dTwoVectorSpent T := by
  induction T with
  | nil => exact ⟨rfl,rfl⟩
  | cons w T ih =>
    obtain ⟨⟨hw,he⟩,ht⟩ := h
    obtain ⟨p,q⟩ := ih ht
    have H : 76*4^T.length % 2=0 := by omega
    constructor
    · simp only [dTwoVectorSlacks,dTwoVectorSlacks_length,geoWidths,List.map_cons,p,
        List.cons.injEq,and_true]
      omega
    · simp only [dTwoVectorSlacks,dTwoVectorSlacks_length,geoWidths,dTwoVectorSpent,q,
        List.cons.injEq,and_true]
      omega

#print axioms dTwoOrdinaryVector
#print axioms dTwoVectorGuardExact
end
section
set_option maxHeartbeats 1500000

private theorem dTwoFourPowMod3 (k : Nat) : (4^k:Nat)%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

def dTwoHeadCharge (Q : Nat) : Nat := 256*Q+(132992*Q-775823)/3

theorem dTwoHeadSlackExact (Q w : Nat) (hq : 4096≤Q) (hm : Q%3=1)
    (hw : w%2=1) (pay : dTwoHeadCharge Q≤w) :
    let N := 1024*Q
    let x := (w+1-1216*Q)/2
    let X := 224*Q+(x+1)+1433-(122*N-767210)/6-N+1-64*Q
    (1216*Q+2*x-2=w-1) ∧
    (64*Q+(122*N-767210)/6+N≤224*Q+(x+1)+1434) ∧
    (2*X+1=w+1-dTwoHeadCharge Q) := by
  dsimp only
  unfold dTwoHeadCharge at pay ⊢
  omega

/-- Single ordinary return directly in physical width coordinates.
    Local reserves are hypotheses, not claimed to be invariant. -/
theorem dTwoOrdinaryWidths {n : Nat}
    (w : Nat) (R : List Nat) (h : 8≤R.length)
    (G : dTwoVectorGuard R) (odd : w%2=1)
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
  obtain ⟨eqin,eqout⟩ := dTwoVectorGuardExact R G
  let S := dTwoVectorSlacks R
  let x := (w+1-1216*Q)/2
  obtain ⟨head,charge,retired⟩ := dTwoHeadSlackExact Q w HQ (dTwoFourPowMod3 _) odd pay
  have K := dTwoOrdinaryVector (n:=n) x S (by simpa [S] using h) (by
    simpa only [S,dTwoVectorSlacks_length] using charge) (by
    simp only [S,dTwoVectorSlacks_length]
    rw [head,eqin]
    exact H)
  dsimp only at K
  simp only [S,dTwoVectorSlacks_length] at K
  change 2*(224*4^(R.length-2)+(x+1)+1433-
      (122*(1024*4^(R.length-2))-767210)/6-1024*4^(R.length-2)+1-
      64*4^(R.length-2))+1=w+1-dTwoHeadCharge Q at retired
  rw [retired,eqout] at K
  exact K

#print axioms dTwoHeadSlackExact
#print axioms dTwoOrdinaryWidths
end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def dTwoDebitVector : List Nat → List Nat
  | [] => []
  | v::T => (v-56*4^T.length)::dTwoDebitVector T

theorem dTwoDebitVectorStored (T : List Nat) :
    (dTwoDebitVector T).map (fun v => v-1)=dTwoVectorSpent T := by
  induction T <;> simp [dTwoDebitVector,dTwoVectorSpent, *]

def dTwoCheckVector : List Nat → Bool
  | [] => true
  | v::T => decide (76*4^T.length+2≤v ∧ v%2=0) && dTwoCheckVector T

theorem dTwoCheckVectorSound (T : List Nat) (h : dTwoCheckVector T=true) :
    dTwoVectorGuard T := by
  induction T with
  | nil => trivial
  | cons v T ih =>
    simp only [dTwoCheckVector,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2⟩

/-- Arithmetic data at an ordinary donor. The terminal W2 is implicit,
    and the nonterminal inherited widths are in physical units. -/
structure DTwoArithmetic where
  time : Nat
  head : Nat
  tailWidths : List Nat
  deriving DecidableEq

def DTwoArithmetic.q (p : DTwoArithmetic) : Nat := 4^(p.tailWidths.length-2)
def DTwoArithmetic.N (p : DTwoArithmetic) : Nat := 1024*p.q
def DTwoArithmetic.config (p : DTwoArithmetic) : Config :=
  dTwoLogical p.N (p.head-1) (p.tailWidths.map (fun v => v-1))

def DTwoArithmetic.check (p : DTwoArithmetic) : Bool :=
  decide (8≤p.tailWidths.length ∧ p.head%2=1 ∧ dTwoHeadCharge p.q≤p.head) &&
    dTwoCheckVector p.tailWidths

def DTwoArithmetic.next (p : DTwoArithmetic) : DTwoArithmetic :=
  ⟨p.time+(29988*p.N+84*(p.tailWidths.length+2)+137250930),
    1179136*p.q+4824759,
    (p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths⟩

theorem DTwoArithmetic.next_sound (p : DTwoArithmetic) (hc : p.check=true)
    (H : MacroAt p.time p.config) : MacroAt p.next.time p.next.config := by
  simp only [DTwoArithmetic.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨depth,odd,pay⟩,vec⟩ := hc
  have K := dTwoOrdinaryWidths p.head p.tailWidths depth
    (dTwoCheckVectorSound _ vec) odd pay H
  have L (T : List Nat) : (dTwoDebitVector T).length=T.length := by
    induction T <;> simp [dTwoDebitVector, *]
  have scale : p.next.N=4*p.N := by
    unfold DTwoArithmetic.N DTwoArithmetic.q DTwoArithmetic.next
    simp only [List.length_cons,L]
    rw [show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,Nat.pow_succ]
    ac_rfl
  change MacroAt p.next.time (dTwoLogical p.next.N
    (1179136*p.q+4824759-1)
    (((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).map (fun v => v-1)))
  rw [scale]
  simp only [List.map_cons,dTwoDebitVectorStored]
  rw [show 1179136*p.q+4824759-1=1179136*p.q+4824758 by omega,
    show p.head+2-dTwoHeadCharge p.q-1=p.head+1-dTwoHeadCharge p.q by omega]
  exact K

/-- Executable certificate condition: fail at the first unmet guard
    rather than truncating width arithmetic into a false result. -/
def dTwoCheckedOrdinaryRun : Nat → DTwoArithmetic → Option DTwoArithmetic
  | 0,p => some p
  | k+1,p => if p.check then dTwoCheckedOrdinaryRun k p.next else none

theorem dTwoCheckedOrdinaryRun_sound (k : Nat) (p r : DTwoArithmetic)
    (cert : dTwoCheckedOrdinaryRun k p=some r) (H : MacroAt p.time p.config) :
    MacroAt r.time r.config := by
  induction k generalizing p with
  | zero =>
    have e : p=r := Option.some.inj cert
    exact e ▸ H
  | succ k ih =>
    cases hc : p.check
    · simp [dTwoCheckedOrdinaryRun,hc] at cert
    · simp [dTwoCheckedOrdinaryRun,hc] at cert
      exact ih p.next cert (p.next_sound hc H)

#print axioms dTwoCheckedOrdinaryRun_sound
end
