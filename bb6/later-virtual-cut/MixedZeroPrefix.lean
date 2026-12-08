import UnifiedMixedSuffix5
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem o2PrefixSweep (k p q : Nat) (P : List Nat) :
    clockSweep k (P++[p,q]) =
      sweepOlderPrefix k P++[p-k*4^P.length,q+4*(k*4^P.length)] := by
  induction P generalizing k with
  | nil => simp [clockSweep,sweepOlderPrefix]
  | cons a P ih =>
    have E : clockSweep k ((a::P)++[p,q])=(a-k)::clockSweep (4*k) (P++[p,q]) := by
      cases P <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show k*(4^P.length*4)=(4*k)*4^P.length by ac_rfl]

def h452O2Prefix : Nat → List Nat → List Nat → List Nat
  | _,[],P => P
  | a,b::B,P => h452O2Prefix b B ((2*a+3)::sweepOlderPrefix 6 P)

theorem h452O2PrefixLength (a : Nat) (B P : List Nat) :
    (h452O2Prefix a B P).length=B.length+P.length := by
  have K (s : Nat) (V : List Nat) : (sweepOlderPrefix s V).length=V.length := by
    induction V generalizing s with
    | nil => rfl
    | cons h V ih => simp only [sweepOlderPrefix,List.length_cons,ih]
  induction B generalizing a P with
  | nil => simp [h452O2Prefix]
  | cons b B ih =>
    rw [h452O2Prefix,ih]
    simp only [List.length_cons,K]
    omega

theorem h452O2PrefixIndependent (a : Nat) (B P : List Nat) (p q : Nat) :
    ∃ p' q', (postPeelO2Result a B (P++[p,q])).1=h452O2Prefix a B P++[p',q'] := by
  induction B generalizing a P p q with
  | nil => exact ⟨p,q,rfl⟩
  | cons b B ih =>
    change ∃ p' q', (postPeelO2Result b B ((2*a+3)::clockSweep 6 (P++[p,q]))).1 =
      h452O2Prefix b B ((2*a+3)::sweepOlderPrefix 6 P)++[p',q']
    rw [o2PrefixSweep]
    simpa only [List.cons_append] using ih b ((2*a+3)::sweepOlderPrefix 6 P) (p-6*4^P.length) (q+4*(6*4^P.length))

theorem h452O2PrefixBudgetMono {s k : Nat} (P : List Nat) (K : k≤s)
    (H : dTwoFloorDepositBudget s P) : dTwoFloorDepositBudget k P := by
  induction P generalizing s k with
  | nil => trivial
  | cons a P ih =>
    obtain ⟨O,Y,H⟩ := H
    exact ⟨O,by omega,ih (by omega) H⟩

/-- Strengthening only the old prefix is sufficient. The two
terminal rails are raised only in the arithmetic comparison. -/
theorem h452PostPeelBandPrefixSpare (r u v w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo (r+2) (u::v::U)) :
    let S := dTwoPostPeelSlots (U++[w])
    dTwoFloorDepositBudget r (h452O2Prefix ((v-5)/2) S [u]) := by
  let S := dTwoPostPeelSlots (U++[w])
  let p := (r+2)*4^((u::v::U).length+1)+1
  have Ppar : p%2=1 := by
    dsimp [p]
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega
  have C := dTwoPostPeelBandSpare r u v p 1 w U B Ppar (by dsimp [p]; omega) (by decide)
  obtain ⟨p',q',E⟩ := h452O2PrefixIndependent ((v-5)/2) S [u] (p-10) 41
  change ClockBudget r (postPeelO2Result ((v-5)/2) S ([u]++[p-10,41])).1 at C
  rw [E] at C
  exact ((dTwoFloorBudgetPrefix r _ [p',q'] (by simp)).1 C).1

#print axioms h452PostPeelBandPrefixSpare
end BB6.H452
