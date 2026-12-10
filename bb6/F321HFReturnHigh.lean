import F321HFOneSwitchReset
namespace BB6.F321
set_option maxHeartbeats 1500000

/-- Exact guarded family for a High block, one Far, and four more
Highs. This is a prepared counter path, not a blank-run assertion. -/
theorem oneFarFourHighPrepared (a h b : Nat)
    (H : 1≤h) (N : 144≤4*2^h)
    (B : 97*b=31*(4*2^h)+182)
    (E : a+h+6=b+4*2^h) :
    ∃ k, run (h+1+4) (a,1) = some (k+1,k) := by
  let X := 4*2^h
  have B' : 97*b=31*X+182 := B
  have E' : a+h+6=b+X := E
  have Xn : 144≤X := N
  have Last : highBlockGood a 1 (h-1) := by
    have V : X=8*2^(h-1) := by
      change 4*2^h=_
      have W : (2:Nat)^h=2^(h-1)*2 := by
        calc
          _ = 2^((h-1)+1) := by congr 1; omega
          _ = _ := Nat.pow_succ _ _
      rw [W]
      change 4*(2^(h-1)*2) = (4*2)*2^(h-1)
      ac_rfl
    unfold highBlockGood
    omega
  have HH : ∀ j<h, highBlockGood a 1 j := fun j J =>
    oneSwitchHighFromLast a 1 (h-1) j (by omega) Last
  obtain ⟨HC,HR⟩ := highGuardBlock h a 1 HH
  change X-3≤a+1+h at HC
  change run h (a,1) = some (a+1+h-(X-3),X-3) at HR
  have R : a+1+h-(X-3)=b-2 := by omega
  rw [R] at HR
  have D : 3*b≤X := by omega
  have WF : 3*(b-2)+1≤X-3 := by omega
  have So : step (b-2) (X-3) = some (4*b-2,X-3*b+3) := by
    have T := hfLegalNext (b-2) (X-3) .far WF
    have M : hfNext (b-2) (X-3) .far = (4*b-2,X-3*b+3) := by
      apply Prod.ext <;> simp [hfNext] <;> omega
    simpa [M] using T
  have HG : ∀ j<4, highBlockGood (4*b-2) (X-3*b+3) j := by
    intro j J
    have L : j≤3 := by omega
    apply oneSwitchHighFromLast _ _ 3 j L
    change 2*(X-3*b+3+3)*8≤(4*b-2)+(X-3*b+3)+3+4
    omega
  obtain ⟨RC,RR⟩ := highGuardBlock 4 (4*b-2) (X-3*b+3) HG
  let k := (X-3*b+6)*16-3
  have K : (X-3*b+3+3)*2^4-3=k := by rfl
  change (X-3*b+3+3)*2^4-3≤4*b-2+(X-3*b+3)+4 at RC
  change run 4 (4*b-2,X-3*b+3)=some (4*b-2+(X-3*b+3)+4-((X-3*b+3+3)*2^4-3),
      (X-3*b+3+3)*2^4-3) at RR
  rw [K] at RR RC
  have C : 4*b-2+(X-3*b+3)+4-k=k+1 := by dsimp [k] at *; omega
  refine ⟨k,?_⟩
  rw [show h+1+4=h+(1+4) by omega,run_add_exact,HR]
  change run (1+4) (b-2,X-3)=_
  rw [run_add_exact]
  have One : run 1 (b-2,X-3)=some (4*b-2,X-3*b+3) := by
    simp [run,So]
  rw [One]
  change run 4 (4*b-2,X-3*b+3)=_
  rw [RR,C]

theorem oneFarFourHighEqualFamily (k : Nat) :
    let h := 48*k+12
    let X := 4*2^h
    let b := (31*X+182)/97
    let a := b+X-h-6
    step ((a-4)/2) ((a-4)/2) = some (a,1) ∧
      ∃ D, run (h+1+4) (a,1) = some (D+1,D) := by
  dsimp only
  let h := 48*k+12
  let X := 4*2^h
  let b := (31*X+182)/97
  let a := b+X-h-6
  change step ((a-4)/2) ((a-4)/2)=some (a,1) ∧ ∃ D, run (h+1+4) (a,1)=some (D+1,D)
  have J : 12≤h := by dsimp [h]; omega
  have P : 4096≤(2:Nat)^h := Nat.pow_le_pow_right (n:=2) (by decide) J
  have Xn : 16384≤X := by dsimp [X]; omega
  have M : 2^h%97=22 := by
    dsimp [h]
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod]
    rw [show (2:Nat)^48%97=1 by decide, Nat.one_pow]
  have MX : X%97=88 := by dsimp [X]; omega
  have MB : (31*X+182)%97=0 := by omega
  have B : 97*b=31*X+182 := by
    have R := Nat.mod_add_div (31*X+182) 97
    dsimp [b]
    omega
  have P2 : (2:Nat)^h%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have Xl : h+1≤X := by
    have V := oneSwitchPowIndex h
    dsimp [X]
    omega
  have E : a+h+6=b+X := by
    dsimp [a]
    omega
  have Em : a%2=0 := by
    have V : h%2=0 := by dsimp [h]; omega
    have W : X%2=0 := by dsimp [X]; omega
    omega
  have Ea : 4≤a := by omega
  refine ⟨?_,?_⟩
  · have R : ¬(a-4)/2+2≤(a-4)/2 := by omega
    have V : 2*((a-4)/2)+4=a := by omega
    simp [step,R,V]
  · exact oneFarFourHighPrepared a h b (by omega) (by omega) B E

#print axioms oneFarFourHighPrepared
#print axioms oneFarFourHighEqualFamily
end BB6.F321
