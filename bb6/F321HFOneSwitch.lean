import F321HFResetRay
namespace BB6.F321
set_option maxHeartbeats 1500000

/-- At the gate of a High block followed by a Far block, the two
closed counters force the exact Mersenne divisibility equation.
No hypothesis about authentic reset ancestry is made. -/
theorem oneSwitchGateMultiple (a d h m : Nat)
    (H : ∀ j<h, highBlockGood a d j)
    (F : ∀ j<m, farBlockGood (a+d+h-((d+3)*2^h-3)) ((d+3)*2^h-3) j)
    (G : ∃ k, run (h+m) (a,d) = some (k+1,k)) :
    (2^(2*m+1)-1)*(a+d+h-((d+3)*2^h-3)+2) = (d+3)*2^h+6*m := by
  let N := (d+3)*2^h
  let D := N-3
  let b := a+d+h-D
  let U := a+d+h+4
  let q := 2*4^m
  have P₁ : 1≤(2:Nat)^h := Nat.pow_pos (by decide)
  have P₂ : 1≤(4:Nat)^m := Nat.pow_pos (by decide)
  have N₃ : 3≤N := by
    have V := Nat.mul_le_mul_left (d+3) P₁
    simp only [Nat.mul_one] at V
    dsimp [N]
    omega
  obtain ⟨HB,HR⟩ := highGuardBlock h a d H
  change D≤a+d+h at HB
  change run h (a,d)=some (b,D) at HR
  obtain ⟨FB,FR⟩ := farGuardBlock m b D F
  let E := (b+2)*4^m-2
  change E≤b+D+6*m at FB
  change run m (b,D)=some (E,b+D+6*m-E) at FR
  obtain ⟨k,K⟩ := G
  have J : run (h+m) (a,d)=some (E,b+D+6*m-E) := by
    rw [run_add_exact, HR]
    exact FR
  have I := Option.some.inj (J.symm.trans K)
  have I₁ := congrArg Prod.fst I
  have I₂ := congrArg Prod.snd I
  change E=k+1 at I₁
  change b+D+6*m-E=k at I₂
  have EN : 2≤(b+2)*4^m := by
    have Z := Nat.mul_le_mul_left (b+2) P₂
    simp only [Nat.mul_one] at Z
    omega
  have EI : (b+2)*4^m=E+2 := by dsimp [E]; omega
  have HN : b+2+N=U+1 := by dsimp [b,D,U] at *; omega
  have T : q*(b+2)=U+6*m+1 := by
    have Z : q*(b+2)=2*((b+2)*4^m) := by dsimp [q]; ac_rfl
    rw [Z,EI]
    dsimp [U]
    dsimp [b] at I₂
    omega
  have Qp : 1≤q := by dsimp [q]; omega
  have QQ : 2^(2*m+1)=q := by
    rw [Nat.pow_succ,Nat.pow_mul]
    change 4^m*2=2*4^m
    ac_rfl
  change (2^(2*m+1)-1)*(b+2)=N+6*m
  rw [QQ,Nat.sub_mul, Nat.one_mul,T]
  omega

theorem mersenneShift (p h : Nat) (P : 2≤p) :
    2^h%(2^p-1)=2^(h%p) := by
  let D := 2^p-1
  have Q : 4≤(2:Nat)^p := Nat.pow_le_pow_right (n:=2) (by decide) P
  have R : (2:Nat)^p % D = 1 := by
    have B : (2:Nat)^p=D+1 := by dsimp [D]; omega
    rw [B,Nat.add_mod_left,Nat.mod_eq_of_lt]
    dsimp [D]
    omega
  have hp : h%p<p := Nat.mod_lt _ (by omega)
  have V : (2:Nat)^(h%p) < D := by
    have W : 2^(h%p+1)≤(2:Nat)^p := Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
    rw [Nat.pow_succ] at W
    dsimp [D]
    omega
  have K : (2:Nat)^(p*(h/p)) % D = 1 := by
    rw [Nat.pow_mul,Nat.pow_mod,R,Nat.one_pow,Nat.mod_eq_of_lt]
    dsimp [D]
    omega
  change 2^h % D=_
  calc
    _ = (2^(p*(h/p)+h%p)) % D := by rw [Nat.div_add_mod]
    _ = (2^(p*(h/p))*2^(h%p)) % D := by rw [Nat.pow_add]
    _ = ((2^(p*(h/p)) % D)*2^(h%p)) % D := (Nat.mod_mul_mod _ _ _).symm
    _ = _ := by rw [K,Nat.one_mul,Nat.mod_eq_of_lt V]

/-- Multiplication by a power of two rotates either the one-bit word
4 or the two-bit word 5. Their residues never exceed the sum of the
largest two distinct powers of two below the modulus. -/
theorem oneSwitchRotationBound (p h C : Nat) (P : 5≤p) (HC : C=4 ∨ C=5) :
    (C*2^h)%(2^p-1)≤3*2^(p-2) := by
  let D := 2^p-1
  have S : (2:Nat)^p=4*2^(p-2) := by
    calc
      _ = 2^(p-2+2) := by congr 1; omega
      _ = _ := by rw [Nat.pow_add]; change 2^(p-2)*4=4*2^(p-2); ac_rfl
  have M : (2:Nat)^(p-2)≤2^(p-2) := Nat.le_refl _
  have K : (2:Nat)^(p-1)=2*2^(p-2) := by
    rw [show p-1=p-2+1 by omega,Nat.pow_succ]
    ac_rfl
  have L (j : Nat) (J : j<p) : 2^j≤(2:Nat)^(p-1) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
  change (C*2^h)%D≤_
  rcases HC with rfl|rfl
  · rw [show 4*2^h=(2:Nat)^(h+2) by
      rw [Nat.pow_add]
      exact Nat.mul_comm 4 (2^h)]
    rw [mersenneShift p (h+2) (by omega)]
    have V := L ((h+2)%p) (Nat.mod_lt _ (by omega))
    omega
  · have E : 5*2^h=(2:Nat)^h+(2:Nat)^(h+2) := by
      rw [Nat.pow_add]
      change 5*2^h=2^h+2^h*4
      omega
    rw [E,Nat.add_mod]
    rw [mersenneShift p h (by omega),mersenneShift p (h+2) (by omega)]
    have Ha := Nat.mod_lt h (by omega : 0<p)
    have Hb := Nat.mod_lt (h+2) (by omega : 0<p)
    have Hne : h%p≠(h+2)%p := by
      intro H
      have W : (h+2)%p = (h%p+2)%p := by
        rw [Nat.add_mod h 2 p,Nat.mod_eq_of_lt (by omega : 2<p)]
      have J := H.trans W
      by_cases Z : h%p+2<p
      · rw [Nat.mod_eq_of_lt Z] at J
        omega
      · have R : (h%p+2)%p = (h%p+2)-p := by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        rw [R] at J
        omega
    have V : (2:Nat)^(h%p)+(2:Nat)^((h+2)%p)≤3*2^(p-2) := by
      by_cases W : h%p≤p-2
      · have AA := Nat.pow_le_pow_right (n:=2) (by decide) W
        have BB := L ((h+2)%p) Hb
        omega
      · have AA := L (h%p) Ha
        have BB := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : (h+2)%p≤p-2)
        omega
    exact Nat.le_trans (Nat.mod_le _ _) V

#print axioms oneSwitchGateMultiple
#print axioms mersenneShift
#print axioms oneSwitchRotationBound

theorem oneSwitchFarWeight (m : Nat) (M : 3≤m) :
    6*m+1 < 2^(2*m-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, m=3+k := ⟨m-3,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(3+(k+1))-1=(2*(3+k)-1)+2 by omega,Nat.pow_add]
    change 6*(3+(k+1))+1 < 2^(2*(3+k)-1)*4
    omega

theorem oneSwitchNoMultiFar (a d h m : Nat) (Dph : d=1 ∨ d=2) (M : 2≤m)
    (H : ∀ j<h, highBlockGood a d j)
    (F : ∀ j<m, farBlockGood (a+d+h-((d+3)*2^h-3)) ((d+3)*2^h-3) j) :
    ¬ ∃ k, run (h+m) (a,d) = some (k+1,k) := by
  intro G
  let b := a+d+h-((d+3)*2^h-3)+2
  have B : (2^(2*m+1)-1)*b=(d+3)*2^h+6*m := oneSwitchGateMultiple a d h m H F G
  have HC : d+3=4 ∨ d+3=5 := by omega
  by_cases M₂ : m=2
  · subst m
    have V : ((d+3)*2^h+12)%31=0 := by
      have E : 31*b=(d+3)*2^h+12 := B
      rw [←E,Nat.mul_mod_right]
    rw [← Nat.mod_add_mod,← Nat.mul_mod_mod (d+3) (2^h) 31] at V
    have P := mersenneShift 5 h (by decide)
    change 2^h%31=2^(h%5) at P
    rw [P] at V
    have W : h%5<5 := Nat.mod_lt _ (by decide)
    have E : h%5=0 ∨ h%5=1 ∨ h%5=2 ∨ h%5=3 ∨ h%5=4 := by omega
    rcases HC with C|C <;> rcases E with I|I|I|I|I <;> rw [C,I] at V <;> contradiction
  · let p := 2*m+1
    let D := 2^p-1
    let x := (d+3)*2^h
    have P : 5≤p := by dsimp [p]; omega
    have R : x%D≤3*2^(p-2) := oneSwitchRotationBound p h (d+3) P HC
    have V : 6*m+1 < 2^(p-2) := by
      have E : p-2=2*m-1 := by dsimp [p]; omega
      rw [E]
      exact oneSwitchFarWeight m (by omega)
    have E : (2:Nat)^p=2^(p-2)*4 := by
      calc
        _ = 2^(p-2+2) := by congr 1; omega
        _ = _ := by rw [Nat.pow_add]
    have Z : x%D+6*m<D := by change x%D+6*m<2^p-1; omega
    have W : (x+6*m)%D=0 := by
      change D*b=x+6*m at B
      rw [←B,Nat.mul_mod_right]
    rw [←Nat.mod_add_mod, Nat.mod_eq_of_lt Z] at W
    omega

theorem oneSwitchSingleFarNecessary (a d h : Nat) (Dph : d=1 ∨ d=2)
    (H : ∀ j<h, highBlockGood a d j)
    (F : ∀ j<1, farBlockGood (a+d+h-((d+3)*2^h-3)) ((d+3)*2^h-3) j)
    (G : ∃ k, run (h+1) (a,d) = some (k+1,k)) :
    d=1 ∧ h%3=1 ∧ 7*(a+d+h+4)+1=32*2^h := by
  let b := a+d+h-((d+3)*2^h-3)+2
  have B : 7*b=(d+3)*2^h+6 := oneSwitchGateMultiple a d h 1 H F G
  have W : ((d+3)*2^h+6)%7=0 := by rw [←B,Nat.mul_mod_right]
  rw [←Nat.mod_add_mod,←Nat.mul_mod_mod (d+3) (2^h) 7] at W
  have P := mersenneShift 3 h (by decide)
  change 2^h%7=2^(h%3) at P
  rw [P] at W
  have J : h%3<3 := Nat.mod_lt _ (by decide)
  have E : h%3=0 ∨ h%3=1 ∨ h%3=2 := by omega
  have C : d=1 ∧ h%3=1 := by
    rcases Dph with C|C <;> rcases E with I|I|I <;> rw [C,I] at W <;> first | contradiction | exact ⟨C,I⟩
  obtain ⟨HB, _⟩ := highGuardBlock h a d H
  have V : 3≤(d+3)*2^h := by
    have E := Nat.mul_le_mul_left (d+3) (show 1≤(2:Nat)^h from Nat.pow_pos (by decide))
    simp at E
    omega
  dsimp [b] at B
  rw [C.1] at B
  refine ⟨C.1,C.2,?_⟩
  rw [C.1] at HB ⊢
  try dsimp only at HB
  omega

#print axioms oneSwitchNoMultiFar
#print axioms oneSwitchSingleFarNecessary

theorem oneSwitchHighDown (a d k : Nat) (G : highBlockGood a d (k+1)) :
    highBlockGood a d k := by
  unfold highBlockGood at *
  rw [Nat.pow_succ,←Nat.mul_assoc (2*(d+3)) (2^k) 2] at G
  have P : 0<2*(d+3)*2^k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
    (Nat.pow_pos (by decide))
  omega

theorem oneSwitchHighFromLast (a d k j : Nat) (J : j≤k)
    (G : highBlockGood a d k) : highBlockGood a d j := by
  induction k with
  | zero =>
    have E : j=0 := by omega
    subst j
    exact G
  | succ k ih =>
    by_cases E : j=k+1
    · subst j; exact G
    · exact ih (by omega) (oneSwitchHighDown a d k G)

theorem oneSwitchSingleFarSufficient (a h : Nat) (H : 1≤h)
    (G : 7*(a+1+h+4)+1=32*2^h) :
    ∃ k, run (h+1) (a,1) = some (k+1,k) := by
  let U := a+1+h+4
  let X := (2:Nat)^h
  have GX : 7*U+1=32*X := G
  have Xp : 2≤X := Nat.pow_le_pow_right (n:=2) (by decide) H
  have Last : highBlockGood a 1 (h-1) := by
    have EX : X=2*2^(h-1) := by
      change 2^h=_
      calc
        _ = 2^((h-1)+1) := by congr 1; omega
        _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
    unfold highBlockGood
    omega
  have HG : ∀ j<h, highBlockGood a 1 j := fun j J =>
    oneSwitchHighFromLast a 1 (h-1) j (by omega) Last
  let D := 4*X-3
  let A := a+1+h-D
  obtain ⟨HC,HR⟩ := highGuardBlock h a 1 HG
  change D≤a+1+h at HC
  change run h (a,1)=some (A,D) at HR
  have kA : A+2+4*X=U+1 := by dsimp [A,D,U]; omega
  have AT : A+D+4=U := by dsimp [A,U]; omega
  have FG : ∀ j<1, farBlockGood A D j := by
    intro j J
    have E : j=0 := by omega
    subst j
    simp [farBlockGood]
    omega
  obtain ⟨FC,FR⟩ := farGuardBlock 1 A D FG
  simp only [Nat.pow_one,Nat.mul_one] at FC FR
  let t := (A+2)*4-2
  change run 1 (A,D)=some (t,A+D+6-t) at FR
  change t≤A+D+6 at FC
  have F : t=(A+D+6-t)+1 := by
    dsimp [t] at FC ⊢
    omega
  refine ⟨A+D+6-t,?_⟩
  rw [run_add_exact, HR]
  change run 1 (A,D)=_
  rw [FR]
  exact congrArg (fun q => some (q,A+D+6-t)) F

theorem oneSwitchPowIndex (h : Nat) : h+1≤(2:Nat)^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ]
    omega

theorem oneSwitchInfiniteEqualFamily (k : Nat) :
    let h := 6*k+4
    let T := (32*2^h-1)/7-h
    let t := (T-9)/2
    step t t=some (T-5,1) ∧ ∃ x, run (h+1) (T-5,1)=some (x+1,x) := by
  dsimp only
  let h := 6*k+4
  let X := (2:Nat)^h
  let U := (32*X-1)/7
  let T := U-h
  let t := (T-9)/2
  change step t t=some (T-5,1) ∧ ∃ x, run (h+1) (T-5,1)=some (x+1,x)
  have L : 4≤h := by dsimp [h]; omega
  have X₁ : 16≤X := Nat.pow_le_pow_right (n:=2) (by decide) L
  have X₂ : X%7=2 := by
    change 2^h%7=2
    have R := mersenneShift 3 h (by decide)
    change 2^h%7=2^(h%3) at R
    rw [R,show h%3=1 by dsimp [h]; omega]
  have E : (32*X-1)%7=0 := by omega
  have G : 7*U+1=32*X := by
    have J := Nat.mod_add_div (32*X-1) 7
    dsimp [U]
    omega
  have TX : h+1≤X := oneSwitchPowIndex h
  have Tlb : 9≤T := by dsimp [T]; omega
  have Hodd : T%2=1 := by
    have He : h%2=0 := by dsimp [h]; omega
    dsimp [T]
    omega
  have Actual : 2*t+4=T-5 := by dsimp [t]; omega
  refine ⟨?_,?_⟩
  · have l : ¬t+2≤t := by omega
    have r : t≠t+1 := by omega
    simp [step,l,r,Actual]
  · have J : 7*((T-5)+1+h+4)+1=32*2^h := by
      change 7*((T-5)+1+h+4)+1=32*X
      dsimp [T]
      omega
    exact oneSwitchSingleFarSufficient _ _ (by omega) J

#print axioms oneSwitchSingleFarSufficient
#print axioms oneSwitchInfiniteEqualFamily
/-- Necessary conditions on any one-switch terminal word from an
actual reset image (the d=1 image has even a). -/
theorem oneSwitchResetNecessary (a d h m : Nat) (Dph : d=1 ∨ d=2)
    (Even : d=1 → a%2=0) (M : 1≤m)
    (H : ∀ j<h, highBlockGood a d j)
    (F : ∀ j<m, farBlockGood (a+d+h-((d+3)*2^h-3)) ((d+3)*2^h-3) j)
    (G : ∃ k, run (h+m) (a,d) = some (k+1,k)) :
    m=1 ∧ d=1 ∧ h%6=4 ∧ 7*(a+d+h+4)+1=32*2^h := by
  by_cases E : m=1
  · subst m
    obtain ⟨J,K,L⟩ := oneSwitchSingleFarNecessary a d h Dph H F G
    have V := Even J
    exact ⟨rfl,J,by omega,L⟩
  · exact (oneSwitchNoMultiFar a d h m Dph (by omega) H F G).elim

#print axioms oneSwitchResetNecessary
end BB6.F321
