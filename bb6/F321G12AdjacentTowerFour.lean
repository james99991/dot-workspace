import F321G12LeadingTowerPhase

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12FourWLinear (h m : Nat) :
    hfTowerW [.high 4] h m=1141632370080*(m:Int)-3171265541*(h:Int)-53915882676 := by
  have E : hfComplement [.high 4]=15 := by decide
  unfold hfTowerW
  dsimp only
  rw [E]
  change 12684804112*(15*(4+6*(m:Int))+0-16*4)-3171265541*(h:Int)-3176666228=_
  omega

private theorem g12FourAPowNine {q : Nat} (q2 : 2≤q) :
    ∃ b : Int, (15:Int)^q=9*b := by
  refine ⟨25*15^(q-2),?_⟩
  have Q : q=2+(q-2) := by omega
  conv => lhs; rw [Q,Int.pow_add]
  change 225*15^(q-2)=9*(25*15^(q-2))
  rw [←Int.mul_assoc]
  rfl

private theorem sixTimesPowNine (n : Nat) :
    (6*(2:Int)^n)%9=(if n%2=0 then 6 else 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ,←Int.mul_assoc,Int.mul_emod,ih]
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (n+1)%2=0 := by omega
      simp [h,h']

private theorem g12FourDualNonzero {h j m : Nat} (hh : h=20892+32256*j) :
    let w := 2*m+4
    let A : Int := 484136329816*15^(h/w)
    let W := hfTowerW [.high 4] h m
    A*(2:Int)^(h%w)+W≠0 ∧ A*15+W*(2:Int)^(w-h%w)≠0 := by
  let w := 2*m+4
  let q := h/w
  let W := hfTowerW [.high 4] h m
  let A : Int := 484136329816*15^q
  let u := (2:Int)^(h%w)
  let v := (2:Int)^(w-h%w)
  change A*u+W≠0 ∧ A*15+W*v≠0
  have wp : 0<w := by dsimp [w]; omega
  have Ap : 0<A := Int.mul_pos (by decide) (Int.pow_pos (by decide))
  have Up : 0<u := Int.pow_pos (by decide)
  have Vp : 0<v := Int.pow_pos (by decide)
  have Wlin := g12FourWLinear h m
  by_cases q2 : 2≤q
  · have H : (h:Int)=20892+32256*(j:Int) := by
      have N := congrArg (fun n : Nat => (n:Int)) hh
      simp only [Int.natCast_add,Int.natCast_mul] at N
      exact N
    have Wmod : W%9=6 := by
      change hfTowerW [.high 4] h m%9=6
      rw [Wlin,H]
      omega
    obtain ⟨b,hb⟩ := g12FourAPowNine q2
    have A0 : A=9*(484136329816*b) := by
      dsimp [A]
      rw [hb]
      ac_rfl
    constructor
    · intro Z
      have E := congrArg (·%9) Z
      rw [Int.add_emod,A0,Int.mul_assoc,Int.mul_emod_right,Int.zero_add,Int.emod_emod,Wmod] at E
      contradiction
    · intro Z
      have E := congrArg (·%9) Z
      rw [Int.add_emod,A0,Int.mul_assoc,Int.mul_emod_right,Int.zero_add,Int.emod_emod,
        Int.mul_emod,Wmod] at E
      have N : (6*v)%9=0 := by rw [Int.mul_emod (6:Int) v]; exact E
      change (6*(2:Int)^(w-h%w))%9=0 at N
      rw [sixTimesPowNine] at N
      split at N <;> contradiction
  · have hlt : h<2*w := (Nat.div_lt_iff_lt_mul wp).mp (by omega)
    have hm : 20892≤h := by omega
    have hhI := Int.ofNat_lt.mpr hlt
    change (h:Int)<2*(w:Int) at hhI
    have mw : (w:Int)=2*(m:Int)+4 := by
      change ((2*m+4:Nat):Int)=2*(m:Int)+4
      simp only [Int.natCast_add,Int.natCast_mul]
      rfl
    have Wp : 0≤W := by
      change 0≤hfTowerW [.high 4] h m
      rw [Wlin]
      have hI := Int.ofNat_le.mpr hm
      clear q2 Ap Up Vp Wlin hh wp hlt hm
      omega
    have U := Int.mul_pos Ap Up
    have V := Int.mul_nonneg Wp (Int.le_of_lt Vp)
    have L := Int.mul_pos Ap (show 0<(15:Int) by decide)
    constructor <;> omega

private theorem g12FourCutArithmetic {h j m : Nat} {z : Int} (hh : h=20892+32256*j)
    (L : ((2:Int)^(2*m+4)-15)*z=484136329816*(2:Int)^h+hfTowerW [.high 4] h m) :
    let w := 2*m+4
    let K := (2:Int)^w-15
    let A : Int := 484136329816*15^(h/w)
    let B : Int := (hfTowerW [.high 4] h m).natAbs
    K≤15 ∨ K≤2*B ∨ K≤2*(A*15) ∨ K≤8*(A*B) := by
  let w := 2*m+4
  let K := (2:Int)^w-15
  let Wm := hfTowerW [.high 4] h m
  let B : Int := Wm.natAbs
  let A : Int := 484136329816*15^(h/w)
  have wp : 0<w := by dsimp [w]; omega
  have kp : 0<K := by
    have T := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show 4≤w by dsimp [w]; omega)
    have Ti := Int.ofNat_le.mpr T
    simp only [Int.natCast_pow] at Ti
    change 16≤(2:Int)^w at Ti
    change 0<(2:Int)^w-15
    omega
  obtain ⟨prod,d1,d2⟩ := towerComplementDividends wp L
  obtain ⟨n1,n2⟩ := g12FourDualNonzero (m:=m) hh
  have blo : -B≤Wm := by
    have J := Int.le_natAbs (a:=-Wm)
    rw [Int.natAbs_neg] at J
    dsimp [B]; omega
  have bhi : Wm≤B := Int.le_natAbs
  exact towerDualSize kp (Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide)))
    (by decide) (Int.pow_pos (by decide)) (Int.pow_pos (by decide)) blo bhi prod d1 d2 n1 n2

/-- Four final High moves need a mod-nine witness rather than the
generic mod-three witness. This still bounds arbitrarily long
adjacent Far towers at every G12 parameter. -/
theorem nineG12AdjacentFourTowerCut {h j p U W old c i v y m : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.high 4,.far m] (v,y) s)
    (mp : 3≤m) :
    let w := 2*m+4
    let K := (2:Int)^w-15
    let A : Int := 484136329816*15^(h/w)
    let B : Int := (hfTowerW [.high 4] h m).natAbs
    2*m≤h ∧ K*(12684804112*((s.1:Int)+2))=
      484136329816*(2:Int)^h+hfTowerW [.high 4] h m ∧
      (K≤15 ∨ K≤2*B ∨ K≤2*(A*15) ∨ K≤8*(A*B)) := by
  let w := 2*m+4
  let K := (2:Int)^w-15
  let Wm := hfTowerW [.high 4] h m
  let B : Int := Wm.natAbs
  let A : Int := 484136329816*15^(h/w)
  have cost : (hfReverseFold [.high 4]).sigma≤h := by
    change 4≤h
    rw [hh]
    exact Nat.le_trans (by decide : 4≤20892) (Nat.le_add_right _ _)
  have R' : HFReverseRun ([.high 4]++[.far m]) (v,y) s := R
  obtain ⟨hi,_,E,width⟩ := nineG12LargeLeadingEvenPhase hh hu pFrom mid e reach phase H R' mp
    (by decide) cost
  obtain ⟨q,_,D,L⟩ := nineG12LeadingTowerLedger hu pFrom mid.1 e phase (Or.inr hi) H R'
  have P : 0<(2:Nat)^h := Nat.pow_pos (by decide)
  have eq : q=10 := Nat.eq_of_mul_eq_mul_right P (D.symm.trans E)
  rw [eq] at L
  have bwidth : (hfForwardBits [.high 4]).length+2*m=2*m+4 :=
    Nat.add_comm 4 (2*m)
  change ((2:Int)^((hfForwardBits [.high 4]).length+2*m)-hfComplement [.high 4])*
    (12684804112*((s.1:Int)+2))=hfTowerD (hfComplement [.high 4]) 10*(2:Int)^h+Wm at L
  rw [bwidth] at L
  change K*(12684804112*((s.1:Int)+2))=484136329816*(2:Int)^h+Wm at L
  exact ⟨width,L,g12FourCutArithmetic hh L⟩

#print axioms nineG12AdjacentFourTowerCut
end BB6.F321
