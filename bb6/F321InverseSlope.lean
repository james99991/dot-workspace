import F321EvenValuation

namespace BB6.F321

structure InverseLine where
  a : Int
  d : Int
  da : Int
  dd : Int

def InverseLine.at (s : InverseLine) (n : Int) : Int × Int :=
  (s.a+s.da*n,s.d+s.dd*n)

def InverseLine.odd (s : InverseLine) : Prop := s.da%2=1 ∧ s.dd%2=1

def highParentZ (a d : Int) : Int × Int := (a+(d-3)/2+2,(d-3)/2)
def farParentZ (a d : Int) : Int × Int := ((a-6)/4,d+3*((a-6)/4))

def highLine (s : InverseLine) (r : Int) : InverseLine :=
  let (a,d) := s.at r
  let (x,y) := highParentZ a d
  ⟨x,y,2*s.da+s.dd,s.dd⟩

def farLine (s : InverseLine) (r : Int) : InverseLine :=
  let (a,d) := s.at r
  let (x,y) := farParentZ a d
  ⟨x,y,s.da,4*s.dd+3*s.da⟩

theorem highLineOdd {s : InverseLine} (h : s.odd) (r : Int) : (highLine s r).odd := by
  obtain ⟨ha,hd⟩ := h
  change (2*s.da+s.dd)%2=1 ∧ s.dd%2=1
  omega

theorem farLineOdd {s : InverseLine} (h : s.odd) (r : Int) : (farLine s r).odd := by
  obtain ⟨ha,hd⟩ := h
  change s.da%2=1 ∧ (4*s.dd+3*s.da)%2=1
  omega

/-- Each row gives the entire exact inverse arithmetic after restricting
the line parameter to one residue. These are signed identities; legality
and the positive above-reset floor are provided by inverseAboveReset. -/
theorem highLineEval (s : InverseLine) (r t : Int) :
    (highLine s r).at t = highParentZ (s.at (2*t+r)).1 (s.at (2*t+r)).2 := by
  have E : s.dd*(2*t+r)=s.dd*r+2*(s.dd*t) := by
    rw [Int.mul_add,Int.mul_left_comm s.dd 2 t]
    omega
  have F : s.da*(2*t+r)=s.da*r+2*(s.da*t) := by
    rw [Int.mul_add,Int.mul_left_comm s.da 2 t]
    omega
  simp only [InverseLine.at, highLine,highParentZ,Int.add_mul,Int.mul_assoc]
  rw [E,F,← Int.mul_assoc]
  congr 1 <;> omega

theorem farLineEval (s : InverseLine) (r t : Int) :
    (farLine s r).at t = farParentZ (s.at (4*t+r)).1 (s.at (4*t+r)).2 := by
  have E : s.dd*(4*t+r)=s.dd*r+4*(s.dd*t) := by
    rw [Int.mul_add,Int.mul_left_comm s.dd 4 t]
    omega
  have F : s.da*(4*t+r)=s.da*r+4*(s.da*t) := by
    rw [Int.mul_add,Int.mul_left_comm s.da 4 t]
    omega
  simp only [InverseLine.at,farLine,farParentZ,Int.add_mul,Int.mul_assoc]
  rw [E,F]
  congr 1 <;> omega

/-- Multiplication by an odd coefficient is injective modulo 4. -/
private theorem oddModFourInjective {s u v : Int} (hs : s%2=1)
    (h : (s*u)%4=(s*v)%4) : u%4=v%4 := by
  have hh : s%4=1 ∨ s%4=3 := by omega
  rw [Int.mul_emod s u,Int.mul_emod s v] at h
  rcases hh with hh | hh <;> rw [hh] at h <;> omega

theorem farLineGuardUnique {s : InverseLine} (h : s.odd) {u v : Int}
    (hu : (s.at u).1%4=2) (hv : (s.at v).1%4=2) : u%4=v%4 := by
  apply oddModFourInjective h.1
  change (s.a+s.da*u)%4=2 at hu
  change (s.a+s.da*v)%4=2 at hv
  omega

theorem highLineGuardUnique {s : InverseLine} (h : s.odd) {u v : Int}
    (hu : (s.at u).2%2=1) (hv : (s.at v).2%2=1) : u%2=v%2 := by
  have hh := h.2
  change (s.d+s.dd*u)%2=1 at hu
  change (s.d+s.dd*v)%2=1 at hv
  rw [Int.add_emod,Int.mul_emod s.dd u 2,hh] at hu
  rw [Int.add_emod,Int.mul_emod s.dd v 2,hh] at hv
  omega

/-- Parity-only inverse language; real paths satisfy these guards and
may in addition be clipped by nonnegativity and the small-reset boundary. -/
def inverseWord : List Bool → Int × Int → Prop
  | [], _ => True
  | true::w, (a,d) => d%2=1 ∧ inverseWord w (highParentZ a d)
  | false::w, (a,d) => a%4=2 ∧ inverseWord w (farParentZ a d)

def inverseScale : List Bool → Int
  | [] => 1
  | true::w => 2 * inverseScale w
  | false::w => 4 * inverseScale w

/-- Each prescribed H/F word fits at most one class modulo its exact
binary cost, even for arbitrarily long words. -/
theorem inverseWordOneResidue (w : List Bool) (s : InverseLine) (h : s.odd)
    (u v : Int) (hu : inverseWord w (s.at u)) (hv : inverseWord w (s.at v)) :
    ∃ k : Int, u-v = inverseScale w*k := by
  induction w generalizing s u v with
  | nil => exact ⟨u-v,by simp [inverseScale]⟩
  | cons b w ih =>
    cases b
    · change (s.at u).1%4=2 ∧ _ at hu
      change (s.at v).1%4=2 ∧ _ at hv
      have hh := farLineGuardUnique h hu.1 hv.1
      let r := u%4
      have eu : 4*(u/4)+r=u := by dsimp [r]; omega
      have ev : 4*(v/4)+r=v := by dsimp [r]; omega
      have eU : inverseWord w ((farLine s r).at (u/4)) := by
        rw [farLineEval,eu]
        exact hu.2
      have eV : inverseWord w ((farLine s r).at (v/4)) := by
        rw [farLineEval,ev]
        exact hv.2
      obtain ⟨k,hk⟩ := ih (farLine s r) (farLineOdd h r) (u/4) (v/4) eU eV
      refine ⟨k,?_⟩
      simp only [inverseScale,Int.mul_assoc]
      rw [← hk,Int.mul_sub]
      omega
    · change (s.at u).2%2=1 ∧ _ at hu
      change (s.at v).2%2=1 ∧ _ at hv
      have hh := highLineGuardUnique h hu.1 hv.1
      let r := u%2
      have eu : 2*(u/2)+r=u := by dsimp [r]; omega
      have ev : 2*(v/2)+r=v := by dsimp [r]; omega
      have eU : inverseWord w ((highLine s r).at (u/2)) := by
        rw [highLineEval,eu]
        exact hu.2
      have eV : inverseWord w ((highLine s r).at (v/2)) := by
        rw [highLineEval,ev]
        exact hv.2
      obtain ⟨k,hk⟩ := ih (highLine s r) (highLineOdd h r) (u/2) (v/2) eU eV
      refine ⟨k,?_⟩
      simp only [inverseScale,Int.mul_assoc]
      rw [← hk,Int.mul_sub]
      omega

theorem terminalWordOneResidue (w : List Bool) (u v : Int)
    (hu : inverseWord w (u+1,u)) (hv : inverseWord w (v+1,v)) :
    ∃ k : Int, u-v = inverseScale w*k := by
  let s : InverseLine := ⟨1,0,1,1⟩
  have E (t : Int) : s.at t = (t+1,t) := by simp [s,InverseLine.at,Int.add_comm]
  exact inverseWordOneResidue w s (by change (1:Int)%2=1 ∧ (1:Int)%2=1; decide) u v (by rwa [E]) (by rwa [E])

def inverseBits : List Bool → Nat
  | [] => 0
  | true::w => inverseBits w+1
  | false::w => inverseBits w+2

theorem inverseScalePow (w : List Bool) :
    inverseScale w = (2:Int)^(inverseBits w) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h <;> simp only [inverseScale,inverseBits,ih,Int.pow_succ] <;> omega

/-- A sufficiently high authentic point has a backward word reaching
the specified binary budget within one bit. Resets cannot be crossed:
the bound remains above their second-counter values at every prefix. -/
theorem inverseBudgetCovered (r : Nat) {a d : Nat} (hr : CounterReach a d)
    (floor : 5*2^r<d+3) :
    ∃ w, r≤inverseBits w ∧ inverseBits w≤r+1 ∧ inverseWord w (a,d) := by
  induction r using Nat.strongRecOn generalizing a d with
  | ind r ih =>
    cases r with
    | zero => exact ⟨[],by decide,by decide,True.intro⟩
    | succ r =>
      have hg : 2<d := by
        have hp : 0<2^(r+1) := Nat.pow_pos (by decide)
        omega
      rcases inverseAboveReset hr hg with ⟨hm,hH⟩ | ⟨hm,ha,hF⟩
      · have hb : 5*2^r < (d-3)/2+3 := by
          rw [Nat.pow_succ,← Nat.mul_assoc] at floor
          omega
        obtain ⟨w,lo,hi,hw⟩ := ih r (by omega) hH hb
        refine ⟨true::w,by simp [inverseBits]; omega,by simp [inverseBits]; omega,?_⟩
        change ((d:Int)%2=1) ∧ inverseWord w (highParentZ a d)
        refine ⟨by omega,?_⟩
        have ed : (↑(d-3) : Int) = (d:Int)-3 := Int.ofNat_sub (by omega)
        have eq : ((d:Int)-3)/2 = (↑((d-3)/2) : Int) := by rw [← ed]; rfl
        have e2 : (↑(2:Nat) : Int) = 2 := rfl
        simpa only [highParentZ,eq,Int.natCast_add,e2] using hw
      · have eq : ((a:Int)-6)/4 = (↑((a-6)/4) : Int) := by
          have ea : (↑(a-6) : Int) = (a:Int)-6 := Int.ofNat_sub ha
          rw [← ea]
          rfl
        have hm' : (a:Int)%4=2 := by omega
        cases r with
        | zero =>
          refine ⟨[false],by decide,by decide,?_⟩
          exact ⟨hm',True.intro⟩
        | succ r =>
          have hb : 5*2^r < d+3*((a-6)/4)+3 := by
            rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at floor
            omega
          obtain ⟨w,lo,hi,hw⟩ := ih r (by omega) hF hb
          refine ⟨false::w,by simp [inverseBits]; omega,by simp [inverseBits]; omega,?_⟩
          change (a:Int)%4=2 ∧ inverseWord w (farParentZ a d)
          refine ⟨hm',?_⟩
          simpa [farParentZ,eq,Int.natCast_add,Int.natCast_mul] using hw

#print axioms inverseBudgetCovered
#print axioms terminalWordOneResidue
#print axioms highLineOdd
#print axioms farLineOdd
#print axioms highLineEval
#print axioms farLineEval
#print axioms highLineGuardUnique
#print axioms farLineGuardUnique
end BB6.F321
