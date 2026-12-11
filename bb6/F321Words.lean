import F321OddSourceTower

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BB6.F321.PreparedWords

inductive Link
  | high
  | far
  deriving DecidableEq

def H (a d x y : Nat) : Prop := d+2≤a ∧ x=a-d-2 ∧ y=2*d+3
def F (a d x y : Nat) : Prop := 3*a+1≤d ∧ x=4*a+6 ∧ y=d-3*a

def Edge : Link → Nat → Nat → Nat → Nat → Prop
  | .high => H
  | .far => F

theorem edgeIsStep {b a d x y} (e : Edge b a d x y) : step a d=some (x,y) := by
  cases b
  · rcases e with ⟨g,rfl,rfl⟩
    exact ite_eq_left g
  · rcases e with ⟨g,rfl,rfl⟩
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left g]

/-- Word is listed in forward execution order, from the deepest tape
to the stop. Reversing any specified inverse word just reverses a list. -/
inductive Terminal : List Link → Nat → Nat → Prop
  | nil {d} : Terminal [] (d+1) d
  | cons {b w a d x y} : Edge b a d x y → Terminal w x y → Terminal (b::w) a d

theorem terminalExec {w a d} (tr : Terminal w a d) :
    ∃ b, run w.length (a,d)=some (b+1,b) ∧ step (b+1) b=none := by
  induction tr with
  | nil => exact ⟨_,rfl, (none_iff _ _).mpr rfl⟩
  | cons e _ ih =>
    obtain ⟨b,h,g⟩ := ih
    refine ⟨b,?_,g⟩
    simp only [List.length_cons,run,edgeIsStep e,Option.bind_some,h]

structure Ray (w : List Link) where
  u : Nat
  v : Nat
  a₀ : Nat
  d₀ : Nat
  c : Nat
  ou : u%2=1
  ov : v%2=1
  vm : v%3=1
  phase : c=1 ∨ c=2
  diff : ∀ t, (v*t+d₀)%3=c → ((u*t+a₀)%2=(v*t+d₀)%2 ↔ c=2)
  runs : ∀ t, Terminal w (u*t+a₀) (v*t+d₀)

private theorem madMod (u t b m : Nat) : (u*t+b)%m=((u%m)*(t%m)+b%m)%m := by
  calc
    _ = ((u*t)%m+b%m)%m := Nat.add_mod _ _ _
    _ = _ := by
      rw [Nat.mul_mod]
      rw [Nat.mod_add_mod]

def terminalRay : Ray [] where
  u := 1
  v := 1
  a₀ := 1
  d₀ := 0
  c := 1
  ou := rfl
  ov := rfl
  vm := rfl
  phase := Or.inl rfl
  diff := by intro t _; simp; omega
  runs := by intro t; simpa using (Terminal.nil (d:=t))

/-- The selected residue is moved past the bottom edge before inversion;
all slopes and constants can therefore stay in Nat. -/
def prependHigh {w : List Link} (R : Ray w) : Ray (.high::w) := by
  let r := 6+(1-R.d₀%2)
  let A := R.u*r+R.a₀
  let D := R.v*r+R.d₀
  have hp := R.ov
  have Dodd : D%2=1 := by
    dsimp [D,r]
    rw [madMod, hp]; omega
  have Dmin : 6≤D := by
    have H := Nat.mul_le_mul_right r (show 1≤R.v by omega)
    simp only [Nat.one_mul] at H
    dsimp [D,r] at *
    omega
  let d := (D-3)/2
  have Dform : D=2*d+3 := by dsimp [d]; omega
  have oh (t : Nat) : R.u*(2*t+r)+R.a₀=2*R.u*t+A := by
    simp only [A,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm R.u 2]
    omega
  have od (t : Nat) : R.v*(2*t+r)+R.d₀=2*(R.v*t+d)+3 := by
    calc
      _ = 2*R.v*t+D := by simp only [D,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm R.v 2]; omega
      _ = _ := by rw [Nat.mul_assoc]; omega
  refine ⟨2*R.u+R.v,R.v,A+d+2,d,3-R.c,by omega,hp,R.vm,?_,?_,?_⟩
  · rcases R.phase with h|h <;> omega
  · intro j hj
    have hd := od j
    have h₀ : (R.v*(2*j+r)+R.d₀)%3=R.c := by
      have cp := R.phase
      omega
    have h₁ := R.diff (2*j+r) h₀
    rw [oh,od] at h₁
    simp only [Nat.add_mul]
    have cp := R.phase
    omega
  · intro j
    have tr := R.runs (2*j+r)
    rw [oh,od] at tr
    apply Terminal.cons (b:=.high) (x:=2*R.u*j+A) (y:=2*(R.v*j+d)+3) _ tr
    change H _ _ _ _
    simp only [H,Nat.add_mul,Nat.mul_assoc]
    have V (u v a d : Nat) : v+d+2≤2*u+v+(a+d+2) ∧
        2*u+a=2*u+v+(a+d+2)-(v+d)-2 ∧ True := ⟨by omega,by omega,trivial⟩
    exact V (R.u*j) (R.v*j) A d

def prependFar {w : List Link} (R : Ray w) : Ray (.far::w) := by
  let r := 8+((6+4-(R.a₀%4))*(R.u%4))%4
  let A := R.u*r+R.a₀
  let D := R.v*r+R.d₀
  have Arem : A%4=2 := by
    have hu := R.ou
    have hu' : R.u%4=1 ∨ R.u%4=3 := by omega
    have ha : R.a₀%4=0 ∨ R.a₀%4=1 ∨ R.a₀%4=2 ∨ R.a₀%4=3 := by omega
    dsimp [A]
    have rr : r%4=((6+4-(R.a₀%4))*(R.u%4))%4 := by dsimp [r]; omega
    rw [madMod,rr]
    rcases hu' with u|u <;> rw [u] <;> omega
  have Amin : 6≤A := by
    have H := Nat.mul_le_mul_right r (show 1≤R.u by have := R.ou; omega)
    simp only [Nat.one_mul] at H
    dsimp [A,r] at *
    omega
  let a := (A-6)/4
  have Aform : A=4*a+6 := by dsimp [a]; omega
  have oa (j : Nat) : R.u*(4*j+r)+R.a₀=4*(R.u*j+a)+6 := by
    calc
      _ = 4*R.u*j+A := by simp only [A,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm R.u 4]; omega
      _ = _ := by rw [Nat.mul_assoc]; omega
  have od (j : Nat) : R.v*(4*j+r)+R.d₀=4*R.v*j+D := by
    simp only [D,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm R.v 4]
    omega
  have Dmin : 1≤D := by
    have H := Nat.mul_le_mul_right r (show 1≤R.v by have := R.ov; omega)
    simp only [Nat.one_mul] at H
    dsimp [D,r] at *
    omega
  refine ⟨R.u,4*R.v+3*R.u,a,D+3*a,R.c,R.ou,by have := R.ou; omega,
    by have := R.vm; omega,R.phase,?_,?_⟩
  · intro j hj
    simp only [Nat.add_mul] at hj ⊢
    have E : 3*R.u*j=3*(R.u*j) := Nat.mul_assoc _ _ _
    have h₀ : (R.v*(4*j+r)+R.d₀)%3=R.c := by
      rw [od]
      omega
    have h₁ := R.diff (4*j+r) h₀
    rw [oa,od] at h₁
    omega
  · intro j
    have tr := R.runs (4*j+r)
    rw [oa,od] at tr
    apply Terminal.cons (b:=.far) (x:=4*(R.u*j+a)+6) (y:=4*R.v*j+D) _ tr
    change F _ _ _ _
    simp only [F,Nat.add_mul,Nat.mul_assoc]
    have V (u v a d : Nat) (hd : 1≤d) : 3*(u+a)+1≤4*v+3*u+(d+3*a) ∧
        True ∧ 4*v+d=4*v+3*u+(d+3*a)-3*(u+a) := ⟨by omega,trivial,by omega⟩
    exact V (R.u*j) (R.v*j) a D Dmin

def ray : (w : List Link) → Ray w
  | [] => terminalRay
  | .high::w => prependHigh (ray w)
  | .far::w => prependFar (ray w)


/-- Exact forms of the local tests along the word. The odd part
of an even-second first counter has valuation coming from a
whole power of four, not merely a bounded residue check. -/
def Local (a d : Nat) : Prop :=
  CounterPolarity a d ∧ (a%2=1 → d%4=1) ∧
  (d%2=0 → ∃ k q : Nat, 1≤q ∧ a+2=4^(k+1)*(2*q+1))

theorem localPreserved {b a d x y} (h : Local a d) (e : Edge b a d x y) :
    Local x y := by
  obtain ⟨hp,odd,val⟩ := h
  have p := stepPreservesCounterPolarity hp (edgeIsStep e)
  refine ⟨p,?_,?_⟩
  · intro hx
    cases b
    · obtain ⟨g,b,c⟩ := (show H a d x y from e)
      unfold CounterPolarity at hp
      omega
    · obtain ⟨g,b,c⟩ := (show F a d x y from e)
      omega
  · intro hy
    cases b
    · obtain ⟨g,b,c⟩ := (show H a d x y from e)
      omega
    · obtain ⟨g,b,c⟩ := (show F a d x y from e)
      have V : x+2=4*(a+2) := by omega
      by_cases h : d%2=0
      · obtain ⟨k,q,hq,F⟩ := val h
        refine ⟨k+1,q,hq,?_⟩
        rw [V,F,Nat.pow_succ 4 (k+1)]
        ac_rfl
      · refine ⟨0,(a+1)/2,by omega,?_⟩
        rw [V,Nat.pow_one]
        omega

inductive LocalTerminal : List Link → Nat → Nat → Prop
  | nil {d} : Local (d+1) d → LocalTerminal [] (d+1) d
  | cons {b w a d x y} : Local a d → Edge b a d x y →
      LocalTerminal w x y → LocalTerminal (b::w) a d

theorem addLocal {w a d} (tr : Terminal w a d) (h : Local a d) :
    LocalTerminal w a d := by
  induction tr with
  | nil => exact .nil h
  | cons e tr ih => exact .cons h e (ih (localPreserved h e))

/-- The deepest end has an odd second counter in the desired
phase and no initial even-run obligation. -/
theorem rayDeepOdd {w} (R : Ray w) (M : Nat) :
    ∃ t, M≤t ∧ Local (R.u*t+R.a₀) (R.v*t+R.d₀) := by
  let c := if R.c=1 then 1 else 5
  let r := ((c+12-R.d₀%12)*(R.v%12))%12
  let t := 12*M+r
  have vv : R.v%12=1 ∨ R.v%12=7 := by
    have := R.ov
    have := R.vm
    omega
  have cRange : c=1 ∨ c=5 := by dsimp [c]; split <;> simp
  have Rr : r<12 := Nat.mod_lt _ (by decide)
  have tr : t%12=r := by dsimp [t]; omega
  have hd : (R.v*t+R.d₀)%12=c := by
    rw [madMod,tr]
    dsimp [r]
    rcases vv with v|v <;> rw [v] <;> omega
  have hp := R.phase
  have hd3 : (R.v*t+R.d₀)%3=R.c := by
    dsimp [c] at hd
    by_cases h : R.c=1
    · simp [h] at hd ⊢
      omega
    · simp [h] at hd
      omega
  have dif := R.diff t hd3
  refine ⟨t,by dsimp [t]; omega,?_,?_,?_⟩
  · unfold CounterPolarity
    omega
  · omega
  · omega

/-- No finite H/F word can be forbidden solely by the existing
local tests. There are arbitrarily large prepared starting counters
for its genuine guarded run to a halt. No authentic reset is assumed. -/
theorem everyPreparedWord (w : List Link) (M : Nat) :
    ∃ a d, M≤a ∧ M≤d ∧ LocalTerminal w a d ∧
      ∃ z, run w.length (a,d)=some (z+1,z) ∧ step (z+1) z=none := by
  let R := ray w
  obtain ⟨t,hM,h⟩ := rayDeepOdd R M
  have U : 1≤R.u := by have := R.ou; omega
  have V : 1≤R.v := by have := R.ov; omega
  have ht := Nat.mul_le_mul_right t U
  have dt := Nat.mul_le_mul_right t V
  simp only [Nat.one_mul] at ht dt
  exact ⟨_,_,by omega,by omega,addLocal (R.runs t) h,terminalExec (R.runs t)⟩


/-- For every specified word, its prepared terminal indices are
also unbounded. This is per word, not a simultaneous lower bound
on distinct indices across different words. -/
theorem localTerminalMass {w a d} (tr : LocalTerminal w a d) :
    ∃ z, a+d≤2*z+1 ∧ run w.length (a,d)=some (z+1,z) := by
  induction tr with
  | nil => exact ⟨_,by omega,rfl⟩
  | cons _ e _ ih =>
    obtain ⟨z,h,t⟩ := ih
    have g := stepSumGrows (edgeIsStep e)
    refine ⟨z,by omega,?_⟩
    simp only [List.length_cons,run,edgeIsStep e,Option.bind_some,t]

theorem everyPreparedWordUnboundedStop (w : List Link) (M : Nat) :
    ∃ a d z, M≤a ∧ M≤d ∧ M≤z ∧ LocalTerminal w a d ∧
      run w.length (a,d)=some (z+1,z) ∧ step (z+1) z=none := by
  obtain ⟨a,d,ha,hd,h,_⟩ := everyPreparedWord w M
  obtain ⟨z,m,r⟩ := localTerminalMass h
  exact ⟨a,d,z,ha,hd,by omega,h,r,(none_iff _ _).mpr rfl⟩


/-- For a fixed H/F word the two input coordinates cannot be
strictly ordered in opposite directions and both end on the
halt diagonal. This uses the exact guarded edges, including at a
reset's d=1 or d=2 boundary. -/
theorem terminalOppositeOrder {w a d x y}
    (p : Terminal w a d) (q : Terminal w x y)
    (ha : a≤x) (hd : y≤d) : a=x ∧ d=y := by
  induction p generalizing x y with
  | nil =>
    cases q
    exact ⟨by omega,by omega⟩
  | @cons b w a d a' d' e p ih =>
    cases q with
    | @cons _ _ x y x' y' f q =>
      cases b
      · obtain ⟨ge,ea,ed⟩ := (show H a d a' d' from e)
        obtain ⟨gf,fa,fd⟩ := (show H x y x' y' from f)
        obtain ⟨h1,h2⟩ := ih q (by omega) (by omega)
        exact ⟨by omega,by omega⟩
      · obtain ⟨ge,ea,ed⟩ := (show F a d a' d' from e)
        obtain ⟨gf,fa,fd⟩ := (show F x y x' y' from f)
        obtain ⟨h1,h2⟩ := ih q (by omega) (by omega)
        exact ⟨by omega,by omega⟩

/-- At most one first counter on each reset phase for each word.
Infinite families of prepared terminal examples do not give
infinite reset entrances for the same word. -/
theorem onePerWordAtPhase {w a x phase}
    (p : Terminal w a phase) (q : Terminal w x phase) : a=x := by
  rcases Nat.le_total a x with h|h
  · exact (terminalOppositeOrder p q h (Nat.le_refl _)).1
  · exact (terminalOppositeOrder q p h (Nat.le_refl _)).1.symm


/-- Bridge eleven independently enumerated prepared reset images
to an all-time exclusion from the actual counter seed. A strictly
growing sum prevents a late visit below the certified crossing. -/
def shortImages : List (Nat × Nat) :=
  [(24,1),(70,2),(118,1),(64,1),(500,1),(1266,2),(2034,1),(8176,1),
   (20462,2),(4666,1),(32750,1),(131052,1),(327658,2)]

theorem anyReachIsRun {a d} (h : CounterReach a d) :
    ∃ n, run n (1,1)=some (a,d) := by
  induction h with
  | root => exact ⟨0,rfl⟩
  | @next a d b e _ ht ih =>
    obtain ⟨n,hs⟩ := ih
    refine ⟨n+1,?_⟩
    rw [run_add_exact,hs,Option.bind_some,run,ht,Option.bind_some,run]

theorem runMassMonotone {n a d x y}
    (h : run n (a,d)=some (x,y)) : a+d≤x+y := by
  induction n generalizing a d with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    omega
  | succ n ih =>
    cases hS : step a d with
    | none => simp [run,hS] at h
    | some p =>
      obtain ⟨b,e⟩ := p
      simp only [run,hS,Option.bind_some] at h
      have g := stepSumGrows hS
      have m := ih h
      omega

private theorem certificatePrefix : run 291 (1,1)=some (513342,1) := by decide

private theorem certificateAvoids : ∀ i : Fin 291,
    (run i.val (1,1)).all (fun t => !(shortImages.contains t)) = true := by decide

private theorem certificateBounds : ∀ a d,
    (a,d) ∈ shortImages → a+d<513343 := by
  intro a d h
  simp [shortImages] at h
  omega

theorem shortImagesNotAuthentic {a d} (h : (a,d) ∈ shortImages) :
    ¬ CounterReach a d := by
  intro r
  obtain ⟨n,hr⟩ := anyReachIsRun r
  by_cases l : n<291
  · have g := certificateAvoids ⟨n,l⟩
    change (run n (1,1)).all _ = true at g
    simp [hr,h] at g
  · have t : n=291+(n-291) := by omega
    rw [t,run_add_exact,certificatePrefix,Option.bind_some] at hr
    have low := certificateBounds a d h
    have high := runMassMonotone hr
    omega

#print axioms shortImagesNotAuthentic

#print axioms terminalOppositeOrder
#print axioms onePerWordAtPhase

#print axioms everyPreparedWordUnboundedStop

#print axioms everyPreparedWord

#print axioms terminalExec
#print axioms ray
end BB6.F321.PreparedWords
