import F321Words

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace BB6.F321.PreparedWords

structure Form where
  slope : Int
  shift : Int

def value (f : Form) (a : Int) := f.slope*a+f.shift

def predictStep : Link → Form × Form → Form × Form
  | .high, (p,q) => (⟨p.slope-q.slope, p.shift-q.shift-2⟩,
      ⟨2*q.slope,2*q.shift+3⟩)
  | .far, (p,q) => (⟨4*p.slope,4*p.shift+6⟩,
      ⟨q.slope-3*p.slope,q.shift-3*p.shift⟩)

def predict (w : List Link) (p q : Form) : Form × Form :=
  w.foldl (fun u b => predictStep b u) (p,q)

theorem predictSlopes (w : List Link) (p q : Form)
    (hp : 0<p.slope) (hq : q.slope≤0) :
    0<(predict w p q).1.slope ∧ (predict w p q).2.slope≤0 := by
  induction w generalizing p q with
  | nil => exact ⟨hp,hq⟩
  | cons b w ih =>
    cases b
    · exact ih _ _ (by dsimp [predictStep]; omega) (by dsimp [predictStep]; omega)
    · exact ih _ _ (by dsimp [predictStep]; omega) (by dsimp [predictStep]; omega)

theorem predictEdge {b a d x y} (e : Edge b a d x y) (p q : Form) (t : Int)
    (ha : value p t=a) (hd : value q t=d) :
    value (predictStep b (p,q)).1 t=x ∧ value (predictStep b (p,q)).2 t=y := by
  cases b
  · obtain ⟨g,b,c⟩ := (show H a d x y from e)
    simp only [value,predictStep,Int.sub_mul,Int.mul_assoc]
    unfold value at ha hd
    exact ⟨by omega,by omega⟩
  · obtain ⟨g,b,c⟩ := (show F a d x y from e)
    simp only [value,predictStep,Int.sub_mul,Int.mul_assoc]
    unfold value at ha hd
    exact ⟨by omega,by omega⟩

theorem predictTerminal {w a d} (e : Terminal w a d) (p q : Form) (t : Int)
    (ha : value p t=a) (hd : value q t=d) :
    value (predict w p q).1 t=value (predict w p q).2 t+1 := by
  induction e generalizing p q with
  | nil =>
    simp [predict,ha,hd]
  | cons e tr ih =>
    obtain ⟨hx,hy⟩ := predictEdge e p q t ha hd
    exact ih _ _ hx hy

def candidate (w : List Link) (d : Nat) : Nat :=
  let (p,q) := predict w ⟨1,0⟩ ⟨0,d⟩
  ((q.shift+1-p.shift)/(p.slope-q.slope)).toNat

theorem terminalIsCandidate {w a d} (e : Terminal w a d) : a=candidate w d := by
  let p : Form := ⟨1,0⟩
  let q : Form := ⟨0,d⟩
  let Z := predict w p q
  have E := predictTerminal e p q a (by simp [value,p]) (by simp [value,q])
  have S : 0<Z.1.slope-Z.2.slope := by
    obtain ⟨h,g⟩ := predictSlopes w p q (by change 0<(1:Int); decide) (by change (0:Int)≤0; omega)
    change 0<Z.1.slope at h
    change Z.2.slope≤0 at g
    omega
  change value Z.1 a=value Z.2 a+1 at E
  have Q : Z.2.shift+1-Z.1.shift=(a:Int)*(Z.1.slope-Z.2.slope) := by
    unfold value at E
    rw [Int.mul_sub,Int.mul_comm (a:Int) Z.1.slope,Int.mul_comm (a:Int) Z.2.slope]
    omega
  change a=((Z.2.shift+1-Z.1.shift)/(Z.1.slope-Z.2.slope)).toNat
  rw [Q,Int.mul_ediv_cancel _ (by omega)]
  simp

/-- Boolean test of a specified word, with literal guards. -/
def follows : List Link → Nat → Nat → Bool
  | [],a,d => a==d+1
  | .high::w,a,d => d+2≤a && follows w (a-d-2) (2*d+3)
  | .far::w,a,d => 3*a+1≤d && follows w (4*a+6) (d-3*a)

theorem terminalFollows {w a d} (e : Terminal w a d) : follows w a d=true := by
  induction e with
  | nil => simp [follows]
  | @cons b w a d x y e _ ih =>
    cases b
    · rcases e with ⟨g,rfl,rfl⟩
      simp [follows,g,ih]
    · rcases e with ⟨g,rfl,rfl⟩
      simp [follows,g,ih]


/-- A deliberately broad reset image detectable without inspecting
its predecessor. The necessary parity of a Middle image is used,
but neither the Middle guard nor reachability of its predecessor
is assumed by this test. -/
def resetShape (a d : Nat) : Bool :=
  ((d==1) && (4≤a) && (a%2==0)) || ((6≤a) && (a%4==2))

def listedOrNotTerminal (w : List Link) (d : Nat) : Bool :=
  let a := candidate w d
  !(follows w a d && resetShape a d) || shortImages.contains (a,d)

def wordCovered (w : List Link) : Bool :=
  listedOrNotTerminal w 1 && listedOrNotTerminal w 2

def allCovered : Nat → List Link → Bool
  | 0,w => wordCovered w
  | n+1,w => wordCovered w && allCovered n (.high::w) && allCovered n (.far::w)

theorem coveredAtReverse {n : Nat} {front suffix : List Link}
    (h : allCovered n suffix=true) (l : front.length≤n) :
    wordCovered (front.reverse++suffix)=true := by
  induction front generalizing n suffix with
  | nil =>
    cases n
    · exact h
    · simp only [allCovered,Bool.and_eq_true] at h
      exact h.1.1
  | cons b p ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      simp only [List.length_cons] at l
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      simp only [allCovered,Bool.and_eq_true] at h
      cases b
      · exact ih h.1.2 (by omega)
      · exact ih h.2 (by omega)

theorem noShortBlockFromListedReset {w a d}
    (covered : allCovered 10 []=true)
    (h : Terminal w a d) (l : w.length≤10) (ph : d=1 ∨ d=2)
    (reset : resetShape a d=true) :
    ¬ CounterReach a d := by
  have C : wordCovered w=true := by
    have h := coveredAtReverse (front:=w.reverse) covered (by simpa using l)
    simpa using h
  have Q : a=candidate w d := terminalIsCandidate h
  have H := terminalFollows h
  have OR : listedOrNotTerminal w d=true := by
    simp only [wordCovered,Bool.and_eq_true] at C
    rcases ph with rfl|rfl
    · exact C.1
    · exact C.2
  unfold listedOrNotTerminal at OR
  rw [←Q] at OR
  dsimp only at OR
  rw [H,reset] at OR
  simp at OR
  exact shortImagesNotAuthentic OR


theorem resetImageShape {a d b e} (h : step a d=some (b,e))
    (kind : a=d ∨ (a<d ∧ d≤3*a)) : (e=1 ∨ e=2) ∧ resetShape b e=true := by
  rcases kind with eq|⟨lt,le⟩
  · have hh : step a d=some (2*a+4,1) := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left eq]
    rw [hh] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Or.inl rfl,by simp [resetShape]⟩
  · have hh : step a d=some (4*a+6,if (d-a)%2=0 then 2 else 1) := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [hh] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨(by split <;> simp),?_⟩
    simp [resetShape]

#print axioms resetImageShape

#print axioms noShortBlockFromListedReset

#print axioms terminalIsCandidate
#print axioms terminalFollows
end BB6.F321.PreparedWords
