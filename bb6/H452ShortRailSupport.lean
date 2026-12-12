import H452Backward

namespace BB6.H452.ShortRail
open BB6.H452.Backward

theorem chooseParent {p q : Pat} {s : Cfg}
    (b : rejectsBlank p = true)
    (choose : ∀ r ∈ back p, ∀ {s : Cfg}, Reach s → patternHolds r s → patternHolds q s)
    (hr : Reach s) (h : patternHolds p s) : ∃ u, Reach u ∧ step u = some s ∧ patternHolds q u := by
  cases hr with
  | initial =>
    have hm : p.mode = .A := h.1.symm
    have ha : p.cells.any (fun x => x.2)=true := by simpa [rejectsBlank,hm] using b
    obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ha
    have hc : false = x.2 := h.2 x hx
    simp [← hc] at hb
  | next hr hs =>
    obtain ⟨r,rr,hh⟩ := backSound hs h
    exact ⟨_,hr,hs,choose r rr hr hh⟩

theorem samePred {u v s : Cfg} (hu : step u = some s) (hv : step v = some s)
    (hq : u.mode = v.mode) (hb : u.tape 0 = v.tape 0) : u = v := by
  rcases u with ⟨q,T⟩; rcases v with ⟨q',U⟩
  change q=q' at hq
  subst q'
  change T 0=U 0 at hb
  cases hi : instruction q (T 0) with
  | none => simp [step,hi] at hu
  | some z =>
    obtain ⟨w,d,q'⟩ := z
    have hi' : instruction q (U 0) = some (w,d,q') := hb ▸ hi
    simp [step,hi] at hu
    simp [step,hi'] at hv
    have h := congrArg Cfg.tape (hu.trans hv.symm)
    have E : T = U := by
      funext i
      by_cases h0 : i=0
      · simpa [h0] using hb
      · have val := congrFun h (i-d)
        change moved d w T (i-d) = moved d w U (i-d) at val
        have h1 : i-d+d=i := by omega
        simpa [moved,h1,h0] using val
    subst U
    rfl

abbrev Stream := Nat → Bool
def put (b : Bool) (x : Stream) : Stream
  | 0 => b
  | n+1 => x n
infixr:65 " ::: " => put

def cut (x : Stream) : Stream := fun i => x (i+1)

def tape (L R : Stream) (i : Int) : Bool :=
  if i ≤ 0 then L (-i).toNat else R (i-1).toNat

def cfg (q : Mode) (L R : Stream) : Cfg := ⟨q,tape L R⟩

@[simp] theorem tapeLeft (L R : Stream) (i : Nat) :
    tape L R (-(i : Int)) = L i := by simp [tape, show -(i : Int) ≤ 0 by omega]
@[simp] theorem tapeRight (L R : Stream) (i : Nat) :
    tape L R ((i : Int)+1) = R i := by
  have hn : ¬ (i : Int)+1 ≤ 0 := by omega
  simp [tape,hn]

theorem movedR (write : Bool) (L R : Stream) :
    moved 1 write (tape L R) = tape (R 0 ::: write ::: cut L) (cut R) := by
  funext i
  simp only [moved,tape]
  by_cases a : i = -1
  · subst i; rfl
  by_cases b : i = 0
  · subst i; rfl
  by_cases c : i < -1
  · have h1 : i+1 ≠ 0 := by omega
    have h2 : i+1 ≤ 0 := by omega
    have h3 : i ≤ 0 := by omega
    obtain ⟨n,hn⟩ : ∃ n : Nat, (-i).toNat=n+2 := ⟨(-i).toNat-2,by omega⟩
    have hn' : (-(i+1)).toNat=n+1 := by omega
    simp [h1,h2,h3,hn,hn',put,cut]
  · have h1 : i+1 ≠ 0 := by omega
    have h2 : ¬ i+1 ≤ 0 := by omega
    have h3 : ¬ i ≤ 0 := by omega
    have E : (i+1-1).toNat = (i-1).toNat+1 := by omega
    simp only [h1,h2,h3,ite_false,cut,E]

theorem movedL (write : Bool) (L R : Stream) :
    moved (-1) write (tape L R) = tape (cut L) (write ::: R) := by
  funext i
  simp only [moved,tape]
  by_cases a : i = 1
  · subst i; rfl
  by_cases b : i ≤ 0
  · have h1 : i+(-1) ≠ 0 := by omega
    have h2 : i+(-1) ≤ 0 := by omega
    have E : (-(i+(-1))).toNat = (-i).toNat+1 := by omega
    simp [h1,h2,b,cut,E]
  · have h1 : i+(-1) ≠ 0 := by omega
    have h2 : ¬ i+(-1) ≤ 0 := by omega
    have E : (i-1).toNat = (i+(-1)-1).toNat+1 := by omega
    simp [h1,h2,b,E,put]

@[simp] theorem putZero (b : Bool) (S : Stream) : (b ::: S) 0=b := rfl
@[simp] theorem cutPut (b : Bool) (S : Stream) : cut (b ::: S) = S := rfl

theorem stepR {q q' : Mode} {b w : Bool} (ins : instruction q b = some (w,1,q'))
    (L R : Stream) :
    step (cfg q (b ::: L) R) = some (cfg q' (R 0 ::: w ::: L) (cut R)) := by
  simp [cfg,step,show tape (b ::: L) R 0=b from rfl,ins,movedR]

theorem stepL {q q' : Mode} {b w : Bool} (ins : instruction q b = some (w,-1,q'))
    (L R : Stream) :
    step (cfg q (b ::: L) R) = some (cfg q' L (w ::: R)) := by
  simp [cfg,step,show tape (b ::: L) R 0=b from rfl,ins,movedL]

def walk : Nat → Cfg → Option Cfg
  | 0, s => some s
  | n+1, s => (step s).bind (walk n)

theorem walkReach {n s t} (r : Reach s) (w : walk n s=some t) : Reach t := by
  induction n generalizing s with
  | zero =>
    have E : s=t := Option.some.inj w
    exact E ▸ r
  | succ n ih =>
    cases h : step s with
    | none => simp [walk,h] at w
    | some u =>
      apply ih (.next r h)
      simpa [walk,h] using w

theorem walkJoin {m n s t u} (a : walk m s = some t) (b : walk n t = some u) :
    walk (m+n) s = some u := by
  induction m generalizing s with
  | zero =>
    have E : s=t := Option.some.inj a
    simpa [E] using b
  | succ m ih =>
    cases h : step s with
    | none => simp [walk,h] at a
    | some v =>
      have a' : walk m v = some t := by simpa [walk,h] using a
      rw [show m+1+n=m+n+1 by omega,walk,h]
      exact ih a'
end BB6.H452.ShortRail
