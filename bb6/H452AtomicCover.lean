import H452AtomicInverse
namespace BB6.H452.AtomicCover
open BB6.H452.Backward BB6.H452.ShortRail BB6.H452.MixedTile BB6.H452.AtomicInverse

def pref : List Bool → Stream → Stream
  | [], R => R
  | b::w, R => b ::: pref w R

private theorem factor {G : Stream} {w : List Bool} (h : LeftPrefixOdd G w) :
    ∃ T : Stream, G=pref w T ∧ LeftPrefixOdd T [] := by
  induction w generalizing G with
  | nil => exact ⟨G,rfl,h⟩
  | cons b w ih =>
    obtain ⟨T,E,hT⟩ := ih h.2
    have H := splitStream G
    rw [h.1] at H
    exact ⟨T,H.trans (congrArg (put b) E),hT⟩

private theorem factorIntro (w : List Bool) {T : Stream} (h : LeftPrefixOdd T []) :
    LeftPrefixOdd (pref w T) w := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ⟨rfl,ih⟩

def gate2 (L : Stream) : Stream := true ::: true ::: false ::: false ::: L
def gate3 (L : Stream) : Stream := true ::: true ::: true ::: false ::: false ::: L
def Gate (G : Stream) : Prop :=
  (∃ L, G = gate2 L ∧ LeftPrefixOdd L []) ∨ (∃ L, G = gate3 L ∧ LeftPrefixOdd L [])

theorem gateFromOdd (G : Stream)
    (h : LeftPrefixOdd G [true,true,false,false] ∨ LeftPrefixOdd G [true,true,true,false,false]) :
    Gate G := by
  rcases h with h|h
  · exact Or.inl (factor h)
  · exact Or.inr (factor h)

theorem gateToOdd (G : Stream) (h : Gate G) :
    LeftPrefixOdd G [true,true,false,false] ∨ LeftPrefixOdd G [true,true,true,false,false] := by
  rcases h with ⟨L,rfl,h⟩|⟨L,rfl,h⟩
  · exact Or.inl (factorIntro [true,true,false,false] h)
  · exact Or.inr (factorIntro [true,true,true,false,false] h)

private theorem wordHead (G : Stream) (hg : Gate G) (U : List TileKind) :
    ∃ b X, readWord U G = (true ::: true ::: b ::: X) := by
  cases U with
  | nil =>
    rcases hg with ⟨L,rfl,_⟩|⟨L,rfl,_⟩
    · exact ⟨false,false ::: L,rfl⟩
    · exact ⟨true,false ::: false ::: L,rfl⟩
  | cons t U =>
    cases t
    · exact ⟨true,false ::: readWord U G,rfl⟩
    · exact ⟨false,readWord U G,rfl⟩

private theorem suffixFinite {s : Cfg} (h : Reach s) :
    ∃ n : Nat, ∀ i : Int, (n : Int) ≤ i → s.tape i = false := by
  induction h with
  | initial => exact ⟨0,fun _ _ => rfl⟩
  | @next s t r w ih =>
    obtain ⟨n,hn⟩ := ih
    rcases s with ⟨q,T⟩
    cases iv : instruction q (T 0) with
    | none => simp [step,iv] at w
    | some v =>
      obtain ⟨b,d,q'⟩ := v
      have hd : d=1 ∨ d=-1 := by cases q <;> cases bits : T 0 <;> simp [instruction,bits] at iv <;> omega
      simp only [step,iv,Option.map_some,Option.some.injEq] at w
      subst t
      refine ⟨n+2,fun i hi => ?_⟩
      change moved d b T i=false
      have en : i+d ≠ 0 := by rcases hd with z|z <;> omega
      have eb : (n : Int) ≤ i+d := by rcases hd with z|z <;> omega
      exact (ite_eq_right en).trans (hn _ eb)

private theorem streamBound {q : Mode} {L R : Stream} (hr : Reach (cfg q L R)) :
    ∃ n : Nat, ∀ i ≥ n, R i = false := by
  obtain ⟨n,hn⟩ := suffixFinite hr
  refine ⟨n,?_⟩
  intro i hi
  rw [← tapeRight L R i]
  exact hn ((i : Int)+1) (by omega)

private theorem writeShift (k : TileKind) (R : Stream) (i : Nat) :
    writeTile k R (i+cost k)=R i := by cases k <;> rfl

def Earlier (G : Stream) : Prop :=
  (∃ L R, G=gate2 L ∧ Reach (shortOrigin (false ::: L) R)) ∨
  (∃ (U : List TileKind) (R : Stream), Reach (shortOrigin (readWord U G) R))

private theorem shortChoice (G : Stream) (hg : Gate G) (U : List TileKind) (X R : Stream)
    (E : readWord U G = (true ::: true ::: false ::: X))
    (hr : Reach (shortOrigin X R)) : Earlier G := by
  cases U with
  | nil =>
    rcases hg with ⟨L,H,_⟩|⟨L,H,_⟩
    · have eq : X = (false ::: L) := by
        funext i
        have v := congrFun E (i+3)
        change G (i+3) = X i at v
        rw [H] at v
        exact v.symm
      exact Or.inl ⟨L,R,H,eq ▸ hr⟩
    · have F := congrFun E 2
      change G 2 = false at F
      rw [H] at F
      cases F
  | cons t U =>
    cases t with
    | A =>
      have F := congrFun E 2
      change true=false at F
      cases F
    | B =>
      have eq : X = readWord U G := by
        funext i
        exact (congrFun E (i+3)).symm
      exact Or.inr ⟨U,R,eq ▸ hr⟩

theorem originWithBound (G : Stream) (hg : Gate G) (n : Nat) (U : List TileKind) (R : Stream)
    (bound : ∀ i ≥ n, R i=false) (hr : Reach (cfg .C (readWord U G) R)) : Earlier G := by
  obtain ⟨b,X,E⟩ := wordHead G hg U
  have H : Reach (c11 b X R) := by simpa only [c11,← E] using hr
  cases inverse b X R H with
  | short S eq h =>
    subst b
    exact shortChoice G hg U X S E h
  | long k Z h =>
    have pos : 1≤n := by
      cases n with
      | zero =>
        have f := bound 0 (by decide)
        cases k <;> cases f
      | succ n => omega
    have B : ∀ i ≥ n-1, (true ::: Z) i=false := by
      intro i hi
      rw [←writeShift k (true ::: Z) i]
      apply bound
      cases k <;> simp [cost] <;> omega
    have old : Reach (cfg .C (readWord (k::U) G) (true ::: Z)) := by
      rw [E.symm] at h
      exact h
    exact originWithBound G hg (n-1) (k::U) (true ::: Z) B old
termination_by n
decreasing_by omega

theorem necessary (G R : Stream) (hg : Gate G) (h : Reach (cfg .C G R)) : Earlier G := by
  obtain ⟨n,b⟩ := streamBound h
  exact originWithBound G hg n [] R b h

def C0Origins : Prop := ∃ G : Stream, Gate G ∧ Earlier G

/-- All five halt routes are equivalent to the two C0 source families.
This is a reachability criterion, not a verdict from blank. -/
theorem haltIffC0Origins : (∃ s, Reach s ∧ step s = none) ↔ C0Origins := by
  rw [literal_halt_iff_reachable_c_pair]
  constructor
  · rintro ⟨T,h,p⟩
    let G := stripLeft T
    let R := stripRight T
    have E : cfg .C G R = ⟨.C,T⟩ := restore ⟨.C,T⟩
    have g : Gate G := gateFromOdd G p
    exact ⟨G,g,necessary G R g (E.symm ▸ h)⟩
  · rintro ⟨G,hg,⟨L,R,E,r⟩|⟨U,R,r⟩⟩
    · have e : walk 3 (shortOrigin (false ::: L) R) = some (cfg .C (gate2 L) (true ::: R)) :=
        shortTile (false ::: false ::: L) R
      have out := walkReach r e
      rw [← E] at out
      refine ⟨(cfg .C G (true ::: R)).tape,out,?_⟩
      have Q : readsLeft (cfg .C G (true ::: R)).tape=G := by
        funext i
        exact tapeLeft G (true ::: R) i
      rw [Q]
      exact gateToOdd G hg
    · have e : walk 3 (shortOrigin (readWord U G) R) =
          some (cfg .C (readWord (.B::U) G) (true ::: R)) :=
        shortTile (false ::: readWord U G) R
      have out := walkReach (walkReach r e) (longWord (.B::U) G (true ::: R))
      refine ⟨(cfg .C G (writeWord (.B::U) (true ::: R))).tape,out,?_⟩
      have Q : readsLeft (cfg .C G (writeWord (.B::U) (true ::: R))).tape=G := by
        funext i
        exact tapeLeft G _ i
      rw [Q]
      exact gateToOdd G hg

#print axioms originWithBound
#print axioms haltIffC0Origins
end BB6.H452.AtomicCover
