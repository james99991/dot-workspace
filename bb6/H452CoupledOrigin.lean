import H452ShortRailGate

namespace BB6.H452.CoupledOrigin
open BB6.H452.Backward BB6.H452.ShortOriginTransport
open BB6.H452.GateTileOrigin
open BB6.H452.DeepGate.Origin.L111 (cShort)

def LeftTiles (T : Int → Bool) (n : Nat) : Prop :=
  ∀ j : Nat, j<n → LeftSeven (fun i => T (i-7*(j : Int)))

/-- Both tape halves and the exact clock across a chain of backward long tiles. -/
structure LongChain (j : Nat) (u s : Cfg) : Prop where
  leftTiles : LeftTiles u.tape j
  leftTail : ∀ i ≤ 0, u.tape (i-7*(j : Int)) = s.tape i
  rightTail : ∀ i ≥ 1, u.tape i = s.tape (i+7*(j : Int))
  clock : BB6.H452.ShortRail.walk (7*j) u = some s

private theorem unit {u s : Cfg} (h : LeftSeven u.tape)
    (r : ∀ i ≥ 1, u.tape i=s.tape (i+7)) (l : ∀ i ≤ 0, u.tape (i-7)=s.tape i)
    (clock : BB6.H452.DeepGate.Origin.L111.walk 7 u = some s) : LongChain 1 u s := by
  refine ⟨?_,?_,?_,clock⟩
  · intro j hj
    have e : j=0 := by omega
    simpa [e] using h
  · simpa using l
  · simpa using r

private theorem push {j : Nat} {u mid s : Cfg} (older : LongChain 1 u mid)
    (newer : LongChain j mid s) : LongChain (j+1) u s := by
  constructor
  · intro k hk
    cases k with
    | zero => exact older.leftTiles 0 (by decide)
    | succ k =>
      have h := newer.leftTiles k (by omega)
      have e (i : Int) (hi : i≤0) :
          u.tape (i-7*((k+1 : Nat) : Int)) = mid.tape (i-7*(k : Int)) := by
        have h' := older.leftTail (i-7*(k : Int)) (by omega)
        rwa [show i-7*((k+1 : Nat) : Int)=i-7*(k : Int)-7*(1 : Int) by omega]
      exact ⟨(e 0 (by decide)).trans h.1,(e (-1) (by decide)).trans h.2.1,
        (e (-2) (by decide)).trans h.2.2.1,(e (-3) (by decide)).trans h.2.2.2.1,
        (e (-4) (by decide)).trans h.2.2.2.2.1,(e (-5) (by decide)).trans h.2.2.2.2.2.1,
        (e (-6) (by decide)).trans h.2.2.2.2.2.2⟩
  · intro i hi
    have e := older.leftTail (i-7*(j : Int)) (by omega)
    rw [show i-7*((j+1 : Nat) : Int) = i-7*(j : Int)-7*(1 : Int) by omega]
    exact e.trans (newer.leftTail i hi)
  · intro i hi
    have e := older.rightTail i hi
    rw [e,newer.rightTail _ (by omega)]
    congr 1 <;> omega
  · have e := BB6.H452.ShortRail.walkJoin older.clock newer.clock
    rwa [show 7*1+7*j=7*(j+1) by omega] at e

/-- A short fork at an exact depth, retaining both original tails. -/
structure ShortAt (j : Nat) (v s : Cfg) : Prop where
  mode : patternHolds cShort v
  marker : v.tape 5=true
  shortLeft : ∀ i ≤ 0, v.tape (i-2-7*(j : Int))=s.tape i
  shortRight : ∀ i ≥ 5, v.tape i=s.tape (i+2+7*(j : Int))
  leftTiles : LeftTiles (fun i => v.tape (i-2)) j
  clock : BB6.H452.ShortRail.walk (6+7*j) v = some s

private theorem find {j : Nat} (n : Nat) {m s : Cfg} (r : Reach m)
    (head : CHeadSeven m) (chain : LongChain j m s) (tiles : Tiles m.tape n) :
    (∃ k, j ≤ k ∧ k < j+n ∧ ∃ v, Reach v ∧ ShortAt k v s) ∨
    (∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (j+n) u s) := by
  induction n generalizing j m with
  | zero => exact Or.inr ⟨m,r,head,chain⟩
  | succ n ih =>
    have t : Tile m.tape 0 := by simpa using tiles 0 (by omega)
    obtain ⟨u,hu,⟨p,h,l,rr,w⟩|⟨seven,rr,l,w⟩⟩ := peelOneBoth r head.1 t
    · refine Or.inl ⟨j,by omega,by omega,u,hu,p,h,?_,?_,?_,?_⟩
      · intro i hi
        rw [show i-2-7*(j : Int)=i-7*(j : Int)-2 by omega,l _ (by omega),chain.leftTail i hi]
      · intro i hi
        rw [rr i hi,chain.rightTail _ (by omega)]
      · intro k hk
        have frame := chain.leftTiles k hk
        exact ⟨(l _ (by omega)).trans frame.1,(l _ (by omega)).trans frame.2.1,
          (l _ (by omega)).trans frame.2.2.1,(l _ (by omega)).trans frame.2.2.2.1,
          (l _ (by omega)).trans frame.2.2.2.2.1,(l _ (by omega)).trans frame.2.2.2.2.2.1,
          (l _ (by omega)).trans frame.2.2.2.2.2.2⟩
      · exact BB6.H452.ShortRail.walkJoin w chain.clock
    · have C := push (unit seven.2 rr l w) chain
      rcases ih hu seven C (tilesAfterOne tiles rr) with ⟨k,h1,h2,v,hv,S⟩|⟨v,hv,head',S⟩
      · exact Or.inl ⟨k,by omega,by omega,v,hv,S⟩
      · exact Or.inr ⟨v,hv,head',by simpa only [show j+1+n=j+(n+1) by omega] using S⟩

theorem coupledOrigin (n : Nat) {s : Cfg} (r : Reach s) (arm : AtGateArm s)
    (tiles : Tiles s.tape (n+1)) :
    (∃ j, 1 ≤ j ∧ j < n+1 ∧ ∃ u, Reach u ∧ ShortAt j u s) ∨
    (∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s) := by
  obtain ⟨u,hu,h,rr,l,w⟩ := gateFirstPeelBoth r arm
  rcases find n hu h (unit h.2 rr l w) (tilesAfterOne tiles rr) with X|Y
  · exact Or.inl (by simpa only [Nat.add_comm] using X)
  · exact Or.inr (by simpa only [Nat.add_comm] using Y)

open BB6.H452.ShortRail (Stream rail target)

theorem exactRail {j : Nat} {s v : Cfg} (positive : 1 ≤ j) (rv : Reach v) (h : ShortAt j v s) :
    ∃ L R : Stream, Reach (rail 1 1 L R) ∧ v = target 3 L R ∧
      (∀ i : Nat, L i=v.tape (-(i : Int)-6)) ∧
      (∀ i : Nat, R i=s.tape ((i : Int)+7+7*(j : Int))) ∧
      (∀ i : Nat, L (7*j-4+i)=s.tape (-(i : Int))) ∧
      BB6.H452.ShortRail.walk (13+7*j) (rail 1 1 L R) = some s := by
  obtain ⟨k,L,R,_,E⟩ := BB6.H452.ShortRail.canonicalShort rv h.mode h.marker
  have B := (h.leftTiles 0 (by omega)).2.2.2.1
  change v.tape (-3-7*(0 : Int)-2)=false at B
  have F : v.tape (-5)=false := B
  cases k with
  | succ k =>
    rw [E] at F
    change true=false at F
    cases F
  | zero =>
    have RL (i : Nat) : L i = v.tape (-(i : Int)-6) := by
      rw [E,show -(i : Int)-6=-((i+6 : Nat) : Int) by omega]
      dsimp only [target, BB6.H452.ShortRail.cfg]
      rw [BB6.H452.ShortRail.tapeLeft]
      rfl
    have RR (i : Nat) : R i = v.tape ((i : Int)+5) := by
      rw [E,show (i : Int)+5=((i+4 : Nat) : Int)+1 by omega]
      dsimp only [target, BB6.H452.ShortRail.cfg]
      rw [BB6.H452.ShortRail.tapeRight]
      rfl
    have root : Reach (target 3 L R) := E ▸ rv
    obtain ⟨P,W⟩ := BB6.H452.ShortRail.shortRail 0 L R
    have start := P.mp root
    have w : BB6.H452.ShortRail.walk 7 (rail 1 1 L R) = some v := by rw [E]; exact W
    refine ⟨L,R,start,E,RL,?_,?_,?_⟩
    · intro i
      rw [RR,h.shortRight _ (by omega)]
      congr 1 <;> omega
    · intro i
      rw [RL]
      rw [show -((7*j-4+i : Nat) : Int)-6 = -(i : Int)-2-7*(j : Int) by omega]
      exact h.shortLeft _ (by omega)
    · have C := BB6.H452.ShortRail.walkJoin w h.clock
      simpa only [show 7+(6+7*j)=13+7*j by omega] using C

def EntrancePrefix (L : Stream) (j : Nat) : Prop :=
  L 0=true ∧ L 1=true ∧ L 2=false ∧
  ∀ k : Nat, k+1<j → LeftSeven (fun i => L (3+7*k+(-i).toNat))

theorem entrancePrefix {j : Nat} {s v : Cfg} {L : Stream} (h : ShortAt j v s) (pos : 1 ≤ j)
    (link : ∀ i : Nat, L i=v.tape (-(i : Int)-6)) : EntrancePrefix L j := by
  have P := h.leftTiles 0 (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [link]
    exact P.2.2.2.2.1
  · rw [link]
    exact P.2.2.2.2.2.1
  · rw [link]
    exact P.2.2.2.2.2.2
  · intro k hk
    have Q := h.leftTiles (k+1) hk
    have X (i : Int) (hi : i≤0) :
        L (3+7*k+(-i).toNat)=v.tape (i-7*((k+1 : Nat) : Int)-2) := by
      rw [link]
      congr 1 <;> omega
    exact ⟨(X 0 (by decide)).trans Q.1,(X (-1) (by decide)).trans Q.2.1,
      (X (-2) (by decide)).trans Q.2.2.1,(X (-3) (by decide)).trans Q.2.2.2.1,
      (X (-4) (by decide)).trans Q.2.2.2.2.1,(X (-5) (by decide)).trans Q.2.2.2.2.2.1,
      (X (-6) (by decide)).trans Q.2.2.2.2.2.2⟩

/-- The short entrance is wholly determined by the original tape and the
branch depth, rather than arbitrary tails satisfying a fixed prefix. -/
theorem coupledRailOrigin (n : Nat) {s : Cfg} (r : Reach s) (arm : AtGateArm s)
    (tiles : Tiles s.tape (n+1)) :
    (∃ j, 1 ≤ j ∧ j < n+1 ∧ ∃ L R : Stream,
      Reach (rail 1 1 L R) ∧ EntrancePrefix L j ∧
      (∀ i : Nat, L (7*j-4+i)=s.tape (-(i : Int))) ∧
      (∀ i : Nat, R i=s.tape ((i : Int)+7+7*(j : Int))) ∧
      BB6.H452.ShortRail.walk (13+7*j) (rail 1 1 L R) = some s) ∨
    (∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s) := by
  rcases coupledOrigin n r arm tiles with ⟨j,lo,hi,v,rv,S⟩|h
  · obtain ⟨L,R,W,_,prefixEq,right,left,clock⟩ := exactRail lo rv S
    exact Or.inl ⟨j,lo,hi,L,R,W,entrancePrefix S lo prefixEq,left,right,clock⟩
  · exact Or.inr h

#print axioms coupledRailOrigin

#print axioms exactRail

#print axioms coupledOrigin
end BB6.H452.CoupledOrigin
