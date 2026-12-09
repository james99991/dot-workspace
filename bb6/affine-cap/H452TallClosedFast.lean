import H452TallClosedEndpoint
namespace BB6.H452

/-- A single pass through the retiring prefix. The power and current
left mark are carried along, so building the left spine never restarts
a traversal from the original tape head. -/
def tallLeftFold : Nat → Nat → List Nat → Nat → List (TokL × Nat) → Nat × List (TokL × Nat)
  | 0,_,_,a,T => (a,T)
  | _+1,_,[],a,T => (a,T)
  | k+1,q,w::rs,a,T =>
      tallLeftFold k (4*q) rs (w-q-1) ((.Z,0)::(.W,0)::(.Z,0)::(.W,a)::T)

private theorem tallLeftFoldShift (p : TallCutEntry) (k j : Nat)
    (K : j+k≤(p.head::p.rails).length) :
    tallLeftFold k (4^(j+1)) ((p.head::p.rails).drop j)
      (tallClosedA p j) (tallClosedLeft p j) =
    (tallClosedA p (j+k),tallClosedLeft p (j+k)) := by
  induction k generalizing j with
  | zero => simp [tallLeftFold]
  | succ k ih =>
    cases E : (p.head::p.rails).drop j with
    | nil =>
      have Sz := congrArg List.length E
      simp only [List.length_drop,List.length_nil] at Sz
      omega
    | cons w rs =>
      have A : tallClosedA p (j+1)=w-4^(j+1)-1 := by
        simp only [tallClosedA,E,List.headD_cons]
        omega
      have L : (p.head::p.rails).drop (j+1)=rs := by
        have E' := congrArg (List.drop 1) E
        simpa [List.drop_drop,Nat.add_comm] using E'
      have Q : 4^(j+1+1)=4*4^(j+1) := by
        rw [Nat.pow_succ,Nat.mul_comm]
      rw [tallLeftFold,← A,← L,← Q]
      change tallLeftFold k (4^(j+1+1)) (List.drop (j+1) (p.head::p.rails))
          (tallClosedA p (j+1)) (tallClosedLeft p (j+1)) = _
      rw [ih (j+1) (by omega),show j+1+k=j+(k+1) by omega]

theorem h452TallLeftSinglePass (k : Nat) (p : TallCutEntry)
    (K : k≤(p.head::p.rails).length) :
    tallLeftFold k 4 (p.head::p.rails) p.a p.suffix =
      (tallClosedA p k,tallClosedLeft p k) := by
  have E := tallLeftFoldShift p k 0 (by simpa using K)
  simpa [tallClosedA,tallClosedLeft] using E

def h452TallFastEndpoint (k : Nat) (p : TallCutEntry) : TallCutEntry :=
  let right := clockSweep (4^(k+1)-4) ((p.head::p.rails).drop k)
  let left := tallLeftFold k 4 (p.head::p.rails) p.a p.suffix
  ⟨p.time+(72*(4^p.rails.length-4^(p.rails.length-k))-11*k),
    left.1,right.headD 0,right.tail,left.2⟩

theorem h452TallFastEndpointEq (k : Nat) (p : TallCutEntry)
    (K : k≤(p.head::p.rails).length) :
    h452TallFastEndpoint k p=h452TallClosedEndpoint k p := by
  simp only [h452TallFastEndpoint,h452TallClosedEndpoint,h452TallLeftSinglePass k p K]

theorem h452TallFastExact (k : Nat) (p : TallCutEntry) (K : 0<k)
    (C : h452TallClosedCheck k (p.head::p.rails)=true) :
    h452TallFourthRun k p=some (h452TallFastEndpoint k p) := by
  have H := h452TallClosedExact k p K C
  have K' := ((h452TallClosedCheckIff _ _).mp C).1
  rwa [h452TallFastEndpointEq k p (by omega)]

#print axioms h452TallLeftSinglePass
#print axioms h452TallFastExact
end BB6.H452
