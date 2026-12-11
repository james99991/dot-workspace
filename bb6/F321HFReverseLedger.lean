import F321

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

inductive HFBlock where
  | high : Nat → HFBlock
  | far : Nat → HFBlock
  deriving Repr, DecidableEq

def hfSum (s : Nat × Nat) : Nat := s.1+s.2+5
def hfD (s : Nat × Nat) : Nat := s.2+3

/-- A block has all its exact counter guards and an exact endpoint.
An arbitrary block list is not taken to be a genuine trajectory. -/
def HFBlockReal (b : HFBlock) (src dst : Nat × Nat) : Prop :=
  match b with
  | .high n => (∀ j<n, highBlockGood src.1 src.2 j) ∧ run n src=some dst
  | .far n => (∀ j<n, farBlockGood src.1 src.2 j) ∧ run n src=some dst

/-- Blocks are listed **backward** from a fixed physical endpoint. -/
inductive HFReverseRun : List HFBlock → Nat × Nat → Nat × Nat → Prop
  | nil (s : Nat × Nat) : HFReverseRun [] s s
  | cons {block : HFBlock} {rest : List HFBlock} {src mid dst : Nat × Nat} :
      HFBlockReal block mid dst → HFReverseRun rest mid src →
      HFReverseRun (block::rest) dst src

structure HFReverseLedger where
  alpha : Nat
  beta : Nat
  delta : Nat
  sigma : Nat
  deriving Repr, DecidableEq

def hfReverseSeed : HFReverseLedger := ⟨0,0,1,0⟩

def hfReversePush (l : HFReverseLedger) (b : HFBlock) : HFReverseLedger :=
  match b with
  | .high n => ⟨l.alpha,l.beta,2^n*l.delta,l.sigma+n⟩
  | .far n =>
    let f := 4^n
    ⟨l.alpha+l.delta*(f-1),
      l.beta+l.delta*((f-1)*l.sigma+6*n*f),
      f*l.delta,l.sigma+6*n⟩

def hfReverseFold (bs : List HFBlock) : HFReverseLedger :=
  bs.foldl hfReversePush hfReverseSeed

def HFReverseIdentity (T X : Nat) (l : HFReverseLedger) (s : Nat × Nat) : Prop :=
  hfSum s+l.sigma=T ∧ l.delta*hfD s+l.beta=X+l.alpha*T

theorem hfHighBlockEdges {n : Nat} {s t : Nat × Nat}
    (b : HFBlockReal (.high n) s t) :
    hfSum s+n=hfSum t ∧ hfD t=2^n*hfD s := by
  rcases s with ⟨a,d⟩
  rcases t with ⟨A,D⟩
  obtain ⟨good,out⟩ := b
  have H := highGuardBlock n a d good
  dsimp only at H
  rw [out] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  have p := Nat.mul_le_mul_left (d+3) (show 1≤2^n from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at p
  unfold hfSum hfD
  dsimp only
  rw [Nat.mul_comm (2^n)]
  omega

private theorem hfFarBlockRawEdges {n : Nat} {s t : Nat × Nat}
    (b : HFBlockReal (.far n) s t) :
    hfSum s+6*n=hfSum t ∧ t.1+2=4^n*(s.1+2) := by
  rcases s with ⟨a,d⟩
  rcases t with ⟨A,D⟩
  obtain ⟨good,out⟩ := b
  have H := farGuardBlock n a d good
  dsimp only at H
  rw [out] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  have p := Nat.mul_le_mul_left (a+2) (show 1≤4^n from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at p
  unfold hfSum
  dsimp only
  rw [Nat.mul_comm (4^n)]
  omega

private theorem farDivisionFree {a d A D f m T : Nat}
    (fPos : 1≤f) (first : A=f*a) (post : A+D=T) (pre : a+d+6*m=T) :
    f*d+6*m*f=D+(f-1)*T := by
  have F := Nat.sub_add_cancel fPos
  have E := congrArg (fun x : Nat => f*x) pre
  change f*(a+d+6*m)=f*T at E
  have O : f*T=T+(f-1)*T := by
    calc
      _ = ((f-1)+1)*T := by rw [F]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [O] at E
  clear fPos F O
  grind

/-- This form of the Far inverse has no hidden truncating division. -/
theorem hfFarBlockEdges {n : Nat} {s t : Nat × Nat}
    (b : HFBlockReal (.far n) s t) :
    hfSum s+6*n=hfSum t ∧
      4^n*hfD s+6*n*4^n=hfD t+(4^n-1)*hfSum t := by
  have H := hfFarBlockRawEdges b
  refine ⟨H.1,?_⟩
  apply farDivisionFree (a:=s.1+2) (A:=t.1+2)
    (Nat.pow_pos (by decide : 0<(4:Nat))) H.2
  · unfold hfD hfSum
    omega
  · unfold hfD hfSum at *
    omega

private theorem hfReverseHighSound {T X n : Nat} {l : HFReverseLedger} {s t : Nat × Nat}
    (H : hfSum s+n=hfSum t) (D : hfD t=2^n*hfD s)
    (L : HFReverseIdentity T X l t) :
    HFReverseIdentity T X (hfReversePush l (.high n)) s := by
  obtain ⟨M,R⟩ := L
  change hfSum s+(l.sigma+n)=T ∧ (2^n*l.delta)*hfD s+l.beta=X+l.alpha*T
  refine ⟨by omega,?_⟩
  rw [Nat.mul_comm (2^n) l.delta,Nat.mul_assoc,←D]
  exact R

private theorem inverseFarLinear {T X db da oldSum ds al be si f n : Nat}
    (M : oldSum+si=T) (R : ds*da+be=X+al*T)
    (D : f*db+6*n*f=da+(f-1)*oldSum) :
    (f*ds)*db+(be+ds*((f-1)*si+6*n*f))=X+(al+ds*(f-1))*T := by
  have E := congrArg (fun x : Nat => ds*x) D
  have S := congrArg (fun x : Nat => (ds*(f-1))*x) M
  change ds*(f*db+6*n*f)=ds*(da+(f-1)*oldSum) at E
  change ds*(f-1)*(oldSum+si)=ds*(f-1)*T at S
  clear D M
  grind

private theorem hfReverseFarSound {T X n : Nat} {l : HFReverseLedger} {s t : Nat × Nat}
    (M : hfSum s+6*n=hfSum t)
    (D : 4^n*hfD s+6*n*4^n=hfD t+(4^n-1)*hfSum t)
    (L : HFReverseIdentity T X l t) :
    HFReverseIdentity T X (hfReversePush l (.far n)) s := by
  obtain ⟨S,R⟩ := L
  change hfSum s+(l.sigma+6*n)=T ∧ _
  exact ⟨by omega,inverseFarLinear S R D⟩

theorem hfReverseFoldSoundAux {T X : Nat} {bs : List HFBlock} {s t : Nat × Nat}
    (exec : HFReverseRun bs t s) (l : HFReverseLedger)
    (L : HFReverseIdentity T X l t) :
    HFReverseIdentity T X (bs.foldl hfReversePush l) s := by
  induction exec generalizing l with
  | nil s => exact L
  | @cons b rest src mid dst one tail ih =>
    rw [List.foldl_cons]
    apply ih
    cases b with
    | high n =>
      have E := hfHighBlockEdges one
      exact hfReverseHighSound E.1 E.2 L
    | far n =>
      have E := hfFarBlockEdges one
      exact hfReverseFarSound E.1 E.2 L

/-- Exact guarded provenance implies the division-free scalar ledger,
for every finite word in High/Far blocks. -/
theorem hfReverseFoldSound {bs : List HFBlock} {s t : Nat × Nat}
    (exec : HFReverseRun bs t s) :
    HFReverseIdentity (hfSum t) (hfD t) (hfReverseFold bs) s := by
  apply hfReverseFoldSoundAux exec
  unfold HFReverseIdentity hfReverseSeed
  simp

def HFReverseBounds (l : HFReverseLedger) : Prop :=
  l.alpha+1≤l.delta ∧ l.beta≤l.sigma*l.delta

private theorem hfReverseHighBounds (l : HFReverseLedger) (n : Nat)
    (B : HFReverseBounds l) : HFReverseBounds (hfReversePush l (.high n)) := by
  rcases B with ⟨α,β⟩
  change l.alpha+1≤2^n*l.delta ∧ l.beta≤(l.sigma+n)*(2^n*l.delta)
  have D := Nat.mul_le_mul_right l.delta (show 1≤2^n from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at D
  exact ⟨Nat.le_trans α D,Nat.le_trans β (Nat.mul_le_mul (Nat.le_add_right _ _) D)⟩

private theorem hfReverseFarBounds (l : HFReverseLedger) (n : Nat)
    (B : HFReverseBounds l) : HFReverseBounds (hfReversePush l (.far n)) := by
  rcases B with ⟨α,β⟩
  let f : Nat := 4^n
  have fp : 1≤f := Nat.pow_pos (by decide)
  have E := Nat.sub_add_cancel fp
  change l.alpha+l.delta*(f-1)+1≤f*l.delta ∧
    l.beta+l.delta*((f-1)*l.sigma+6*n*f)≤(l.sigma+6*n)*(f*l.delta)
  constructor
  · calc
      _ ≤ l.delta+l.delta*(f-1) := by omega
      _ = l.delta*(1+(f-1)) := by rw [Nat.mul_add,Nat.mul_one]
      _ = f*l.delta := by rw [Nat.add_comm 1,E,Nat.mul_comm]
  · have L := congrArg (fun x : Nat => x*(l.sigma*l.delta)) E
    change (f-1+1)*(l.sigma*l.delta)=f*(l.sigma*l.delta) at L
    grind

theorem hfReversePushBounds (l : HFReverseLedger) (b : HFBlock)
    (B : HFReverseBounds l) : HFReverseBounds (hfReversePush l b) := by
  cases b with
  | high n => exact hfReverseHighBounds l n B
  | far n => exact hfReverseFarBounds l n B

theorem hfReverseFoldBoundsAux (bs : List HFBlock) (l : HFReverseLedger)
    (B : HFReverseBounds l) : HFReverseBounds (bs.foldl hfReversePush l) := by
  induction bs generalizing l with
  | nil => exact B
  | cons head tail ih =>
    exact ih _ (hfReversePushBounds l head B)

theorem hfReverseFoldBounds (bs : List HFBlock) : HFReverseBounds (hfReverseFold bs) :=
  hfReverseFoldBoundsAux bs hfReverseSeed (by unfold HFReverseBounds hfReverseSeed; decide)

#print axioms hfReverseFoldSound
#print axioms hfReverseFoldBounds
end BB6.F321
