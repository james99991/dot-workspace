import F321HFReverseOffset

set_option maxHeartbeats 450000
namespace BB6.F321

def hfBlockBits : HFBlock → List Bool
  | .high n => List.replicate n false
  | .far n => List.replicate (2*n) true

def hfBitValue : List Bool → Nat
  | [] => 0
  | false::rest => hfBitValue rest
  | true::rest => 2^rest.length+hfBitValue rest

def hfPrependBlockBits (old : List Bool) (b : HFBlock) : List Bool :=
  hfBlockBits b++old

/-- Two ones for each Far move and one zero for each High move,
in forward order, while the actual input block list is reversed. -/
def hfForwardBits (bs : List HFBlock) : List Bool :=
  bs.foldl hfPrependBlockBits []

private theorem hfBitAppend (a b : List Bool) :
    hfBitValue (a++b)=hfBitValue a*2^b.length+hfBitValue b := by
  induction a with
  | nil => simp [hfBitValue]
  | cons x rest ih =>
    cases x
    · simpa only [List.cons_append,hfBitValue] using ih
    · simp only [List.cons_append,hfBitValue,List.length_append,Nat.pow_add,ih,Nat.add_mul]
      omega

private theorem hfZeros (n : Nat) : hfBitValue (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,hfBitValue] using ih

private theorem hfOnes (n : Nat) : hfBitValue (List.replicate n true)=2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,hfBitValue,List.length_replicate,Nat.pow_succ,ih]
    have H : 1≤2^n := Nat.pow_pos (by decide)
    omega

private theorem hfPushEncodesBits (l : HFReverseLedger) (bits : List Bool)
    (alpha : l.alpha=hfBitValue bits) (delta : l.delta=2^bits.length)
    (b : HFBlock) :
    (hfReversePush l b).alpha=hfBitValue (hfPrependBlockBits bits b) ∧
    (hfReversePush l b).delta=2^(hfPrependBlockBits bits b).length := by
  unfold hfPrependBlockBits
  rw [hfBitAppend,List.length_append,Nat.pow_add]
  cases b with
  | high n =>
    simp only [hfReversePush,hfBlockBits,hfZeros,Nat.zero_mul,Nat.zero_add,List.length_replicate]
    exact ⟨alpha,by rw [delta]⟩
  | far n =>
    simp only [hfReversePush,hfBlockBits,hfOnes,List.length_replicate]
    rw [Nat.pow_mul]
    change l.alpha+l.delta*(4^n-1)=(4^n-1)*2^bits.length+hfBitValue bits ∧
      4^n*l.delta=4^n*2^bits.length
    rw [alpha,delta,Nat.mul_comm (4^n-1),Nat.add_comm (hfBitValue bits)]
    exact ⟨rfl,rfl⟩

private theorem hfFoldEncodesBits (bs : List HFBlock) (l : HFReverseLedger) (bits : List Bool)
    (alpha : l.alpha=hfBitValue bits) (delta : l.delta=2^bits.length) :
    (bs.foldl hfReversePush l).alpha=hfBitValue (bs.foldl hfPrependBlockBits bits) ∧
    (bs.foldl hfReversePush l).delta=2^(bs.foldl hfPrependBlockBits bits).length := by
  induction bs generalizing l bits with
  | nil => exact ⟨alpha,delta⟩
  | cons b rest ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have H := hfPushEncodesBits l bits alpha delta b
    exact ih _ _ H.1 H.2

/-- The two principal reverse coefficients are precisely the binary
value and width denominator of the forward branch word. -/
theorem hfReverseBitsExact (bs : List HFBlock) :
    (hfReverseFold bs).alpha=hfBitValue (hfForwardBits bs) ∧
    (hfReverseFold bs).delta=2^(hfForwardBits bs).length :=
  hfFoldEncodesBits bs hfReverseSeed [] rfl rfl

theorem hfReverseBinaryEnvelope {bs : List HFBlock} {s t : Nat × Nat}
    (R : HFReverseRun bs t s) :
    let bits := hfForwardBits bs
    hfD t+hfBitValue bits*hfSum s≤2^bits.length*(hfD s+2) ∧
      2^bits.length*hfD s≤hfD t+hfBitValue bits*hfSum s+2^bits.length := by
  have E := hfReverseCenteredEnvelope R
  change hfD t+(hfReverseFold bs).alpha*hfSum s≤(hfReverseFold bs).delta*(hfD s+2) ∧
    (hfReverseFold bs).delta*hfD s≤hfD t+(hfReverseFold bs).alpha*hfSum s+(hfReverseFold bs).delta at E
  rwa [(hfReverseBitsExact bs).1,(hfReverseBitsExact bs).2] at E

#print axioms hfReverseBitsExact
#print axioms hfReverseBinaryEnvelope
end BB6.F321
