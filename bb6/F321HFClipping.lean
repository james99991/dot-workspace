import F321HFInterval
namespace BB6.F321

def hfClip (s : HFLedger) (b : HFBlock) (lo hi : Int) : Int × Int :=
  match b with
  | .high => (max lo ((2*s.debit+s.T+2+2*s.slope-1)/(2*s.slope)),hi)
  | .far => (lo,min hi ((4*s.debit+s.T+3)/(4*s.slope)))

def hfClipWord (s : HFLedger) (bs : List HFBlock) (lo hi : Int) : Int × Int :=
  match bs with
  | [] => (lo,hi)
  | b::bs =>
    let p := hfClip s b lo hi
    hfClipWord (s.next b) bs p.1 p.2

theorem hfHighRounded (s : HFLedger) (A0 : Int) (S : 0<s.slope) :
    (2*s.debit+s.T+2+2*s.slope-1)/(2*s.slope) ≤ A0 ↔ s.permits A0 .high := by
  rw [Int.ediv_le_iff_le_mul (by omega : 0<2*s.slope),hfHighBound,Int.mul_comm A0]
  omega

theorem hfFarRounded (s : HFLedger) (A0 : Int) (S : 0<s.slope) :
    A0 ≤ (4*s.debit+s.T+3)/(4*s.slope) ↔ s.permits A0 .far := by
  rw [Int.le_ediv_iff_mul_le (by omega : 0<4*s.slope),hfFarBound,Int.mul_comm A0]

theorem hfClipIff (s : HFLedger) (b : HFBlock) (lo hi A0 : Int) (S : 0<s.slope) :
    let I := hfClip s b lo hi
    I.1≤A0 ∧ A0≤I.2 ↔ (lo≤A0 ∧ A0≤hi) ∧ s.permits A0 b := by
  cases b with
  | high =>
    simp only [hfClip,Int.max_le,hfHighRounded s A0 S]
    exact ⟨fun ⟨⟨l,p⟩,h⟩ => ⟨⟨l,h⟩,p⟩,fun ⟨⟨l,h⟩,p⟩ => ⟨⟨l,p⟩,h⟩⟩
  | far =>
    simp only [hfClip,Int.le_min,hfFarRounded s A0 S]
    exact ⟨fun ⟨l,h,p⟩ => ⟨⟨l,h⟩,p⟩,fun ⟨⟨l,h⟩,p⟩ => ⟨l,h,p⟩⟩

theorem hfClipWordIff (bs : List HFBlock) (s : HFLedger) (lo hi A0 : Int) (S : 0<s.slope) :
    let I := hfClipWord s bs lo hi
    I.1≤A0 ∧ A0≤I.2 ↔ (lo≤A0 ∧ A0≤hi) ∧ s.admits A0 bs := by
  induction bs generalizing s lo hi with
  | nil => simp [hfClipWord,HFLedger.admits]
  | cons b bs ih =>
    have S' : 0<(s.next b).slope := by
      cases b <;> simp [HFLedger.next] <;> omega
    simp only [hfClipWord,HFLedger.admits]
    have J := ih (s.next b) (hfClip s b lo hi).1 (hfClip s b lo hi).2 S'
    have K := hfClipIff s b lo hi A0 S
    dsimp only at J K ⊢
    rw [J,K]
    exact ⟨fun ⟨⟨d,p⟩,r⟩ => ⟨d,p,r⟩,fun ⟨d,p,r⟩ => ⟨⟨d,p⟩,r⟩⟩

#print axioms hfClipWordIff
end BB6.F321
