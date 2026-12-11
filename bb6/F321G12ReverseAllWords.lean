import F321HFReverseMassBudget
import F321G12ReverseTerminal

set_option maxHeartbeats 450000
namespace BB6.F321

private theorem hfCanonicalEndsFar {bs : List HFBlock} {tag : Bool}
    (canonical : HFBackGroups bs tag) :
    ∃ tail m, 0<m ∧ bs=tail++[.far m] := by
  induction canonical with
  | @single m pos => exact ⟨[],m,pos,rfl⟩
  | @high n rest pos T ih =>
    obtain ⟨tail,m,mp,E⟩ := ih
    exact ⟨.high n::tail,m,mp,by simp [E]⟩
  | @far n rest pos T ih =>
    obtain ⟨tail,m,mp,E⟩ := ih
    exact ⟨.far n::tail,m,mp,by simp [E]⟩

private theorem hfCanonicalHasFar {g : Nat} {inner : List HFBlock}
    (canonical : HFBackGroups (.high g::inner) false) :
    0<hfFarCount inner := by
  have E := hfBackGroupCount canonical
  simp [hfHighGroups,hfFarCount] at E
  omega

private theorem hfCanonicalHighPositive {g : Nat} {inner : List HFBlock}
    (canonical : HFBackGroups (.high g::inner) false) : 0<g := by
  cases canonical with | high pos rest => exact pos

/-- All-word G12 certificate with the exact total-mass guard.
It pins the first High depth and produces the generated
moving inequality for the final High block without a Far-word cap. -/
theorem nineG12CanonicalAllWordsBound {h j p U W old c i g v y : Nat}
    {inner : List HFBlock} {s : Nat × Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (.high g::inner) (v,y) s)
    (canonical : HFBackGroups (.high g::inner) false)
    (small : 131072*(hfReverseFold (.high g::inner)).sigma≤2^h) :
    (i+2=h ∨ i+1=h) ∧ g<h ∧
    ∃ width ell q : Nat,
      (hfReverseFold inner).delta=4*2^width ∧ (hfReverseFold inner).alpha=3*ell ∧
      let L : Int := 3*(ell:Int)
      let D := hfGeneratedD ell width q
      let B := L^(h/g)*hfGeneratedW ell (hfReverseFold inner).beta h g
      L*(2:Int)^g+1≤D*(B+D)+B := by
  have win := g12ActualMiddleWindow hh hu pFrom mid e
  obtain ⟨tail,m,mp,E⟩ := hfCanonicalEndsFar canonical
  have R' : HFReverseRun (tail++[.far m]) (v,y) s := E ▸ R
  have small' : 131072*(hfReverseFold (tail++[.far m])).sigma≤2^h := E ▸ small
  have dep := nineG12PinDepthAllWords win phase mp H R' small'
  have cap : hfSum (v,y)<3*2^h := by
    have U := win.upper
    clear hu pFrom e
    omega
  have gh := hfHighLengthsLt R cap g (List.mem_cons_self)
  have mp := hfCanonicalHasFar canonical
  have gp := hfCanonicalHighPositive canonical
  exact ⟨dep,gh,nineG12GeneratedTerminalMovingBound hu pFrom mid.1 e phase dep H R mp gp
    (Nat.le_of_lt gh)⟩

#print axioms nineG12CanonicalAllWordsBound
end BB6.F321
