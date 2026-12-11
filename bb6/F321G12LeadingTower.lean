import F321HFLeadingTowerDual

set_option maxHeartbeats 600000
namespace BB6.F321

def hfTowerD (C : Int) (q : Nat) : Int :=
  8456175616+3171201028*C*(q:Int)

def hfTowerW (tail : List HFBlock) (h m : Nat) : Int :=
  let l := hfReverseFold tail
  12684804112*(hfComplement tail*((l.sigma:Int)+6*(m:Int))+(l.beta:Int)-
    (l.delta:Int)*(l.sigma:Int)) - 3171265541*(h:Int)-3176666228

private theorem g12TowerFirstCast {h v U W : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60)
    (M : 12*v+W+3*h+27=8*2^h) :
    12684804112*((v:Int)+2)+3171265541*(h:Int)+3176666228=
      8456175616*(2:Int)^h := by
  have P := scaleCastMass M
  have W' := twoFarLinearW (scaleCastU hu) (scaleCastW e)
  have E := congrArg (fun x : Int => 3171201028*x) P
  change 3171201028*(12*((v:Int)+2)+(W:Int)+3*(h:Int)+3)=3171201028*(8*(2:Int)^h) at E
  clear hu e M P
  grind

private theorem g12TowerEliminate {h m q : Nat} {tail : List HFBlock} {K A V D : Int}
    (depth : 4*D=(q:Int)*(2:Int)^h)
    (Vlin : 12684804112*V+3171265541*(h:Int)+3176666228=8456175616*(2:Int)^h)
    (loc : let l := hfReverseFold tail
      K*A=V+hfComplement tail*(D+(l.sigma:Int)+6*(m:Int))+
        (l.beta:Int)-(l.delta:Int)*(l.sigma:Int)) :
    K*(12684804112*A)=hfTowerD (hfComplement tail) q*(2:Int)^h+hfTowerW tail h m := by
  dsimp only at loc
  have E := congrArg (fun x : Int => 12684804112*x) loc
  have F := congrArg (fun x : Int => (3171201028*hfComplement tail)*x) depth
  unfold hfTowerD hfTowerW
  dsimp only
  clear loc depth
  grind

private theorem g12TowerDepth {h i c old : Nat} {s : Nat × Nat}
    (phase : c=1 ∨ c=2) (dep : i+2=h ∨ i+1=h)
    (H : HFBlockReal (.high i) (old,c) s) :
    ∃ q, (q=4 ∨ q=5 ∨ q=8 ∨ q=10) ∧ 4*hfD s=q*2^h := by
  have F := (hfHighBlockEdges H).2
  change hfD s=2^i*(c+3) at F
  rcases dep with low|high
  · have P : 2^h=2^i*4 := by rw [←low,Nat.pow_add] <;> rfl
    rcases phase with rfl|rfl
    · refine ⟨4,Or.inl rfl,?_⟩
      rw [F,P] <;> ac_rfl
    · refine ⟨5,Or.inr (Or.inl rfl),?_⟩
      rw [F,P] <;> ac_rfl
  · have P : 2^h=2^i*2 := by rw [←high,Nat.pow_succ]
    rcases phase with rfl|rfl
    · refine ⟨8,Or.inr (Or.inr (Or.inl rfl)),?_⟩
      rw [F,P]
      calc
        _ = (4*4)*(2^i) := by ac_rfl
        _ = (8*2)*(2^i) := rfl
        _ = _ := by ac_rfl
    · refine ⟨10,Or.inr (Or.inr (Or.inr rfl)),?_⟩
      rw [F,P]
      calc
        _ = (4*5)*(2^i) := by ac_rfl
        _ = (10*2)*(2^i) := rfl
        _ = _ := by ac_rfl

theorem nineG12LeadingTowerLedger {h p U W old c i v y m : Nat}
    {tail : List HFBlock} {s : Nat×Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (phase : c=1 ∨ c=2) (dep : i+2=h ∨ i+1=h)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) (v,y) s) :
    ∃ q, (q=4 ∨ q=5 ∨ q=8 ∨ q=10) ∧ 4*hfD s=q*2^h ∧
      let C := hfComplement tail
      let w := (hfForwardBits tail).length+2*m
      ((2:Int)^w-C)*(12684804112*((s.1:Int)+2))=
        hfTowerD C q*(2:Int)^h+hfTowerW tail h m := by
  obtain ⟨q,qr,dep⟩ := g12TowerDepth phase dep H
  have E := congrArg (fun n : Nat => (n:Int)) dep
  simp only [Int.natCast_mul,Int.natCast_pow] at E
  exact ⟨q,qr,dep,g12TowerEliminate E (g12TowerFirstCast hu e (nineG12MiddleMass pFrom pm e))
    (hfLeadingTowerBitLedger R)⟩

private theorem g12LeadingFarWidth {h m : Nat} {tail : List HFBlock} {s t : Nat×Nat}
    (cap : hfSum t<3*2^h)
    (R : HFReverseRun (tail++[.far m]) t s) : 2*m≤h := by
  obtain ⟨mid,L,F⟩ := hfReverseSplit R
  obtain ⟨G,Q⟩ := hfReverseSingle F
  have K := farGuardBlock m s.1 s.2 G
  dsimp only at K
  rw [Q] at K
  simp only [Option.some.injEq] at K
  have f1 : 1≤(4:Nat)^m := Nat.pow_pos (by decide)
  have Y := Nat.mul_le_mul_left (s.1+2) f1
  rw [Nat.mul_one] at Y
  have J := congrArg Prod.fst K.2
  dsimp only at J
  have V : mid.1+2=(s.1+2)*4^m := by omega
  have M := hfReverseSumLe L
  by_cases good : 2*m≤h
  · exact good
  · have C : h+1≤2*m := by omega
    have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) C
    rw [Nat.pow_succ,Nat.pow_mul] at P
    change 2^h*2≤4^m at P
    have A := Nat.mul_le_mul_right (4^m) (show 2≤s.1+2 by omega)
    rw [Nat.mul_comm (2^h) 2] at P
    unfold hfSum at M cap
    omega

/-- For an initial Far burst followed by any suffix of cost at most h,
the small-mass guard is automatic: the burst itself has width at most h. -/
theorem nineG12LeadingTowerPinDepth {h W c i old m : Nat} {tail : List HFBlock}
    {s t : Nat×Nat}
    (hh : 64≤h) (win : G12MassWindow h W (hfSum t)) (phase : c=1 ∨ c=2)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun (tail++[.far m]) t s)
    (mp : 0<m) (cost : (hfReverseFold tail).sigma≤h) :
    (i+2=h ∨ i+1=h) ∧ 2*m≤h := by
  have cap : hfSum t<3*2^h := by have U := win.upper; omega
  have w := g12LeadingFarWidth cap R
  have G := adjacentAncestryPower hh
  have f : (hfReverseFold (tail++[.far m])).sigma=(hfReverseFold tail).sigma+6*m := by
    rw [hfFoldAppendFar]; rfl
  have guard : 131072*(hfReverseFold (tail++[.far m])).sigma≤2^h := by omega
  exact ⟨nineG12PinDepthAllWords win phase mp H R guard,w⟩

#print axioms nineG12LeadingTowerLedger
#print axioms nineG12LeadingTowerPinDepth
end BB6.F321
