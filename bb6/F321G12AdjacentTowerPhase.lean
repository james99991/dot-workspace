import F321G12LeadingTowerPhase

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem g12PhaseTwoResidue {old : Nat} (r : CounterReach old 2) :
    (old+2)%4=0 ∧ (old+2)%16≠8 := by
  obtain ⟨k,u,_,E⟩ := authenticEvenSecondValuation r (by decide)
  have Z : old+2=4*(4^k*(2*u+1)) := by rw [E,Nat.pow_succ]; ac_rfl
  refine ⟨by rw [Z,Nat.mul_mod_right],?_⟩
  cases k with
  | zero =>
    simp only [Nat.zero_add,Nat.pow_one] at E
    omega
  | succ k =>
    rw [Nat.pow_succ,Nat.pow_succ] at E
    have K : old+2=16*(4^k*(2*u+1)) := by
      rw [E]
      rw [show (16:Nat)=4*4 by decide]
      ac_rfl
    rw [K,Nat.mul_mod_right]
    decide

private theorem g12AdjacentModSixteen {i h old m g v y : Nat} {s : Nat×Nat}
    (hm : h%16=12) (hi : i+1=h) (hlarge : 16≤i)
    (H : HFBlockReal (.high i) (old,2) s)
    (R : HFReverseRun [.high g,.far m] (v,y) s) (fm : 2≤m) (hg : 4≤g) :
    (old+2+6*m+g)%16=(v+2)%16 := by
  have R' : HFReverseRun ([.high g]++[.far m]) (v,y) s := R
  obtain ⟨mid,rh,rf⟩ := hfReverseSplit R'
  obtain ⟨Mi,Di⟩ := hfHighBlockEdges H
  obtain ⟨Mh,Dh⟩ := hfHighBlockEdges (hfReverseSingle rh)
  obtain ⟨Mf,_⟩ := hfFarBlockEdges (hfReverseSingle rf)
  obtain ⟨G,Q⟩ := hfReverseSingle rf
  have F := farGuardBlock m s.1 s.2 G
  dsimp only at F
  rw [Q] at F
  simp only [Option.some.injEq] at F
  have J := congrArg Prod.fst F.2
  dsimp only at J
  have Y := Nat.mul_le_mul_left (s.1+2) (show 1≤(4:Nat)^m from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at Y
  have M : mid.1+2=(s.1+2)*4^m := by omega
  obtain ⟨zi,ZI⟩ := scaleDvd (h:=i) (m:=4) (by omega)
  obtain ⟨zg,ZG⟩ := scaleDvd (h:=g) (m:=4) hg
  have ZF : (4:Nat)^m=16*4^(m-2) := by
    conv => lhs; rw [show m=2+(m-2) by omega,Nat.pow_add]
  rw [ZI] at Di
  rw [ZG] at Dh
  rw [ZF] at M
  have D0 : hfD s%16=0 := by
    change hfD s=(16*zi)*(2+3) at Di
    rw [Di,Nat.mul_assoc,Nat.mul_mod_right]
  have D1 : hfD (v,y)%16=0 := by rw [Dh,Nat.mul_assoc,Nat.mul_mod_right]
  have A1 : (mid.1+2)%16=0 := by
    rw [M,Nat.mul_comm (s.1+2),Nat.mul_assoc,Nat.mul_mod_right]
  clear G Q F J Y M ZI ZG ZF
  unfold hfD hfSum at *
  dsimp only at *
  omega

private theorem g12AdjCap {T P : Nat} (upper : 3*T<8*P) : T<3*P := by omega

private theorem g12AdjIndex {h j i : Nat} (hh : h=20892+32256*j)
    (hi : i+1=h) : h%64=28 ∧ h%16=12 ∧ 16≤i := by omega

private theorem g12AdjEndpoint {h p U W v : Nat}
    (N : U%64=17) (h64 : h%64=28) (E : p+h+23=U+4096*W)
    (M : p=4*v+6) : (v+2)%16=8 := by omega

private theorem g12AdjValConclusion {old m g v : Nat}
    (E : (old+2+6*m+g)%16=(v+2)%16)
    (F : (old+2)%4=0 ∧ (old+2)%16≠8)
    (V : (v+2)%16=8) : (6*m+g)%4=0 ∧ (6*m+g)%16≠0 := by omega

/-- Eliminates an infinite residue class of adjacent tower lengths,
for every G12 parameter, using the exact phase-two reset valuation. -/
theorem nineG12AdjacentTowerValuation {h j p U W old c i v y m g : Nat}
    {s : Nat×Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (reach : CounterReach v y) (phase : c=1 ∨ c=2) (oldR : CounterReach old c)
    (H : HFBlockReal (.high i) (old,c) s)
    (R : HFReverseRun [.high g,.far m] (v,y) s)
    (mp : 3≤m) (even : g%2=0) (hg : 4≤g) :
    (6*m+g)%4=0 ∧ (6*m+g)%16≠0 := by
  have win := g12ActualMiddleWindow hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e
  have cap := g12AdjCap win.upper
  have gh := hfHighLengthsLt R cap g List.mem_cons_self
  have cost : (hfReverseFold [.high g]).sigma≤h := by
    change 0+g≤h
    simpa only [Nat.zero_add] using Nat.le_of_lt gh
  have re : (hfForwardBits [.high g]).length%2=0 := by
    rw [hfBinaryWidth]
    simpa [hfHighTotal,hfFarCount] using even
  have R' : HFReverseRun ([.high g]++[.far m]) (v,y) s := R
  obtain ⟨hi,c2,_,_⟩ := nineG12LargeLeadingEvenPhase hh hu pFrom mid e reach phase H R' mp re cost
  subst c
  have N := nineUres hh hu
  obtain ⟨h64,h16,i16⟩ := g12AdjIndex hh hi
  have V := g12AdjEndpoint N h64 pFrom mid.1
  have E := g12AdjacentModSixteen h16 hi i16 H R (Nat.le_trans (by decide : 2≤3) mp) hg
  have F := g12PhaseTwoResidue oldR
  exact g12AdjValConclusion E F V

#print axioms nineG12AdjacentTowerValuation
end BB6.F321
