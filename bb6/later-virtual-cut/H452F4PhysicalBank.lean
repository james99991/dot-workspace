import H452F4LaterD2ThroughBank
import H452D2QuarterToF4
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem bH452LaterD2ThroughSecondBankFromPhysicalQuarters {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+4≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Wire : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-60*4^(j+13+r)
            +76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V WirePay Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452SecondBankGoal n j x WirePay Carry := by
  have H0 := h452RawAnchorPhysical g l
  apply bH452LaterD2ThroughSecondBankFromQuarters j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y (H0.1.mpr G) (H0.2.mpr F) Mark YP _ _ _ Wire H
  · intro i I M
    exact (h452NewPhysicalRawQuarter i _).1 (Deep i I M)
  · intro i I M
    exact (h452NewPhysicalRawBottom i _).1 (Bottom i I M)
  · intro i I
    have H := h452OldPhysicalRawQuarter (j+13+i) (L.reverse[i])
    apply H.mp
    have D : j+13+i+4=j+17+i := by omega
    have K : j+13+i+2=j+15+i := by omega
    simpa only [D,K] using Older i I

#print axioms bH452LaterD2ThroughSecondBankFromPhysicalQuarters

#print axioms h452GeoWidthPhysicalAt
#print axioms h452OldPhysicalRawQuarter
#print axioms h452NewPhysicalRawFromScoped
end BB6.H452
