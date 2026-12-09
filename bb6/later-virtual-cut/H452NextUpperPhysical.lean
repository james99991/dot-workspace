import H452NextUpperExact
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem bH452LaterD2ToElevenFromPhysicalQuarters {n : Nat}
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
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452ElevenGoal n j x := by
  apply bH452SecondBankToEleven n j x (by omega) Head
  exact bH452LaterD2ThroughSecondBankFromPhysicalQuarters j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark YP Deep Bottom Older (by intro p V LV Slots _Tail _Right _Left; unfold H452StripWireContext; intros; exact ⟨trivial,trivial⟩) H

#print axioms bH452LaterD2ToElevenFromPhysicalQuarters
end BB6.H452
