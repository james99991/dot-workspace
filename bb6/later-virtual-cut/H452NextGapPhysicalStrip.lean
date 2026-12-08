import H452NextGapD2Strip
import H452F4PhysicalBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Canonical guarded D2 gives the later strip with all original raw
coordinates still identified, including the y donor at position 346. -/
def H452RawD2IndexedStripGoal (n j y : Nat) (L : List Nat) : Prop :=
  let raw := (y::L).reverse.map (fun v => 2*v-1)
  ∃ (t p : Nat) (U : List Nat), n≤t ∧ U.length=j+366 ∧
    2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
    (∀ r : Nat, 3≤r → r≤346 →
      U[351-r]?.getD 0=
        ((raw[r]?.getD 0-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2) ∧
    (let W := (U.take 366).map (fun v => v-1)
     let (a',b',R,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
     MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
       ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩)

theorem bH452LaterD2ThroughIndexedStripFromHalfCounts {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 33554456≤g) (F : 10≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+4≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i → 128*4^i≤R.reverse[i])
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 → 96*4^i+33554433≤R.reverse[i])
    (Older : ∀ (i : Nat) (I : i<L.reverse.length), 64*4^(j+13+i)≤L.reverse[i])
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452RawD2IndexedStripGoal n j y L := by
  have P := h452RawThinPrefixFromHalfCounts R (h452QuarterNewRawEntry R Deep Bottom)
  have LP := h452QuarterOlderRawEntry j L Older
  have Q := h452RawQCalibratedSuffix j x y L LL
    (h452RawOlderBeforeMarkFromHalfCounts j L (by intro i I; have M := LP i I; omega)) (by omega)
  have BW := h452D2RawOlderStartupBounds j x y L
    [262144*4^(j+355)-27,9437184*4^(j+355)-319,29360128*4^(j+355)-34803,251658240*4^(j+355)-881251]
    LL YP (by intro i I _; exact LP i I)
  have E : U.length+6=j+360 := by omega
  have PF : U.length+1=j+355 := by omega
  have PW : let P := R.reverse.map (fun v => 2*v-1)
      ∀ (i : Nat) (I : i<P.length), 11≤i → 256*4^i-1≤P[i] := by
    intro P i I H
    have K : i<R.reverse.length := by simpa only [P,List.length_map] using I
    have K0 := Deep i K H
    simp only [P,List.getElem_map]
    omega
  have QW : let T := 256*4^(U.length+6)+x+1
      let S := ((T::y::L).reverse.map (fun v => 2*v-1))
      ∀ (r : Nat) (I : r<S.length), r≤3 → 128*4^(j+13+r)-1≤S[r] := by
    intro T S r I B
    have K : r<L.reverse.length := by simp [LL]; omega
    have M := Older r K
    have H0 : r<(L.reverse.map (fun v => 2*v-1)).length := by simpa only [List.length_map] using K
    simp only [S,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,List.getElem_append_left H0,List.getElem_map]
    omega
  have S := bH452LaterD2ThroughRawIndexedStrip j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark P (by simpa only [E,PF] using Q) (by simpa only [E,PF] using BW) PW QW H

  obtain ⟨t,p,V,nt,LV,Scale,Reads,Run⟩ := S
  refine ⟨t,p,V,nt,LV,Scale,?_,Run⟩
  intro r I A
  have E := Reads r I A
  simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc] at E
  have R0 : r<((y::L).reverse.map (fun v => 2*v-1)).length := by simp [LL]; omega
  have Round : ((((256*4^(U.length+6)+x+1)::y::L).reverse.map (fun v => 2*v-1))++
      [262144*4^(U.length+1)-27,9437184*4^(U.length+1)-319,29360128*4^(U.length+1)-34803,251658240*4^(U.length+1)-881251])=
      ((y::L).reverse.map (fun v => 2*v-1))++
      [2*(256*4^(U.length+6)+x+1)-1,262144*4^(U.length+1)-27,9437184*4^(U.length+1)-319,29360128*4^(U.length+1)-34803,251658240*4^(U.length+1)-881251] := by
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  have E0 := Reads r I A
  rw [Round,List.getElem?_append_left R0] at E0
  exact E0

theorem bH452LaterD2ThroughIndexedStripFromPhysicalQuarters {n : Nat}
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
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452RawD2IndexedStripGoal n j y L := by
  have H0 := h452RawAnchorPhysical g l
  apply bH452LaterD2ThroughIndexedStripFromHalfCounts j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y (H0.1.mpr G) (H0.2.mpr F) Mark YP _ _ _ H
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

#print axioms bH452LaterD2ThroughIndexedStripFromPhysicalQuarters
end BB6.H452
