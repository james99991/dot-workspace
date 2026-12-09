import H452F4StartupTail
import H452F4TallHeadTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StartupOlderPrefixExact (d w v : Nat) (A R U V : List Nat)
    (L : U.length=A.length) (E : clockSweep d (A++w::R)=U++v::V) :
    U=sweepOlderPrefix d A := by
  rw [h452ClockSweepPrefix d A (w::R) (by simp)] at E
  have K : (sweepOlderPrefix d A).length=U.length := by
    simp only [h452SweepOlderPrefixLength,L]
  exact (List.append_inj_left E K).symm

def h452StartupWirePacket (r25 r27 r29 : Nat) (A R : List Nat) : List Nat :=
  let a := r27+2074350285
  let b := r25+2129200304
  let p := 2*r29+3709900431
  let V := p::(sweepOlderPrefix 2340267456 A ++ (64*4^A.length-25)::clockSweep (2340267456*4^(A.length+1)) R)
  ((h452TallRetired A.length a b V).tail ++ [((h452TallPaidAt V (A.length-2)-21)/2-1)+2]).map
    (fun v => 2*v+3)

def h452StartupFullPacket (r25 r27 r29 : Nat) (A R : List Nat) : List Nat :=
  let p := 2*r29+3709900431
  let V := p::(sweepOlderPrefix 2340267456 A ++ (64*4^A.length-25)::clockSweep (2340267456*4^(A.length+1)) R)
  h452StartupWirePacket r25 r27 r29 A R ++ [2*((h452TallPaidAt V (A.length-1)-21)/2)+5]

def h452StartupGapCarry (Carry : (List (TokL × Nat)) → Nat → Prop)
    (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 : Nat)
    (T : List (TokL × Nat)) : Prop :=
  Carry ((.O,0)::(.W,2*r23+4285825624)::
    (h452NormalizeStartupTail l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T).drop 2)
    (2*(r25+1744830463)+768739690)

theorem bH452NormalizeStartupToFourWithHeadTail {n : Nat} {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 : Nat)
    (T : List (TokL × Nat)) (A R : List Nat)
    (STail : ∃ g T0, T=(.Z,1)::(.W,2*g+1)::T0)
    (AN : A≠[]) (Size : A.length=344) (LR : 2≤R.length)
    (G : h452NormalizeTallHealth (2340267456+64) (A++((2340267456+64)*4^A.length+9)::R))
    (Wire : Pay (h452StartupFullPacket r25 r27 r29 A R))
    (Payload : h452StartupGapCarry Carry l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*l1+4294967295)::(.O,1)::(.W,2*l3+4294967295)::(.O,1)::(.W,2*l5+4294967296)::(.Z,0)::(.W,2*l7+4294967295)::(.O,0)::(.W,2*l9+4294967296)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r3+4294967295)::(.O,1)::(.W,2*r5+4294967295)::(.O,1)::(.W,2*r7+4294967295)::(.O,1)::(.W,2*r9+4294967295)::(.O,1)::(.W,2*r11+4294967295)::(.O,1)::(.W,2*r13+4294967295)::(.O,1)::(.W,2*r15+4294967295)::(.O,1)::(.W,2*r17+4294967295)::(.O,1)::(.W,2*r19+4294967295)::(.O,1)::(.W,2*r21+4294967295)::(.O,1)::(.W,2*r23+4294967295)::(.O,1)::(.W,2*r25+4294967295)::(.O,1)::(.W,2*r27+4294967295)::(.O,1)::(.W,2*r29+4294967295)::(corePack (clockSweep 0 (A++((2340267456+64)*4^A.length-25)::R)))⟩) :
    ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat),
      t+11*A.length+72*4^(R.length+2)=72*4^(R.length+2+A.length) ∧
      S.length+1=R.length ∧ S≠[] ∧
      2*p+23=A.getLast?.getD 0-(2340267520*4^(A.length-1)-16) ∧
      (2*r+7)::clockSweep 592 S =
        clockSweep 148 (clockSweep (256*(4^A.length-1)) (clockSweep (2340267456*4^(A.length+1)) R)) ∧
      H452ElevenTail x (2*y+6) ((.Z,0)::(.W,0)::U) Pay Carry ∧
      MacroAt (n+h452NormalizeStartupTime (A++((2340267456+64)*4^A.length-25)::R)+
        t+2*coreCount (S.length+2)+coreCount (S.length+1)+coreCount S.length+59)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*x+7)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,2*y+6)::(.Z,0)::(.W,0)::U,
          (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 S)⟩ := by
  let W := A++((2340267456+64)*4^A.length-25)::R
  have NR : R≠[] := by intro E; simp [E] at LR
  obtain ⟨B,A',R',LA,LQ,EP,VP⟩ := h452NormalizeStartupProtected 2340267456 A R (by decide) NR G
  let a := r27+2074350285
  let b := r25+2129200304
  let p := 2*r29+3709900431
  let L' := h452NormalizeStartupTail l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T
  have HA : 1≤a := by dsimp [a]; omega
  have PP : h452NormalizeTallHealth 16 ((p::A')++(16*4^((p::A').length)+9)::R') := by
    have EX : 16*4^((p::A').length)=64*4^A'.length := by
      simp only [List.length_cons,Nat.pow_succ]
      omega
    rw [EX]
    cases A' <;> exact ⟨by dsimp [p]; omega,by dsimp [p]; omega,VP⟩
  have LR' : 2≤R'.length := LQ.symm ▸ LR
  have ST := bH452NormalizeStartup l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T W B H
  have C : MacroAt (n+h452NormalizeStartupTime W) 
      ⟨.mBR,h452NormalizeTallFrame a b L',oddRelayFeed ((p::A')++(16*4^((p::A').length)-25)::R')⟩ := by
    have AX : 16*4^((p::A').length)=64*4^A'.length := by
      simp only [List.length_cons,Nat.pow_succ]
      omega
    simpa only [h452NormalizeTallFrame,h452NormalizeStartupTail,h452NormalizeStartupResult,
      a,b,p,L',W,AX,EP,oddRelayFeed,List.cons_append,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using ST
  have Z := bH452NormalizeTallRunToFourWithHeadTail A.length a b (p::A') R' L'
    (by simp only [List.length_cons,LA]) LR' HA (by omega) PP C
  have T0 := h452StartupOlderTailExact 2340267456 ((2340267456+64)*4^A.length-25)
    (64*4^A'.length-25) A R A' R' NR LA EP
  have T1 := h452StartupOlderPrefixExact 2340267456 ((2340267456+64)*4^A.length-25)
    (64*4^A'.length-25) A R A' R' LA EP
  have AN' : A'≠[] := by
    intro E
    have H := List.length_eq_zero_iff.mp (by simpa only [E,List.length_nil] using LA.symm)
    exact AN H
  have TT : (p::A').getLast?.getD 0=A.getLast?.getD 0-2340267456*4^(A.length-1) := by
    rw [List.getLast?_cons_of_ne_nil AN',T1,h452SweepOlderPrefixLast _ _ AN]
  have NX : 1≤A.length := List.length_pos_iff.mpr AN
  have DS : 2340267456*4^(A.length-1)+16*(4^A.length-1)=2340267520*4^(A.length-1)-16 := by
    have P := Nat.pow_succ (4:Nat) (A.length-1)
    change (4:Nat)^(A.length-1+1)=4^(A.length-1)*4 at P
    rw [show A.length-1+1=A.length by omega] at P
    rw [P]
    have V : 1≤(4:Nat)^(A.length-1) := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨t,x,y,p',r,U,S,Tick,Len,Non,Head,Tail,CX,CY,Shape,Done⟩ := Z
  obtain ⟨Q,QE,QL,QLast,Eq⟩ := Shape
  let k := r23+2142912811
  have E : 2*r23+4285825624=2*k+2 := by dsimp only [k]; omega
  have B : H452ElevenTail x (2*y+6) ((.Z,0)::(.W,0)::U) Pay Carry := by
    refine ⟨y+2,k,Q,L'.drop 2,by omega,by simp [QL,Size],?_,?_,?_,?_,?_⟩
    · have V : L'=(.Z,0)::(.W,2*r23+4285825624)::L'.drop 2 := rfl
      calc
        _ = h452NormalizeElevenLeft Q ((.Z,0)::(.W,0)::L') := Eq
        _ = h452NormalizeElevenLeft Q ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*k+2)::L'.drop 2) :=
          congrArg (fun A => h452NormalizeElevenLeft Q ((.Z,0)::(.W,0)::A)) (V.trans (by rw [E]))
        _ = _ := h452ElevenTailAppendOne Q k (L'.drop 2)
    · obtain ⟨g,T0,TE⟩ := STail
      simp only [←E,L',TE]
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h452GapLeftFromStartup
        l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 g T0⟩
    · change Pay ((((y+2)::Q.dropLast).reverse.map (fun v => 2*v+3))++[2*x+5])
      have LS : 16*4^((p::A').length)=64*4^A'.length := by
        simp only [List.length_cons,Nat.pow_succ]
        omega
      rw [QE,List.dropLast_reverse,List.reverse_cons,List.reverse_reverse,CX,CY,LS,LA,T1,T0]
      dsimp only [h452StartupFullPacket,h452StartupWirePacket] at Wire
      exact Wire
    · intro c R
      refine ⟨r25+1744830463,?_⟩
      rw [h452ElevenWriteSecond,QLast (by omega),Option.getD_some]
      simp only [b,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
    · intro c R
      rw [h452ElevenWriteSecond,QLast (by omega),Option.getD_some,←E]
      have K : 2*(b+2+1)+2=2*(r25+1744830463)+768739690 := by simp only [b,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
      rw [K]
      exact Payload
  refine ⟨t,x,y,p',r,U,S,?_,by omega,Non,?_,?_,B,?_⟩
  · simpa only [LQ] using Tick
  · simpa only [TT,Nat.sub_sub,DS] using Head
  · simpa only [T0] using Tail
  · simpa only [W,LQ] using Done

#print axioms bH452NormalizeStartupToFourWithHeadTail
end BB6.H452
