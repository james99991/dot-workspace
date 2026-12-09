import ThinNextStartup8
import ThinD2Protected
import H452F4StartupHeadTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

def H452F4RefinedGoal (n : Nat) (A B : List Nat) (Pay : List Nat → Prop := fun _ => True) (Carry : (List (TokL × Nat)) → Nat → Prop := fun _ _ => True) : Prop :=
  ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat), n≤t ∧ S.length=6 ∧ S≠[] ∧
    2*p+23=A.getLast?.getD 0-(2340267520*4^343-16) ∧
    (2*r+7)::clockSweep 592 S =
      clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B)) ∧
    H452ElevenTail x (2*y+6) ((.Z,0)::(.W,0)::U) Pay Carry ∧
    MacroAt t ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*x+7)::(.O,1)::(.W,0)::
          (.Z,0)::(.W,2*y+6)::(.Z,0)::(.W,0)::U,
       (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 S)⟩

private theorem h452StartupClockZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih =>
    cases R with
    | nil => rfl
    | cons h' R => simpa only [clockSweep,Nat.mul_zero,Nat.sub_zero] using congrArg (List.cons h) ih

private theorem h452DecodeOddWidth (w c : Nat) (W : w%2=1) (C : c%2=1) (B : c≤w) :
    2*((w-c)/2)+c=w := by omega

private theorem h452DecodeShift (x a b d : Nat) (G : a≤x) (H : b=2*a+d) :
    2*(x-a)+b=2*x+d := by omega

def h452RefinedGapCarry (Carry : (List (TokL × Nat)) → Nat → Prop)
    (a b c d e : Nat) (R : List Nat) (T : List (TokL × Nat)) : Prop :=
  let r := fun i : Nat => (R[i]?.getD 0-4294967295)/2
  h452StartupGapCarry Carry (a-2147483644) (b-2147483644) (c-2147483644)
    (d-2147483643) (e-2147483645) (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
    (r 6) (r 7) (r 8) (r 9) (r 10) (r 11) (r 12) (r 13) T

theorem bH452ThinReadyToF4Refined {n : Nat} {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (a b c d e : Nat)
    (T : List (TokL × Nat)) (R A B : List Nat)
    (STail : ∃ g T0, T=(.Z,1)::(.W,2*g+1)::T0)
    (RL : R.length=366) (BA : A.length=344) (BB : B.length=7)
    (Controls : 2147483645≤a ∧ 2147483645≤b ∧ 2147483645≤c ∧ 2147483645≤d ∧ 2147483645≤e)
    (RC : ∀ (i : Nat) (I : i<R.length), i<14 → R[i]%2=1 ∧ 4294967295≤R[i])
    (Exact : R.drop 14=A++(2340267520*4^A.length-25)::B)
    (Health : h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::B))
    (Wire : Pay (h452StartupFullPacket ((R[11]?.getD 0-4294967295)/2) ((R[12]?.getD 0-4294967295)/2) ((R[13]?.getD 0-4294967295)/2) A B))
    (Payload : h452RefinedGapCarry Carry a b c d e R T)
    (At : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,2*b+7)::(.O,1)::(.W,2*c+8)::(.Z,0)::(.W,2*d+9)::(.O,0)::(.W,2*e+6)::T,oddRelayFeed R⟩) :
    H452F4RefinedGoal n A B Pay Carry := by
  let w0 := R[0]'(by omega)
  let w1 := R[1]'(by omega)
  let w2 := R[2]'(by omega)
  let w3 := R[3]'(by omega)
  let w4 := R[4]'(by omega)
  let w5 := R[5]'(by omega)
  let w6 := R[6]'(by omega)
  let w7 := R[7]'(by omega)
  let w8 := R[8]'(by omega)
  let w9 := R[9]'(by omega)
  let w10 := R[10]'(by omega)
  let w11 := R[11]'(by omega)
  let w12 := R[12]'(by omega)
  let w13 := R[13]'(by omega)
  let r3 := (w0-4294967295)/2
  let r5 := (w1-4294967295)/2
  let r7 := (w2-4294967295)/2
  let r9 := (w3-4294967295)/2
  let r11 := (w4-4294967295)/2
  let r13 := (w5-4294967295)/2
  let r15 := (w6-4294967295)/2
  let r17 := (w7-4294967295)/2
  let r19 := (w8-4294967295)/2
  let r21 := (w9-4294967295)/2
  let r23 := (w10-4294967295)/2
  let r25 := (w11-4294967295)/2
  let r27 := (w12-4294967295)/2
  let r29 := (w13-4294967295)/2
  have E0 : 2*r3+4294967295=w0 := by
    have B := RC 0 (by omega) (by decide)
    exact h452DecodeOddWidth w0 4294967295 B.1 (by decide) B.2
  have E1 : 2*r5+4294967295=w1 := by
    have B := RC 1 (by omega) (by decide)
    exact h452DecodeOddWidth w1 4294967295 B.1 (by decide) B.2
  have E2 : 2*r7+4294967295=w2 := by
    have B := RC 2 (by omega) (by decide)
    exact h452DecodeOddWidth w2 4294967295 B.1 (by decide) B.2
  have E3 : 2*r9+4294967295=w3 := by
    have B := RC 3 (by omega) (by decide)
    exact h452DecodeOddWidth w3 4294967295 B.1 (by decide) B.2
  have E4 : 2*r11+4294967295=w4 := by
    have B := RC 4 (by omega) (by decide)
    exact h452DecodeOddWidth w4 4294967295 B.1 (by decide) B.2
  have E5 : 2*r13+4294967295=w5 := by
    have B := RC 5 (by omega) (by decide)
    exact h452DecodeOddWidth w5 4294967295 B.1 (by decide) B.2
  have E6 : 2*r15+4294967295=w6 := by
    have B := RC 6 (by omega) (by decide)
    exact h452DecodeOddWidth w6 4294967295 B.1 (by decide) B.2
  have E7 : 2*r17+4294967295=w7 := by
    have B := RC 7 (by omega) (by decide)
    exact h452DecodeOddWidth w7 4294967295 B.1 (by decide) B.2
  have E8 : 2*r19+4294967295=w8 := by
    have B := RC 8 (by omega) (by decide)
    exact h452DecodeOddWidth w8 4294967295 B.1 (by decide) B.2
  have E9 : 2*r21+4294967295=w9 := by
    have B := RC 9 (by omega) (by decide)
    exact h452DecodeOddWidth w9 4294967295 B.1 (by decide) B.2
  have E10 : 2*r23+4294967295=w10 := by
    have B := RC 10 (by omega) (by decide)
    exact h452DecodeOddWidth w10 4294967295 B.1 (by decide) B.2
  have E11 : 2*r25+4294967295=w11 := by
    have B := RC 11 (by omega) (by decide)
    exact h452DecodeOddWidth w11 4294967295 B.1 (by decide) B.2
  have E12 : 2*r27+4294967295=w12 := by
    have B := RC 12 (by omega) (by decide)
    exact h452DecodeOddWidth w12 4294967295 B.1 (by decide) B.2
  have E13 : 2*r29+4294967295=w13 := by
    have B := RC 13 (by omega) (by decide)
    exact h452DecodeOddWidth w13 4294967295 B.1 (by decide) B.2
  have Take : R.take 14=[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13] := by
    apply List.ext_getElem
    · simp [RL]
    · intro i I J
      simp only [List.length_take,RL,show min 14 366=14 by decide] at I
      have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
      rcases E with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.getElem_take,List.getElem_cons_zero,List.getElem_cons_succ] <;> rfl
  have Split : R=[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13]++(A++(2340267520*4^A.length-25)::B) := by
    rw [←Take,←Exact,List.take_append_drop]
  let l1 := a-2147483644
  have L0 : 2*l1+4294967295=2*a+7 := h452DecodeShift _ _ _ _ (by have H := Controls.1; omega) (by decide)
  let l3 := b-2147483644
  have L1 : 2*l3+4294967295=2*b+7 := h452DecodeShift _ _ _ _ (by have H := Controls.2.1; omega) (by decide)
  let l5 := c-2147483644
  have L2 : 2*l5+4294967296=2*c+8 := h452DecodeShift _ _ _ _ (by have H := Controls.2.2.1; omega) (by decide)
  let l7 := d-2147483643
  have L3 : 2*l7+4294967295=2*d+9 := h452DecodeShift _ _ _ _ (by have H := Controls.2.2.2.1; omega) (by decide)
  let l9 := e-2147483645
  have L4 : 2*l9+4294967296=2*e+6 := h452DecodeShift _ _ _ _ (by have H := Controls.2.2.2.2; omega) (by decide)
  have At' : MacroAt n ⟨.mBR,(.O,2)::(.W,2*l1+4294967295)::(.O,1)::(.W,2*l3+4294967295)::(.O,1)::(.W,2*l5+4294967296)::(.Z,0)::(.W,2*l7+4294967295)::(.O,0)::(.W,2*l9+4294967296)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r3+4294967295)::(.O,1)::(.W,2*r5+4294967295)::(.O,1)::(.W,2*r7+4294967295)::(.O,1)::(.W,2*r9+4294967295)::(.O,1)::(.W,2*r11+4294967295)::(.O,1)::(.W,2*r13+4294967295)::(.O,1)::(.W,2*r15+4294967295)::(.O,1)::(.W,2*r17+4294967295)::(.O,1)::(.W,2*r19+4294967295)::(.O,1)::(.W,2*r21+4294967295)::(.O,1)::(.W,2*r23+4294967295)::(.O,1)::(.W,2*r25+4294967295)::(.O,1)::(.W,2*r27+4294967295)::(.O,1)::(.W,2*r29+4294967295)::corePack (clockSweep 0 (A++(2340267520*4^A.length-25)::B))⟩ := by
    rw [L0,L1,L2,L3,L4,E0,E1,E2,E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,h452StartupClockZero]
    rw [Split] at At
    simpa only [oddRelayFeed,corePack,List.cons_append,List.nil_append] using At
  have HWire : Pay (h452StartupFullPacket r25 r27 r29 A B) := by
    simpa only [r25,r27,r29,w11,w12,w13,
      List.getElem?_eq_getElem (by omega : 11<R.length),
      List.getElem?_eq_getElem (by omega : 12<R.length),
      List.getElem?_eq_getElem (by omega : 13<R.length),Option.getD_some] using Wire
  have Hcarry : h452StartupGapCarry Carry l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T := by
    simpa only [h452RefinedGapCarry,l1,l3,l5,l7,l9,r3,r5,r7,r9,r11,r13,r15,r17,r19,r21,r23,r25,r27,r29,
      w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,
      List.getElem?_eq_getElem (by omega : 0<R.length),List.getElem?_eq_getElem (by omega : 1<R.length),
      List.getElem?_eq_getElem (by omega : 2<R.length),List.getElem?_eq_getElem (by omega : 3<R.length),
      List.getElem?_eq_getElem (by omega : 4<R.length),List.getElem?_eq_getElem (by omega : 5<R.length),
      List.getElem?_eq_getElem (by omega : 6<R.length),List.getElem?_eq_getElem (by omega : 7<R.length),
      List.getElem?_eq_getElem (by omega : 8<R.length),List.getElem?_eq_getElem (by omega : 9<R.length),
      List.getElem?_eq_getElem (by omega : 10<R.length),List.getElem?_eq_getElem (by omega : 11<R.length),
      List.getElem?_eq_getElem (by omega : 12<R.length),List.getElem?_eq_getElem (by omega : 13<R.length),
      Option.getD_some] using Payload
  obtain ⟨t,x,y,p,r,U,S,Tick,Len,Non,Phead,Ptail,PShape,Done⟩ := bH452NormalizeStartupToFourWithHeadTail
    l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 T A B STail (by intro Z; simp [Z] at BA) BA (by omega) Health HWire Hcarry At'
  refine ⟨_,x,y,p,r,U,S,?_,by omega,Non,?_,?_,PShape,Done⟩
  · apply Nat.le_trans (Nat.le_add_right n _) 
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

  · simpa only [BA] using Phead
  · simpa only [BA] using Ptail

#print axioms bH452ThinReadyToF4Refined
end BB6.H452
