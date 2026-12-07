def phase6Thin (p q a b c d e f : Nat) (xs : List Nat) : Config :=
  ⟨.mBR,(.O,2)::(.W,2*a+2047)::(.O,1)::(.W,2*b+511)::(.O,1)::(.W,0)::(.Z,0)::
    (.W,2*c+128)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*d+127)::(.O,1)::(.W,2*e+63)::(.O,1)::
    (.W,2*f+74)::phase6OddSuffix xs,
    oddRelayFeed [9,2*p+4095,247529,2*q+127]⟩

def phase6ResetWords (p q a b c d e f : Nat) (xs : List Nat) : List Nat :=
    [2*q+62495,231937,2*p+197,2*a+1081,2*b+269,2*c+69,2*d+113,2*e+59,2*f+73]++
    xs.map (fun v => 2*v+3)

def phase6ShortStart (p q a b c d e f : Nat) (xs : List Nat) : Config :=
  ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*f+72)::phase6OddSuffix xs,
    oddRelayFeed [2*e+61,2*d+121,2*c+101,2*b+397,2*a+1593,2*p+2245,240129,2*q+29727]⟩

private theorem bPhase6ThinToShortStart {n : Nat} (p q a b c d e f : Nat) (xs : List Nat)
    (h : MacroAt n (phase6Thin p q a b c d e f xs)) :
    MacroAt (n+532784) (phase6ShortStart p q a b c d e f xs) := by
  let T : List (TokL × Nat) := match xs with
    | [] => [(.O,0)]
    | g::ys => (.W,2*g+2)::phase6OddSuffix ys
  have E : phase6OddSuffix xs=(.Z,0)::(.W,0)::(.Z,0)::T := by cases xs <;> rfl
  have H := bPhase6FromThin p q a b c d e f T (by
    simpa only [phase6Thin,E,oddRelayFeed,corePack] using h)
  simpa only [phase6ShortStart,E,oddRelayFeed,corePack] using H

private theorem phase6LastShortTime : shortCount 7=589811 := by
  have H := shortCount_formula 7
  omega

private theorem clockSweepEightTwo (a b c d e f g h : Nat) :
    clockSweep 2 [a,b,c,d,e,f,g,h]=[a-2,b-8,c-32,d-128,e-512,f-2048,g-8192,h+32768] := by
  rfl

private theorem phase6ListConsEq {u v : Nat} {U V : List Nat} (h : u=v) (g : U=V) :
    u::U=v::V := by cases h; cases g; rfl

private theorem phase6ShortSweepWidths (p q a b c d e : Nat) :
    clockSweep 2 [2*e+61,2*d+121,2*c+101,2*b+397,2*a+1593,2*p+2245,240129,2*q+29727]=
      [2*e+59,2*d+113,2*c+69,2*b+269,2*a+1081,2*p+197,231937,2*q+62495] := by
    exact (clockSweepEightTwo _ _ _ _ _ _ _ _).trans
      (phase6ListConsEq (show (2*e+61-2 : Nat)=2*e+59 by omega) (phase6ListConsEq (show (2*d+121-8 : Nat)=2*d+113 by omega) (phase6ListConsEq (show (2*c+101-32 : Nat)=2*c+69 by omega) (phase6ListConsEq (show (2*b+397-128 : Nat)=2*b+269 by omega) (phase6ListConsEq (show (2*a+1593-512 : Nat)=2*a+1081 by omega) (phase6ListConsEq (show (2*p+2245-2048 : Nat)=2*p+197 by omega) (phase6ListConsEq (show (240129-8192 : Nat)=231937 by decide) (phase6ListConsEq (show (2*q+29727+32768 : Nat)=2*q+62495 by omega) (Eq.refl ([] : List Nat))))))))))

set_option maxRecDepth 8192 in
private theorem bPhase6LastShort {n : Nat} (p q a b c d e f : Nat) (xs : List Nat)
    (h : MacroAt n (phase6ShortStart p q a b c d e f xs)) :
    MacroAt (n+589811)
      (phase6OddStarts (f+35) (e+29) (d+56) xs [c+34,b+134,a+540,p+98,115968,q+31247]) := by
  let R := [2*d+121,2*c+101,2*b+397,2*a+1593,2*p+2245,240129,2*q+29727]
  have B : ClockBudget 2 ((2*e+61)::R) := by
    simp [R,ClockBudget,Nat.add_mod,Nat.mul_mod]
  obtain ⟨j,J,hJ,P⟩ := shortCorePlanOfBudget (2*e+61) R B
  have V := phase6ShortSweepWidths p q a b c d e
  rw [V] at hJ
  obtain ⟨rfl,rfl⟩ := List.cons.inj hJ
  have H2 := (P.run (2*f+72) n (phase6OddSuffix xs)
    (by simpa only [phase6ShortStart,oddRelayFeed,R] using h)).1
  have K : shortCount R.length=589811 := phase6LastShortTime
  rw [K] at H2
  simpa only [phase6OddStarts,redistributeRight,corePack,Nat.mul_add,Nat.add_assoc] using H2

private theorem phase6RedistributeExact (p q a b c d e f : Nat) (xs : List Nat) :
    redistributeLeft 1 [(.O,1)]
        (phase6OddReturned (f+35) (e+29) (d+56) xs [c+34,b+134,a+540,p+98,115968,q+31247]) =
      passWidthStack (phase6ResetWords p q a b c d e f xs) passBase := by
  rw [redistributeLeft_widths]
  simp only [phase6OddReturned,phase6ResetWords,passBase,List.reverse_append,List.reverse_reverse,
    List.map_append,List.map_map,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.append_assoc,List.cons_append,Nat.mul_add,Nat.add_assoc,Function.comp_def]

/-- All of sweep six after the W10 event: recover the fixed last
short core, then run the linear odd-word tail for arbitrary depth. -/
theorem bPhase6ThinToReset {n : Nat} (p q a b c d e f : Nat) (xs : List Nat)
    (h : MacroAt n (phase6Thin p q a b c d e f xs)) :
    MacroAt (n+(1122689+18*xs.length))
      ⟨.mBR,passWidthStack (phase6ResetWords p q a b c d e f xs) passBase,[(.O,0)]⟩ := by
  have H := bPhase6ThinToShortStart p q a b c d e f xs h
  have J := bPhase6LastShort p q a b c d e f xs H
  have A := bP6OddTailFinish (n:=n+532784+589811) (f+35) (e+29) (d+56) xs
    [c+34,b+134,a+540,p+98,115968,q+31247] J
  rw [phase6RedistributeExact] at A
  have L : [c+34,b+134,a+540,p+98,115968,q+31247].length=6 := rfl
  rw [L] at A
  have K : n+532784+589811+(18*xs.length+52+7*6)=n+(1122689+18*xs.length) := by omega
  rwa [K] at A

#print axioms bPhase6ThinToShortStart
#print axioms bPhase6LastShort
#print axioms bPhase6ThinToReset
