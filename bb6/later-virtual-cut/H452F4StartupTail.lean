import H452F4TallTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452StartupOlderTailExact (d w v : Nat) (A R U V : List Nat)
    (N : R≠[]) (L : U.length=A.length)
    (E : clockSweep d (A++w::R)=U++v::V) :
    V=clockSweep (d*4^(A.length+1)) R := by
  have E' : clockSweep d ((A++[w])++R)=(U++[v])++V := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using E
  rw [h452ClockSweepPrefix d (A++[w]) R N] at E'
  have K : (sweepOlderPrefix d (A++[w])).length=(U++[v]).length := by
    simp only [h452SweepOlderPrefixLength,List.length_append,List.length_cons,List.length_nil,L]
  exact (List.append_inj_right E' K).symm.trans (by simp)

theorem bH452NormalizeStartupToFourWithTail {n : Nat} (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 : Nat)
    (T : List (TokL × Nat)) (A R : List Nat)
    (LR : 2≤R.length)
    (G : h452NormalizeTallHealth (2340267456+64) (A++((2340267456+64)*4^A.length+9)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*l1+4294967295)::(.O,1)::(.W,2*l3+4294967295)::(.O,1)::(.W,2*l5+4294967296)::(.Z,0)::(.W,2*l7+4294967295)::(.O,0)::(.W,2*l9+4294967296)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r3+4294967295)::(.O,1)::(.W,2*r5+4294967295)::(.O,1)::(.W,2*r7+4294967295)::(.O,1)::(.W,2*r9+4294967295)::(.O,1)::(.W,2*r11+4294967295)::(.O,1)::(.W,2*r13+4294967295)::(.O,1)::(.W,2*r15+4294967295)::(.O,1)::(.W,2*r17+4294967295)::(.O,1)::(.W,2*r19+4294967295)::(.O,1)::(.W,2*r21+4294967295)::(.O,1)::(.W,2*r23+4294967295)::(.O,1)::(.W,2*r25+4294967295)::(.O,1)::(.W,2*r27+4294967295)::(.O,1)::(.W,2*r29+4294967295)::(corePack (clockSweep 0 (A++((2340267456+64)*4^A.length-25)::R)))⟩) :
    ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat),
      t+11*A.length+72*4^(R.length+2)=72*4^(R.length+2+A.length) ∧
      S.length+1=R.length ∧ S≠[] ∧
      (2*r+7)::clockSweep 592 S =
        clockSweep 148 (clockSweep (256*(4^A.length-1)) (clockSweep (2340267456*4^(A.length+1)) R)) ∧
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
  have Z := bH452NormalizeTallRunToFourWithTail A.length a b (p::A') R' L'
    (by simp only [List.length_cons,LA]) LR' HA PP C
  have T0 := h452StartupOlderTailExact 2340267456 ((2340267456+64)*4^A.length-25)
    (64*4^A'.length-25) A R A' R' NR LA EP
  simpa only [LQ,W,T0,clockSweep_length] using Z

#print axioms bH452NormalizeStartupToFourWithTail
end BB6.H452
