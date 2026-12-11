import F368LeftProvenance

namespace BB6.F368.FirstExit
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.LeftProvenance (preIndex dropKnown)

def FirstCut (s : Scan) (L U : Side) : Prop :=
  ∃ w T, 2≤w.length ∧ L=pre w T ∧ (U=T ∨ U=push false T) ∧
    feed w.length s L=.exit ∧ feed (w.length-1) s L≠.exit

theorem cutPrefix (s : Scan) (bs : List Bool) {L U : Side}
    (h : FirstCut (bs.foldl readBit s) L U) : FirstCut s (pre bs L) U := by
  obtain ⟨w,T,d,e,g,f,k⟩ := h
  refine ⟨bs++w,T,by simp; omega,?_,g,?_,?_⟩
  · rw [e,preAppend]
  · rw [List.length_append,feedPrefix]; exact f
  · rw [List.length_append,show bs.length+w.length-1=bs.length+(w.length-1) by omega,feedPrefix]
    exact k

theorem cutVirtual {s t : Scan} {bs cut : List Bool} {L U : Side}
    (h : FirstCut t (pre bs L) U) (bb : bs.length≤2)
    (cc : 2≤cut.length) (eq : cut.foldl readBit s=bs.foldl readBit t)
    (no : bs.foldl readBit t≠.exit) :
    FirstCut s (pre cut L) U := by
  obtain ⟨w,T,d,e,g,f,k⟩ := h
  have B : bs.length≤w.length := by omega
  have big : bs.length<w.length := by
    by_cases c : bs.length=w.length
    · have h' := feedPrefix bs t L 0
      rw [Nat.add_zero,c] at h'
      exact False.elim (no (h'.symm.trans f))
    · omega
  have E := dropKnown B e
  have H := feedPrefix bs t L (w.length-bs.length)
  rw [Nat.add_sub_of_le B] at H
  have J := feedPrefix bs t L (w.length-bs.length-1)
  have J' : bs.length+(w.length-bs.length-1)=w.length-1 := by omega
  rw [J'] at J
  refine ⟨cut++w.drop bs.length,T,by simp; omega,?_,g,?_,?_⟩
  · rw [preAppend,←E]
  · rw [List.length_append,List.length_drop,feedPrefix,eq,←H]
    exact f
  · rw [List.length_append,List.length_drop,
      show cut.length+(w.length-bs.length)-1=cut.length+(w.length-bs.length-1) by omega,
      feedPrefix,eq,←J]
    exact k

/-- Cut witness carries the state before the final raw bit, so a
stale absorbing exit cannot be mistaken for an exit at a later cut. -/
theorem thinFirstCut {m L} (h : ThinLeave m L) (R : Side) :
    ∃ n c, 0<n ∧ zrun n (d0 L (m.right R))=some c ∧ Leaves c ∧ FirstCut (.start m) L c.l := by
  induction h generalizing R with
  | fQP b L => exact ⟨3,_,by decide,fOnQ b L (P R),⟨rfl,Or.inl rfl⟩,
    [false,false,b],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
  | fQQ b L => exact ⟨3,_,by decide,fOnQ b L (Q R),⟨rfl,Or.inl rfl⟩,
    [false,false,b],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
  | bP L => exact ⟨10,_,by decide,bOnP L R,⟨rfl,Or.inl rfl⟩,
    [true,true],L,by simp,rfl,Or.inl rfl,rfl,by intro h; cases h⟩
  | bQP L => exact ⟨3,_,by decide,bOnQP L R,⟨rfl,Or.inr rfl⟩,
    [true,true],L,by simp,rfl,Or.inr rfl,rfl,by intro h; cases h⟩
  | @packetP m L h ih =>
    obtain ⟨n,c,nn,hh,e,s⟩ := ih (m.right R)
    exact ⟨3+n,c,by omega,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e,
      cutPrefix (.start m) [false,true,false] s⟩
  | @packetQ m L b h ih =>
    obtain ⟨n,c,nn,hh,e,s⟩ := ih (m.qTail R)
    have C : FirstCut (.start m) (pre [true,false,b] L) c.l := by
      cases b <;> exact cutPrefix (.start m) [true,false,_] s
    refine ⟨(if b then 5 else 7)+n,c,by omega,?_,e,C⟩
    rw [zrunAdd,left10,Option.bind_some]
    change zrun n (d0 L (Q (m.right R)))=_
    rw [qShift]
    exact hh
  | @thinF b L h ih =>
    obtain ⟨n,c,nn,hh,e,s⟩ := ih (push false (push true R))
    refine ⟨3+(9+n),c,by omega,?_,e,
      cutVirtual (bs:=[!b]) (cut:=[false,false,b]) s (by simp) (by simp)
        (by cases b <;> rfl) (by cases b <;> decide)⟩
    rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh
  | @thinB L h ih =>
    obtain ⟨n,c,nn,hh,e,s⟩ := ih (push false (pre [true,true] R))
    refine ⟨3+(9+n),c,by omega,?_,e,
      cutVirtual (bs:=[false,false]) (cut:=[true,true]) s (by simp) (by simp) rfl (by decide)⟩
    rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh

theorem noExit10 (s : Scan) (h : readBit (readBit s true) false=.exit) :
    readBit s true=.exit := by
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [readBit,Mode.addQ]

theorem noExit0101 (s : Scan)
    (h : readBit (readBit (readBit (readBit s false) true) false) true=.exit) :
    readBit (readBit (readBit s false) true) false=.exit := by
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [readBit,Mode.addQ]

#print axioms thinFirstCut
#print axioms noExit10
#print axioms noExit0101
end BB6.F368.FirstExit
