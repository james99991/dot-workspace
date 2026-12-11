import F368TwoSweep

namespace BB6.F368.ThinGate
open BB6.F368.TwoSweep

def P (R : Side) := pre [true,false,true] R
def Q (R : Side) := pre [false,true,true] R
def thin (R : Side) := pre [true,false,true,true,false] R

/-- At the thin right entrance the entire right sweep and its first
left packet consume a fixed number of moves. The right parameter is never read. -/
theorem enter (x : Bool) (L R : Side) :
    zrun 9 (a x L (thin R)) =
       some (d0 (push (!x) L) (P (push false R))) := by
  cases x <;> rfl

theorem fOnP (b : Bool) (L R : Side) :
    zrun 3 (d0 (pre [false,false,b] L) (P R)) =
      some (a b L (thin (push true R))) := by
  cases b <;> rfl

theorem fOnQ (b : Bool) (L R : Side) :
    zrun 3 (d0 (pre [false,false,b] L) (Q R)) =
      some (a b L (P (Q R))) := by
  cases b <;> rfl

theorem bOnP (L R : Side) :
    zrun 10 (d0 (pre [true,true] L) (P R)) =
      some (a false L (pre [true,false,true,false,true] R)) := rfl

theorem bOnQQ (L R : Side) :
    zrun 3 (d0 (pre [true,true] L) (Q (Q R))) =
      some (a true (push false L) (thin (pre [true,true] R))) := rfl

theorem bOnQP (L R : Side) :
    zrun 3 (d0 (pre [true,true] L) (Q (P R))) =
      some (a true (push false L) (pre [true,false,true,true,true,false,true] R)) := rfl

/-- Right information retained by the thin episode: P, QP, or QQ.
Those three cases determine whether the next A return is thin. -/
inductive Mode where | p | qp | qq
  deriving DecidableEq, Repr

def Mode.right : Mode → Side → Side
  | .p,R => P R
  | .qp,R => Q (P R)
  | .qq,R => Q (Q R)

def Mode.addQ : Mode → Mode
  | .p => .qp
  | .qp | .qq => .qq

def Mode.qTail : Mode → Side → Side
  | .p,R => R
  | .qp,R => P R
  | .qq,R => Q R

theorem qShift (m : Mode) (R : Side) :
    Q (m.right R) = m.addQ.right (m.qTail R) := by
  cases m <;> rfl

/-- Each constructor consumes bits of the old left tape. F/P and B/QQ
continue at the next thin return; the other F/B exits end the episode.
A proof of this predicate is a finite regular-language certificate. -/
inductive ThinHit : Mode → Side → Prop
  | hit (m L) : ThinHit m (pre [false,true,true] L)
  | packetP {m L} : ThinHit .p L → ThinHit m (pre [false,true,false] L)
  | packetQ {m L} (b : Bool) : ThinHit m.addQ L → ThinHit m (pre [true,false,b] L)
  | thinF {b L} : ThinHit .p (push (!b) L) → ThinHit .p (pre [false,false,b] L)
  | thinB {L} : ThinHit .p (pre [false,false] L) → ThinHit .qq (pre [true,true] L)

theorem thinHitSound {m L} (h : ThinHit m L) (R : Side) :
    ∃ n J K, zrun n (d0 L (m.right R))=some (d1 J K) := by
  induction h generalizing R with
  | hit m L =>
    exact ⟨3,L,P (m.right R),left011 _ _⟩
  | @packetP m L h ih =>
    obtain ⟨n,J,K,hh⟩ := ih (m.right R)
    exact ⟨3+n,J,K,by rw [zrunAdd,left010,Option.bind_some]; exact hh⟩
  | @packetQ m L b h ih =>
    obtain ⟨n,J,K,hh⟩ := ih (m.qTail R)
    refine ⟨(if b then 5 else 7)+n,J,K,?_⟩
    rw [zrunAdd,left10,Option.bind_some]
    change zrun n (d0 L (Q (m.right R)))=_
    rw [qShift]
    exact hh
  | @thinF b L h ih =>
    obtain ⟨n,J,K,hh⟩ := ih (push false (push true R))
    refine ⟨3+(9+n),J,K,?_⟩
    rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh
  | @thinB L h ih =>
    obtain ⟨n,J,K,hh⟩ := ih (push false (pre [true,true] R))
    refine ⟨3+(9+n),J,K,?_⟩
    rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd]
    change (zrun 9 (a true (push false L)
      (thin (pre [true,true] R)))).bind _=_
    rw [enter,Option.bind_some]
    exact hh

theorem startsThinHit {x L} (h : ThinHit .p (push (!x) L)) (R : Side) :
    ∃ n J K, zrun n (a x L (thin R))=some (d1 J K) := by
  obtain ⟨n,J,K,hh⟩ := thinHitSound h (push false R)
  exact ⟨9+n,J,K,by rw [zrunAdd,enter,Option.bind_some]; exact hh⟩

/-- A one-way scanner. The Q modes remember only the last two packets;
the pending prefix has at most two bits. -/
inductive Scan where
  | start (m : Mode) | zero (m : Mode) | one (m : Mode)
  | zz (m : Mode) | zo | oz (m : Mode) | hit | exit
  deriving DecidableEq

def readBit : Scan → Bool → Scan
  | .start m, false => .zero m
  | .start m, true => .one m
  | .zero m, false => .zz m
  | .zero _, true => .zo
  | .one m, false => .oz m
  | .one .qq, true => .zz .p
  | .one _, true => .exit
  | .zz .p, false => .one .p
  | .zz .p, true => .zero .p
  | .zz _, _ => .exit
  | .zo, false => .start .p
  | .zo, true => .hit
  | .oz m, _ => .start m.addQ
  | .hit, _ => .hit
  | .exit, _ => .exit

def feed : Nat → Scan → Side → Scan
  | 0,s,_ => s
  | n+1,s,L => feed n (readBit s (L 0)) (pop L)

theorem feedPrefix (bs : List Bool) (s : Scan) (L : Side) (n : Nat) :
    feed (bs.length+n) s (pre bs L)=feed n (bs.foldl readBit s) L := by
  induction bs generalizing s with
  | nil => simp [pre]
  | cons b bs ih =>
    change feed (bs.length+1+n) s (push b (pre bs L)) = _
    rw [show bs.length+1+n=(bs.length+n)+1 by omega]
    exact ih (readBit s b)

def Accepts (s : Scan) (L : Side) : Prop := ∃ n, feed n s L=.hit

theorem acceptPref {bs : List Bool} {s : Scan} {L : Side}
    (h : Accepts (bs.foldl readBit s) L) : Accepts s (pre bs L) := by
  obtain ⟨n,h⟩ := h
  exact ⟨bs.length+n, (feedPrefix bs s L n).trans h⟩

theorem hitImpliesAccepts {m L} (h : ThinHit m L) : Accepts (.start m) L := by
  induction h with
  | hit m L =>
    apply acceptPref (bs:=[false,true,true])
    exact ⟨0,rfl⟩
  | @packetP m L _ ih =>
    exact acceptPref (bs:=[false,true,false]) ih
  | @packetQ m L b _ ih =>
    cases b <;> exact acceptPref (bs:=[true,false,_]) ih
  | @thinF b L _ ih =>
    obtain ⟨n,H⟩ := ih
    cases n with
    | zero => contradiction
    | succ n =>
      apply acceptPref (bs:=[false,false,b])
      cases b <;> exact ⟨n,H⟩
  | @thinB L _ ih =>
    obtain ⟨n,H⟩ := ih
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => contradiction
      | succ n => exact acceptPref (bs:=[true,true]) ⟨n,H⟩

def pairs (bits : List Bool) : Side :=
  bits.foldr (fun b L => pre [false,b] L) zeroSide

def PairSafe : Scan → Prop
  | .one .p | .zero .p | .start .qp | .zz .qp | .zo | .exit => True
  | _ => False

theorem pairSafeNotHit {s : Scan} (h : PairSafe s) : s≠.hit := by
  rintro rfl
  exact h

theorem pairSafeOne {s : Scan} (h : PairSafe s) : readBit s false ≠ .hit := by
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [PairSafe,readBit]

theorem pairSafeTwo {s : Scan} (h : PairSafe s) (b : Bool) :
    PairSafe (readBit (readBit s false) b) := by
  cases s <;> (try (rename_i m; cases m)) <;> cases b <;> simp_all [PairSafe,readBit,Mode.addQ]

theorem noPairsAccept {s : Scan} (h : PairSafe s) (bs : List Bool) (n : Nat) :
    feed n s (pairs bs) ≠ .hit := by
  induction n using Nat.strongRecOn generalizing s bs with
  | ind n ih =>
    cases n with
    | zero => exact pairSafeNotHit h
    | succ n =>
      cases n with
      | zero =>
        cases bs <;> exact pairSafeOne h
      | succ n =>
        cases bs with
        | nil =>
          apply ih n (by omega) (pairSafeTwo h false) []
        | cons b bs =>
          exact ih n (by omega) (pairSafeTwo h b) bs

/-- No thin episode can halt if its old left tape consists entirely of
zero-first pairs, with an arbitrary finite bit list. The result is not
a global invariant: wide excursions can introduce an incompatible seam. -/
theorem pairedEntrance {x bs} :
    ¬ ThinHit .p (push (!x) (pairs bs)) := by
  intro H
  obtain ⟨n,h⟩ := hitImpliesAccepts H
  cases n with
  | zero => contradiction
  | succ n => cases x <;> exact noPairsAccept (s:=_) (by trivial) bs n h

theorem acceptPushIff (s : Scan) (b : Bool) (L : Side) :
    Accepts s (push b L) ↔ Accepts (readBit s b) L := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      change s=.hit at h
      subst s
      exact ⟨0,rfl⟩
    | succ n => exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,h⟩

theorem noHitOnZeros (s : Scan) (n : Nat) (h : s≠.hit) :
    feed n s zeroSide ≠ .hit := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    change feed n (readBit s false) zeroSide≠.hit
    apply ih
    cases s <;> (try (rename_i m; cases m)) <;> simp_all [readBit]

theorem acceptZerosIff (s : Scan) : Accepts s zeroSide ↔ s=.hit := by
  constructor
  · rintro ⟨n,h⟩
    by_cases hn : s=.hit
    · exact hn
    · exact False.elim (noHitOnZeros s n hn h)
  · rintro rfl
    exact ⟨0,rfl⟩

def pairPre (bs : List Bool) (L : Side) : Side :=
  bs.foldr (fun b T => pre [false,b] T) L

def pairStep (s : Scan) (b : Bool) : Scan :=
  readBit (readBit s false) b

theorem acceptPairPre (bs : List Bool) (L : Side) (s : Scan) :
    Accepts s (pairPre bs L) ↔ Accepts (bs.foldl pairStep s) L := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change Accepts s (push false (push b (pairPre bs L))) ↔
      Accepts (bs.foldl pairStep (pairStep s b)) L
    rw [acceptPushIff,acceptPushIff]
    exact ih _

theorem pairSafeFold (bs : List Bool) (s : Scan) (h : PairSafe s) :
    PairSafe (bs.foldl pairStep s) := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih _ (pairSafeTwo h b)

def entranceState (x : Bool) : Scan := readBit (.start .p) (!x)

/-- The scanner gives an exact digit cut at an isolated unpaired one:
all safe pair states except the pending 01 state exclude a thin halt. -/
theorem oneSeamScanner (x : Bool) (bs : List Bool) :
    Accepts (.start .p) (push (!x) (pairPre bs (push true zeroSide))) ↔
      bs.foldl pairStep (entranceState x) = .zo := by
  rw [acceptPushIff,acceptPairPre,acceptPushIff,acceptZerosIff]
  change readBit (bs.foldl pairStep (entranceState x)) true = .hit ↔ _
  have h : PairSafe (bs.foldl pairStep (entranceState x)) :=
    pairSafeFold _ _ (by cases x <;> trivial)
  generalize hs : bs.foldl pairStep (entranceState x) = s at *
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [PairSafe,readBit]

private theorem splitSide (L : Side) : pre [L 0,L 1,L 2] (tail3 L)=L := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change L (n+3)=L (n+1+1+1)
        congr 1 <;> omega

theorem feedExit (n : Nat) (L : Side) : feed n .exit L=.exit := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => exact ih _

/-- Completeness of the scanner for the thin halting language.
The potentially zero-progress 11/QQ restart is fused with its forced
00b packet, so the proof consumes strictly fewer old bits. -/
theorem acceptsImpliesHit (n : Nat) (m : Mode) (L : Side)
    (h : feed n (.start m) L=.hit) : ThinHit m L := by
  induction n using Nat.strongRecOn generalizing m L with
  | ind n ih =>
    rw [← splitSide L] at h ⊢
    generalize L 0 = a, L 1 = b, L 2 = c, tail3 L = T at *
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => cases m <;> cases a <;> contradiction
      | succ n =>
        cases n with
        | zero => cases m <;> cases a <;> cases b <;> contradiction
        | succ n =>
          cases a <;> cases b
          · cases m with
            | p =>
              apply ThinHit.thinF
              apply ih (n+1) (by omega) .p
              cases c <;> exact h
            | qp | qq =>
              cases c <;> exact False.elim (Scan.noConfusion ((feedExit n T).symm.trans h))
          · cases c with
            | false => exact ThinHit.packetP (ih n (by omega) .p T h)
            | true => exact ThinHit.hit m T
          · cases c <;> exact ThinHit.packetQ _ (ih n (by omega) m.addQ T h)
          · cases m with
            | p | qp =>
              change feed (n+1) .exit (push c T)=.hit at h
              rw [feedExit] at h
              contradiction
            | qq =>
              apply ThinHit.thinB
              change ThinHit .p (pre [false,false,c] T)
              apply ThinHit.thinF
              apply ih (n+1) (by omega) .p
              cases c <;> exact h

theorem scannerExact (m : Mode) (L : Side) :
    Accepts (.start m) L ↔ ThinHit m L := by
  exact ⟨fun ⟨n,h⟩ => acceptsImpliesHit n m L h, hitImpliesAccepts⟩

#print axioms scannerExact

inductive ThinLeave : Mode → Side → Prop
  | fQP (b L) : ThinLeave .qp (pre [false,false,b] L)
  | fQQ (b L) : ThinLeave .qq (pre [false,false,b] L)
  | bP (L) : ThinLeave .p (pre [true,true] L)
  | bQP (L) : ThinLeave .qp (pre [true,true] L)
  | packetP {m L} : ThinLeave .p L → ThinLeave m (pre [false,true,false] L)
  | packetQ {m L} (b : Bool) : ThinLeave m.addQ L → ThinLeave m (pre [true,false,b] L)
  | thinF {b L} : ThinLeave .p (push (!b) L) → ThinLeave .p (pre [false,false,b] L)
  | thinB {L} : ThinLeave .p (pre [false,false] L) → ThinLeave .qq (pre [true,true] L)

def Leaves (c : Zip) : Prop :=
  c.q=.a ∧ (c.r 3=false ∨ c.r 4=true)

theorem thinLeaveSound {m L} (h : ThinLeave m L) (R : Side) :
    ∃ n c, zrun n (d0 L (m.right R))=some c ∧ Leaves c := by
  induction h generalizing R with
  | fQP b L => exact ⟨3,_,fOnQ b L (P R),rfl,Or.inl rfl⟩
  | fQQ b L => exact ⟨3,_,fOnQ b L (Q R),rfl,Or.inl rfl⟩
  | bP L => exact ⟨10,_,bOnP L R,rfl,Or.inl rfl⟩
  | bQP L => exact ⟨3,_,bOnQP L R,rfl,Or.inr rfl⟩
  | @packetP m L h ih =>
    obtain ⟨n,c,hh,e⟩ := ih (m.right R)
    exact ⟨3+n,c,by rw [zrunAdd,left010,Option.bind_some]; exact hh,e⟩
  | @packetQ m L b h ih =>
    obtain ⟨n,c,hh,e⟩ := ih (m.qTail R)
    refine ⟨(if b then 5 else 7)+n,c,?_,e⟩
    rw [zrunAdd,left10,Option.bind_some]
    change zrun n (d0 L (Q (m.right R)))=_
    rw [qShift]
    exact hh
  | @thinF b L h ih =>
    obtain ⟨n,c,hh,e⟩ := ih (push false (push true R))
    refine ⟨3+(9+n),c,?_,e⟩
    rw [zrunAdd,Mode.right,fOnP,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh
  | @thinB L h ih =>
    obtain ⟨n,c,hh,e⟩ := ih (push false (pre [true,true] R))
    refine ⟨3+(9+n),c,?_,e⟩
    rw [zrunAdd,Mode.right,bOnQQ,Option.bind_some,zrunAdd,enter,Option.bind_some]
    exact hh

theorem feedHit (n : Nat) (L : Side) : feed n .hit L=.hit := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => exact ih _

theorem exitImpliesLeave (n : Nat) (m : Mode) (L : Side)
    (h : feed n (.start m) L=.exit) : ThinLeave m L := by
  induction n using Nat.strongRecOn generalizing m L with
  | ind n ih =>
    rw [← splitSide L] at h ⊢
    generalize L 0 = a, L 1 = b, L 2 = c, tail3 L = T at *
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => cases m <;> cases a <;> contradiction
      | succ n =>
        cases n with
        | zero =>
          cases m <;> cases a <;> cases b <;>
            first | contradiction | exact ThinLeave.bP _ | exact ThinLeave.bQP _
        | succ n =>
          cases a <;> cases b
          · cases m with
            | p =>
              apply ThinLeave.thinF
              apply ih (n+1) (by omega) .p
              cases c <;> exact h
            | qp => exact ThinLeave.fQP c T
            | qq => exact ThinLeave.fQQ c T
          · cases c with
            | false => exact ThinLeave.packetP (ih n (by omega) .p T h)
            | true =>
              change feed n .hit T=.exit at h
              rw [feedHit] at h
              contradiction
          · cases c <;> exact ThinLeave.packetQ _ (ih n (by omega) m.addQ T h)
          · cases m with
            | p => exact ThinLeave.bP _
            | qp => exact ThinLeave.bQP _
            | qq =>
              apply ThinLeave.thinB
              change ThinLeave .p (pre [false,false,c] T)
              apply ThinLeave.thinF
              apply ih (n+1) (by omega) .p
              cases c <;> exact h

theorem zerosResolve (s : Scan) : feed 9 s zeroSide=.hit ∨ feed 9 s zeroSide=.exit := by
  cases s <;> (try (rename_i m; cases m)) <;> decide

/-- All finite thin entrances have a literal stop or an exact nonthin
A exit. The accepting outcome is decided only by the finite old left. -/
theorem finiteThinEpisode (x : Bool) (bits : List Bool) (R : Side) :
    let L := pre bits zeroSide
    (Accepts (.start .p) (push (!x) L) ∧
      ∃ n J K, zrun n (a x L (thin R))=some (d1 J K)) ∨
    (¬ Accepts (.start .p) (push (!x) L) ∧
      ∃ n c, zrun n (a x L (thin R))=some c ∧ Leaves c) := by
  dsimp only
  let bs := (!x)::bits
  let f := bs.foldl readBit (.start .p)
  rcases zerosResolve f with h|h
  · have H : Accepts (.start .p) (push (!x) (pre bits zeroSide)) :=
      acceptPref (bs:=bs) ⟨9,h⟩
    exact Or.inl ⟨H,startsThinHit ((scannerExact _ _).mp H) R⟩
  · have h' : feed (bs.length+9) (.start .p) (push (!x) (pre bits zeroSide))=.exit :=
      (feedPrefix bs (.start .p) zeroSide 9).trans h
    obtain ⟨n,c,j,e⟩ := thinLeaveSound (exitImpliesLeave _ _ _ h') (push false R)
    apply Or.inr
    refine ⟨?_,9+n,c,?_,e⟩
    · have h0 : f≠.hit := by rintro h'; rw [h',feedHit] at h; contradiction
      have I (bs : List Bool) (s : Scan) (L : Side) :
          Accepts s (pre bs L) ↔ Accepts (bs.foldl readBit s) L := by
        induction bs generalizing s with
        | nil => rfl
        | cons b bs ih =>
          change Accepts s (push b (pre bs L)) ↔ Accepts (bs.foldl readBit (readBit s b)) L
          exact (acceptPushIff _ _ _).trans (ih _)
      intro H
      exact h0 ((acceptZerosIff f).mp ((I bs (.start .p) zeroSide).mp H))
    · rw [zrunAdd,enter,Option.bind_some]
      exact j

#print axioms finiteThinEpisode

def preparedWide : Zip :=
  a false (push true zeroSide)
    (pre [true,false,true,false,true,false,true,false,true,true,true,true,true,false,true] zeroSide)

theorem preparedWideD1 : ∃ c, zrun 51 preparedWide=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms oneSeamScanner
#print axioms preparedWideD1

#print axioms pairedEntrance

#print axioms enter
#print axioms startsThinHit
end BB6.F368.ThinGate
