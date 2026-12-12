import H452LadderCertificate
import H452LadderSeams

namespace BB6.H452.LadderExclusion
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.LadderSupport
open BB6.H452.LadderCertificate
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def read (d : Reader Nat) (s : Nat) (w : List Bool) : Nat :=
  (w.map Sym.bit).foldl d.tick s
private theorem readAppend (d : Reader Nat) (s : Nat) (x y : List Bool) :
    read d s (x++y)=read d (read d s x) y := by
  simp [read,List.foldl_append]

private theorem beforeRoot (q : Mode) : (bad q).seed ∈ beforeStates q := by cases q <;> decide
private theorem rightZeroRoot (q : Mode) :
    (bad q).tick (bad q).seed (.bit false)=(bad q).seed := by cases q <;> decide
private theorem beforeStep (q : Mode) (b : Bool) :
    (beforeStates q).all (fun s => decide ((bad q).tick s (.bit b)∈beforeStates q))=true := by
  cases q <;> cases b <;> decide
private theorem switch (q : Mode) (b : Bool) :
    (beforeStates q).all
      (fun s => decide ((bad q).tick ((bad q).tick s .mark) (.bit b)∈afterStates q))=true := by
  cases q <;> cases b <;> decide
private theorem afterStep (q : Mode) (b : Bool) :
    (afterStates q).all (fun s => decide ((bad q).tick s (.bit b)∈afterStates q))=true := by
  cases q <;> cases b <;> decide
private theorem afterPad (q : Mode) :
    (afterStates q).all (fun s => decide ((bad q).final ((bad q).tick s (.bit false))=(bad q).final s))=true := by
  cases q <;> decide

private theorem readBefore (q : Mode) (w : List Bool) (s : Nat) (H : s∈beforeStates q) :
    read (bad q) s w ∈ beforeStates q := by
  induction w generalizing s with
  | nil => exact H
  | cons b w ih => exact ih _ (of_decide_eq_true (List.all_eq_true.mp (beforeStep q b) _ H))

private theorem readAfter (q : Mode) (w : List Bool) (s : Nat) (H : s∈afterStates q) :
    read (bad q) s w ∈ afterStates q := by
  induction w generalizing s with
  | nil => exact H
  | cons b w ih => exact ih _ (of_decide_eq_true (List.all_eq_true.mp (afterStep q b) _ H))

private theorem finalPad (q : Mode) (n s : Nat) (H : s∈afterStates q) :
    (bad q).final (read (bad q) s (zpad n))=(bad q).final s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [zpad,List.replicate_succ]
    change (bad q).final (read (bad q) ((bad q).tick s (.bit false)) (zpad n))=_
    rw [ih _ (of_decide_eq_true (List.all_eq_true.mp (afterStep q false) _ H))]
    exact of_decide_eq_true (List.all_eq_true.mp (afterPad q) _ H)

private theorem readRightPad (q : Mode) (n : Nat) :
    read (bad q) (bad q).seed (zpad n)=(bad q).seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zpad,List.replicate_succ]
    change read (bad q) ((bad q).tick (bad q).seed (.bit false)) (zpad n)=_
    rw [rightZeroRoot,ih]

private theorem acceptsRead (q : Mode) (x : Word) :
    accepts (bad q) x=
      let d := bad q
      d.final (read d (d.tick (d.tick (read d d.seed x.right.reverse) .mark) (.bit x.head)) x.left) := by
  unfold accepts encode read
  simp only [List.foldl_append,List.foldl_cons]

theorem rightPadding (q : Mode) (x : Word) (n : Nat) :
    accepts (bad q) {x with right:=x.right++zpad n}=accepts (bad q) x := by
  rw [acceptsRead,acceptsRead]
  simp only [List.reverse_append,zpad,List.reverse_replicate]
  rw [readAppend,show List.replicate n false=zpad n from rfl,readRightPad]

theorem leftPadding (q : Mode) (x : Word) (n : Nat) :
    accepts (bad q) {x with left:=x.left++zpad n}=accepts (bad q) x := by
  rw [acceptsRead,acceptsRead]
  change (bad q).final (read (bad q) _ (x.left++zpad n))=(bad q).final _
  rw [readAppend]
  have A := readBefore q x.right.reverse _ (beforeRoot q)
  have B := of_decide_eq_true (List.all_eq_true.mp (switch q x.head) _ A)
  exact finalPad _ _ _ (readAfter q x.left _ B)

private theorem allZeroPad (s : List Bool) (T : ∀ i, read0 s i=false) :
    s=zpad s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have E : b=false := T 0
    subst b
    change false::s=false::zpad s.length
    rw [←ih (fun i=>T (i+1))]

private theorem comparable (u v : List Bool) (E : ∀ i, read0 u i=read0 v i) :
    (∃ n, u=v++zpad n) ∨ (∃ n, v=u++zpad n) := by
  induction u generalizing v with
  | nil => exact Or.inr ⟨v.length,allZeroPad v (fun i=>(E i).symm)⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl ⟨(a::u).length,allZeroPad _ (fun i=>E i)⟩
    | cons b v =>
      have B : a=b := E 0
      subst b
      rcases ih v (fun i=>E (i+1)) with ⟨n,N⟩|⟨n,N⟩
      · exact Or.inl ⟨n,by rw [List.cons_append,N]⟩
      · exact Or.inr ⟨n,by rw [List.cons_append,N]⟩

private theorem tapeEqAccept (q : Mode) (x y : Word) (E : cells x=cells y) :
    accepts (bad q) x=accepts (bad q) y := by
  obtain ⟨b,L,R⟩ := x
  obtain ⟨c,U,V⟩ := y
  have B : b=c := congrFun E 0
  subst c
  have CL : ∀ i, read0 L i=read0 U i := fun i=>congrFun E (.negSucc i)
  have CR : ∀ i, read0 R i=read0 V i := fun i=>congrFun E (.ofNat (i+1))
  have Ls : accepts (bad q) ⟨b,L,R⟩=accepts (bad q) ⟨b,U,R⟩ := by
    rcases comparable L U CL with ⟨n,H⟩|⟨n,H⟩
    · subst L; exact leftPadding q ⟨b,U,R⟩ n
    · subst U; exact (leftPadding q ⟨b,L,R⟩ n).symm
  have Rs : accepts (bad q) ⟨b,U,R⟩=accepts (bad q) ⟨b,U,V⟩ := by
    rcases comparable R V CR with ⟨n,H⟩|⟨n,H⟩
    · subst R; exact rightPadding q ⟨b,U,V⟩ n
    · subst V; exact (rightPadding q ⟨b,U,R⟩ n).symm
  exact Ls.trans Rs

private theorem backward (q t : Mode) (x : Word) (b w r : Bool)
    (I : instruction q b=some (w,(if r then 1 else -1),t))
    (G : accepts (clamp (decide (q=.C))) x=true)
    (H : accepts (preReader (bad t) b w r) x=true) : accepts (bad q) x=true := by
  cases q <;> cases b <;> cases r <;> simp [instruction] at I
  all_goals rcases I with ⟨rfl,rfl⟩
  exact rule0 x H G
  exact rule1 x H G
  exact rule2 x H G
  exact rule3 x H G
  exact rule4 x H G
  exact rule5 x H G
  exact rule6 x H G
  exact rule7 x H G
  exact rule8 x H G
  exact rule9 x H G
  exact rule11 x H G

private theorem instrDir {q t : Mode} {b w : Bool} {d : Int}
    (H : instruction q b=some (w,d,t)) : d=1 ∨ d=(-1) := by
  cases q <;> cases b <;> simp [instruction] at H <;> omega

private theorem someEncodingRejected {s : Cfg} (h : Reach s) :
    ∃ q x, s=literal q x ∧ accepts (bad q) x=false := by
  induction h with
  | initial =>
    have E : literal .A ⟨false,[],[]⟩=blank := by
      unfold literal blank
      congr 1
      funext i
      cases i with
      | ofNat n => cases n <;> rfl
      | negSucc n => rfl
    exact ⟨.A,⟨false,[],[]⟩,E.symm,by decide⟩
  | @next s t hs ht ih =>
    obtain ⟨q,x,rfl,notHere⟩ := ih
    have H := clampSound q x hs
    cases act : instruction q x.head with
    | none =>
      change (instruction q x.head).map _=some t at ht
      rw [act] at ht
      cases ht
    | some a =>
      obtain ⟨w,d,q'⟩ := a
      change (instruction q x.head).map _=some t at ht
      rw [act] at ht
      rcases instrDir act with rfl|rfl
      · change some ⟨q',moved 1 w (cells x)⟩=some t at ht
        rw [←cellsRight] at ht
        have E : t=literal q' (rightMove w x) := (Option.some.inj ht).symm
        refine ⟨q',rightMove w x,E,?_⟩
        cases b : accepts (bad q') (rightMove w x)
        · rfl
        · have C : accepts (preReader (bad q') x.head w true) x=true := by
            rw [preRightExact,b]; simp
          have F := backward q q' x x.head w true act H C
          rw [notHere] at F
          cases F
      · change some ⟨q',moved (-1) w (cells x)⟩=some t at ht
        rw [←cellsLeft] at ht
        have E : t=literal q' (leftMove w x) := (Option.some.inj ht).symm
        refine ⟨q',leftMove w x,E,?_⟩
        cases b : accepts (bad q') (leftMove w x)
        · rfl
        · have C : accepts (preReader (bad q') x.head w false) x=true := by
            rw [preLeftExact,b]; simp
          have F := backward q q' x x.head w false act H C
          rw [notHere] at F
          cases F

theorem allEncodingsRejected (q : Mode) (x : Word) (H : Reach (literal q x)) :
    accepts (bad q) x=false := by
  obtain ⟨p,y,E,Y⟩ := someEncodingRejected H
  have P : q=p := congrArg Cfg.mode E
  subst p
  have C : cells x=cells y := congrArg Cfg.tape E
  rw [tapeEqAccept q x y C,Y]

open BB6.H452.TurnLadder (firstTurn tile cap)
open BB6.H452.DirectionalStar (copies)

private theorem legalLayer (tab : Array (List Nat)) (w : List Bool) (i s : Nat)
    (I : w.length+i≤5) (Q : s∈tab.getD i [])
    (Step : ∀ j<5, ∀ b : Bool, (tab.getD j []).all
      (fun p => decide (d2.tick p (.bit b)∈tab.getD (j+1) []))=true) :
    read d2 s w ∈ tab.getD (i+w.length) [] := by
  induction w generalizing i s with
  | nil => simpa [read] using Q
  | cons b w ih =>
    have H : i<5 := by simp at I; omega
    have B := of_decide_eq_true (List.all_eq_true.mp (Step i H b) _ Q)
    have E : w.length+(i+1)≤5 := by simp at I; omega
    have T := ih (i+1) _ E B
    change read d2 (d2.tick s (.bit b)) w ∈ tab.getD (i+(w.length+1)) []
    simpa [show i+(w.length+1)=(i+1)+w.length by omega] using T

private theorem rightStep (i : Nat) (H : i<5) (b : Bool) :
    (tailRight.getD i []).all (fun p => decide (d2.tick p (.bit b)∈tailRight.getD (i+1) []))=true := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

private theorem leftStep (i : Nat) (H : i<5) (b : Bool) :
    (tailLeft.getD i []).all (fun p => decide (d2.tick p (.bit b)∈tailLeft.getD (i+1) []))=true := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

def postRight (s : Nat) : Nat :=
  d2.tick (d2.tick (d2.tick (read d2 s [false,false,true]) .mark) (.bit false)) (.bit false)

private theorem repeatEntry (i : Nat) (H : i≤5) :
    (tailRight.getD i []).all (fun s => decide (postRight s ∈ repeatStates))=true := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem repeatStep :
    repeatStates.all (fun s => decide (read d2 s tile ∈ repeatStates))=true := by decide

private theorem repeatRead (n s : Nat) (H : s∈repeatStates) :
    read d2 s (copies tile n) ∈ repeatStates := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih =>
    rw [copies,readAppend]
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp repeatStep _ H))

private theorem capEntry :
    repeatStates.all (fun s => decide (read d2 s cap∈tailLeft.getD 0 []))=true := by decide

private theorem leftFinal (i : Nat) (H : i≤5) :
    (tailLeft.getD i []).all d2.final=true := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem ladderAccepted (n : Nat) (L R : List Bool) (HL : L.length≤5) (HR : R.length≤5) :
    accepts (bad .C) (firstTurn (copies tile n++(cap++L)) R)=true := by
  have XR : R.reverse.length+0≤5 := by simpa using HR
  have A := legalLayer tailRight R.reverse 0 0 XR (by decide) rightStep
  simp only [Nat.zero_add,List.length_reverse] at A
  have B := of_decide_eq_true (List.all_eq_true.mp (repeatEntry R.length HR) _ A)
  have D := repeatRead n _ B
  have E := of_decide_eq_true (List.all_eq_true.mp capEntry _ D)
  have F := legalLayer tailLeft L 0 _ (by simpa using HL) E leftStep
  rw [acceptsRead]
  change d2.final
     (read d2 (d2.tick (d2.tick (read d2 0 (([true,false,false]++R).reverse)) .mark) (.bit false))
       (false::(copies tile n++(cap++L))))=true
  rw [List.reverse_append,readAppend]
  change d2.final (read d2 (postRight (read d2 0 R.reverse)) (copies tile n++(cap++L)))=true
  rw [readAppend,readAppend]
  exact List.all_eq_true.mp (leftFinal L.length HL) _ (by simpa using F)

theorem noBoundedTailTurnLadder (n : Nat) (L R : List Bool)
    (HL : L.length≤5) (HR : R.length≤5) :
    ¬ Reach (literal .C (firstTurn (copies tile n++(cap++L)) R)) := by
  intro H
  have E := allEncodingsRejected _ _ H
  rw [ladderAccepted n L R HL HR] at E
  cases E

#print axioms noBoundedTailTurnLadder
theorem haltingLadderNotFromBlank (n : Nat) (L R : List Bool) (HL : L.length≤5) (HR : R.length≤5) :
    HaltsAt (18+15*n) (literal .C (firstTurn (copies tile n++(cap++L)) R)) ∧
    ¬ Reach (literal .C (firstTurn (copies tile n++(cap++L)) R)) := by
  refine ⟨?_,noBoundedTailTurnLadder n L R HL HR⟩
  rw [show 18+15*n=12+(15*n+6) by omega]
  exact BB6.H452.TurnLadder.preparedStopFromActualTurn n L R

#print axioms haltingLadderNotFromBlank
end BB6.H452.LadderExclusion
