import H452EscapeInvariantCertificate
import H452EscapePeel

namespace BB6.H452.EscapeInvariant
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.LadderSupport
open BB6.H452.EscapeInvariantCertificate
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
    (G : accepts (BB6.H452.EscapeGuard.clamp (decide (q=.C))) x=true)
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

theorem someEncodingRejected {s : Cfg} (h : Reach s) :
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
    have H := BB6.H452.EscapeGuard.clampSound q x hs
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

open BB6.H452.ShortRail (Stream cfg tape put)
open BB6.H452.EntrancePeel (P S B blocks GShort GLong followA followC)

def pTile : List Bool := [true,true,true,false,true,true,false]
def aStem : List Bool := [true,true,false,true,true,false]
def cStem : List Bool := [true,true,true,true,true,true,false,true,true,false]
def aRight : List Bool := [true,false,false,true,true,false,true,true,true,false]
def cRight : List Bool := [true,false,true,true,true,false]
def shortGate : List Bool := [true,true,true,false,false,true,false]
def longGate : List Bool := [true,true,true,false,false,true,true,true]

def repeats : Nat → List Bool
  | 0 => []
  | n+1 => pTile ++ repeats n

private theorem enterA :
    (beforeStates .A).all (fun s => decide
      (read d0 (d0.tick (d0.tick (read d0 s aRight.reverse) .mark) (.bit false)) aStem ∈ loopA)) = true := by
  decide +kernel

private theorem enterC :
    (beforeStates .C).all (fun s => decide
      (read d2 (d2.tick (d2.tick (read d2 s cRight.reverse) .mark) (.bit true)) cStem ∈ loopC)) = true := by
  decide +kernel

private theorem loopRead (d : Reader Nat) (loop : List Nat) (k s : Nat) (H : s∈loop)
    (closed : loop.all (fun s => decide (read d s pTile∈loop))=true) :
    read d s (repeats k)∈loop := by
  induction k generalizing s with
  | zero => exact H
  | succ k ih =>
    rw [repeats,readAppend]
    exact ih _ (of_decide_eq_true (List.all_eq_true.mp closed _ H))

private theorem endRead (d : Reader Nat) (last : List Nat) (L : List Bool) (s : Nat) (H : s∈last)
    (ok : last.all d.final=true)
    (stay : ∀ b : Bool, last.all (fun q => decide (d.tick q (.bit b)∈last))=true) :
    d.final (read d s L)=true := by
  induction L generalizing s with
  | nil => exact List.all_eq_true.mp ok _ H
  | cons b L ih => exact ih _ (of_decide_eq_true (List.all_eq_true.mp (stay b) _ H))

private theorem acceptA (k : Nat) (g L R : List Bool)
    (shape : g=shortGate ∨ g=longGate) :
    accepts (bad .A) ⟨false,aStem++repeats k++g++L,aRight++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let q := read d0 d0.seed R.reverse
  have B : q∈beforeStates .A := readBefore .A R.reverse _ (beforeRoot .A)
  have S := of_decide_eq_true (List.all_eq_true.mp enterA _ B)
  let mid := read d0 (read d0 (d0.tick (d0.tick (read d0 q aRight.reverse) .mark) (.bit false)) aStem) (repeats k)
  have U : mid ∈ loopA := loopRead d0 loopA k _ S (by decide +kernel)
  have N : read d0 mid g ∈ endA := by
    rcases shape with rfl|rfl
    · exact of_decide_eq_true (List.all_eq_true.mp (show loopA.all (fun z => decide (read d0 z shortGate∈endA))=true by decide +kernel) _ U)
    · exact of_decide_eq_true (List.all_eq_true.mp (show loopA.all (fun z => decide (read d0 z longGate∈endA))=true by decide +kernel) _ U)
  exact endRead d0 endA L _ N (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

private theorem acceptC (k : Nat) (g L R : List Bool)
    (shape : g=shortGate ∨ g=longGate) :
    accepts (bad .C) ⟨true,cStem++repeats k++g++L,cRight++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let q := read d2 d2.seed R.reverse
  have B : q∈beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have S := of_decide_eq_true (List.all_eq_true.mp enterC _ B)
  let mid := read d2 (read d2 (d2.tick (d2.tick (read d2 q cRight.reverse) .mark) (.bit true)) cStem) (repeats k)
  have U : mid ∈ loopC := loopRead d2 loopC k _ S (by decide +kernel)
  have N : read d2 mid g ∈ endC := by
    rcases shape with rfl|rfl
    · exact of_decide_eq_true (List.all_eq_true.mp (show loopC.all (fun z => decide (read d2 z shortGate∈endC))=true by decide +kernel) _ U)
    · exact of_decide_eq_true (List.all_eq_true.mp (show loopC.all (fun z => decide (read d2 z longGate∈endC))=true by decide +kernel) _ U)
  exact endRead d2 endC L _ N (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

def paste : List Bool → Stream → Stream
  | [], U => U
  | b::w, U => b ::: paste w U

private theorem pasteAppend (a b : List Bool) (U : Stream) :
    paste (a++b) U=paste a (paste b U) := by
  induction a with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,paste,ih]

private theorem pasteRepeat (k : Nat) (U : Stream) :
    paste (repeats k) U = blocks P k U := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeats,pasteAppend,ih]
    rfl

private theorem fill (w x : List Bool) (U : Stream)
    (H : ∀ i, read0 x i = paste w U i) (i : Nat) :
    read0 (w++x.drop w.length) i=read0 x i := by
  induction w generalizing x i with
  | nil => rfl
  | cons b w ih =>
    cases x with
    | nil =>
      have B : b=false := (H 0).symm
      subst b
      cases i with
      | zero => rfl
      | succ i => simpa only [List.drop_nil, List.cons_append, read0] using ih [] (fun i=>H (i+1)) i
    | cons a x =>
      have B : a=b := H 0
      subst a
      cases i with
      | zero => rfl
      | succ i => exact ih x (fun i=>H (i+1)) i

private theorem reachWord (q : Mode) (head : Bool) (lp rp : List Bool) (L R : Stream)
    (H : Reach (cfg q (head ::: paste lp L) (paste rp R))) :
    ∃ U V : List Bool, Reach (literal q ⟨head,lp++U,rp++V⟩) := by
  obtain ⟨p,x,E,_⟩ := someEncodingRejected H
  have Q : q=p := congrArg Cfg.mode E
  subst p
  have HE := congrArg Cfg.tape E
  have hx : x.head=head := (congrFun HE 0).symm
  have hL (i : Nat) : read0 x.left i = paste lp L i := by
    have H := congrFun HE (-((i+1 : Nat) : Int))
    change tape (head ::: paste lp L) (paste rp R) (-((i+1 : Nat) : Int)) = _ at H
    rw [BB6.H452.ShortRail.tapeLeft] at H
    exact H.symm
  have hR (i : Nat) : read0 x.right i = paste rp R i := by
    have H := congrFun HE ((i : Int)+1)
    change tape (head ::: paste lp L) (paste rp R) ((i : Int)+1) = _ at H
    rw [BB6.H452.ShortRail.tapeRight] at H
    exact H.symm
  refine ⟨x.left.drop lp.length,x.right.drop rp.length,?_⟩
  have W : cells ⟨head,lp++x.left.drop lp.length,rp++x.right.drop rp.length⟩ = cells x := by
    funext j
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact hx.symm
      | succ i => exact fill rp x.right R hR i
    | negSucc i => exact fill lp x.left L hL i
  have W' := congrArg (Cfg.mk q) W
  change literal q _ = literal q x at W'
  rw [W',← E]
  exact H

private theorem suffixZero (i : Nat) (T : Stream) :
    (fun j => blocks S i (B T) (j+3)) =
      (false ::: fun j => blocks S i (B T) (j+4)) := by
  funext j
  cases j with
  | zero => cases i <;> rfl
  | succ j => rfl

theorem noFollowA (m i : Nat) (G T g : Stream) (H : g=GShort G ∨ g=GLong G) :
    ¬ Reach (followA m i g T) := by
  intro r
  let Z : Stream := fun j => blocks S i (B T) (j+4)
  have Y : ∃ w, (w=shortGate ∨ w=longGate) ∧ g=paste w G := by
    rcases H with rfl|rfl
    · exact ⟨shortGate,Or.inl rfl,rfl⟩
    · exact ⟨longGate,Or.inr rfl,rfl⟩
  obtain ⟨w,shape,E⟩ := Y
  have W : followA m i g T = cfg .A
      (false ::: paste (aStem++repeats m++w) G) (paste aRight Z) := by
    rw [E,pasteAppend,pasteAppend,pasteRepeat]
    unfold followA
    rw [suffixZero]
    rfl
  rw [W] at r
  obtain ⟨L,R,root⟩ := reachWord .A false _ _ G Z r
  have a := acceptA m w L R shape
  have b := allEncodingsRejected .A _ root
  have h : (aStem++repeats m++w)++L=aStem++repeats m++w++L := by simp
  rw [h,a] at b
  cases b

theorem noFollowC (m i : Nat) (G T g : Stream) (H : g=GShort G ∨ g=GLong G) :
    ¬ Reach (followC m i g T) := by
  intro r
  let Z : Stream := fun j => blocks S i (B T) (j+4)
  have Y : ∃ w, (w=shortGate ∨ w=longGate) ∧ g=paste w G := by
    rcases H with rfl|rfl
    · exact ⟨shortGate,Or.inl rfl,rfl⟩
    · exact ⟨longGate,Or.inr rfl,rfl⟩
  obtain ⟨w,shape,E⟩ := Y
  have W : followC m i g T = cfg .C
      (true ::: paste (cStem++repeats m++w) G) (paste cRight Z) := by
    rw [E,pasteAppend,pasteAppend,pasteRepeat]
    unfold followC
    rw [suffixZero]
    rfl
  rw [W] at r
  obtain ⟨L,R,root⟩ := reachWord .C true _ _ G Z r
  have a := acceptC m w L R shape
  have b := allEncodingsRejected .C _ root
  have h : (cStem++repeats m++w)++L=cStem++repeats m++w++L := by simp
  rw [h,a] at b
  cases b

open BB6.H452.EntrancePeel (gateThreeLeadingEscape escape)
open BB6.H452.ShortOriginTransport (Tiles CHeadSeven)
open BB6.H452.CoupledOrigin (LongChain)
open BB6.H452.GateTileOrigin (AtGateArm)

/-- The short alternative is impossible at either three-leading-one
gate, uniformly in the number of W blocks. The all-long alternative
and the other halt-gate arms are not ruled out here. -/
theorem forcedLongAll (n : Nat) {s : Cfg}
    (r : Reach s) (arm : AtGateArm s) (tiles : Tiles s.tape (n+1)) (G : Stream)
    (shape : (fun i : Nat => s.tape (-(i : Int))) = GShort G ∨
             (fun i : Nat => s.tape (-(i : Int))) = GLong G) :
    ∃ u, Reach u ∧ CHeadSeven u ∧ LongChain (n+1) u s := by
  rcases gateThreeLeadingEscape n r arm tiles G shape with ⟨j,hj,a,ha,E⟩|long
  · have m : j-a=(j-a-1)+1 := by omega
    rw [m] at E
    rcases BB6.H452.EntrancePeel.followEscape (j-a-1) a _ _ E with h|h
    · exact False.elim (noFollowA _ _ G _ _ shape h)
    · exact False.elim (noFollowC _ _ G _ _ shape h)
  · exact long

def pTail : List Bool := [true,true,false,true,true,false]
def gStem (three : Bool) : List Bool :=
  if three then [true,true,true,false,false] else [true,true,false,false]
def oddTail : Nat → List Bool
  | 0 => [true,false]
  | n+1 => true :: true :: oddTail n

private theorem readAbsorb19 (w : List Bool) : read d2 19 w=19 := by
  induction w with
  | nil => rfl
  | cons b w h =>
    change read d2 (d2.tick 19 (.bit b)) w=19
    have e : d2.tick 19 (.bit b)=19 := by cases b <;> decide +kernel
    rw [e,h]

private theorem invalidC (rp : List Bool)
    (sel : rp=[false] ∨ rp=[true,true] ∨ rp=[true,false,false,false])
    (m k : Nat) (three : Bool) (L R : List Bool) :
    accepts (bad .C) ⟨true,pTail++repeats m++gStem three++oddTail k++L,rp++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let start := read d2 d2.seed R.reverse
  have B : start ∈ beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have V : (beforeStates .C).all (fun s => decide
      (read d2 (d2.tick (d2.tick (read d2 s rp.reverse) .mark) (.bit true)) pTail=19))=true := by
    rcases sel with rfl|rfl|rfl <;> decide +kernel
  change d2.final (read d2 (read d2 (read d2 (read d2 (read d2
    (d2.tick (d2.tick (read d2 start rp.reverse) .mark) (.bit true)) pTail)
    (repeats m)) (gStem three)) (oddTail k)) L) = true
  simp only [of_decide_eq_true (List.all_eq_true.mp V _ B),readAbsorb19]
  decide +kernel

/-- An older C with a nonempty P stack above either odd halt-left word
cannot have a right tape outside the union of the two tile prefixes
1001 and 101. This does not yet rule out mixed backward continuations. -/
theorem invalidLongRight (rp : List Bool)
    (sel : rp=[false] ∨ rp=[true,true] ∨ rp=[true,false,false,false])
    (m k : Nat) (three : Bool) (L R : Stream) :
    ¬ Reach (cfg .C (true ::: paste (pTail++repeats m++gStem three++oddTail k) L) (paste rp R)) := by
  intro hr
  obtain ⟨U,V,W⟩ := reachWord .C true _ _ L R hr
  have a := invalidC rp sel m k three U V
  have b := allEncodingsRejected .C _ W
  have h : (pTail++repeats m++gStem three++oddTail k)++U =
      pTail++repeats m++gStem three++oddTail k++U := by simp
  rw [h,a] at b
  cases b

#print axioms invalidLongRight

#print axioms forcedLongAll
end BB6.H452.EscapeInvariant
