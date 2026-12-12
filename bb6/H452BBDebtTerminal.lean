import H452BBDebtTerminalCertificate
import H452MixedEntrance
import H452BBDebt

namespace BB6.H452.BBDebtTerminal
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.LadderSupport
open BB6.H452.BBDebtTerminalCertificate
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

open BB6.H452.ShortRail (Stream cfg tape put cut)
open BB6.H452.AtomicCover hiding MixedC0
open BB6.H452.AtomicInverse (shortOrigin splitStream)

private theorem endRead (d : Reader Nat) (last : List Nat) (L : List Bool) (s : Nat) (H : s∈last)
    (ok : last.all d.final=true)
    (stay : ∀ b : Bool, last.all (fun q => decide (d.tick q (.bit b)∈last))=true) :
    d.final (read d s L)=true := by
  induction L generalizing s with
  | nil => exact List.all_eq_true.mp ok _ H
  | cons b L ih => exact ih _ (of_decide_eq_true (List.all_eq_true.mp (stay b) _ H))

def paste : List Bool → Stream → Stream
  | [], U => U
  | b::w, U => b ::: paste w U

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


def powers (v : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => powers v n ++ v

private theorem appendReversePower (v : List Bool) (n : Nat) :
    (powers v n).reverse=powers v.reverse n := by
  have swap (k : Nat) : v.reverse ++ powers v.reverse k = powers v.reverse k ++ v.reverse := by
    induction k with
    | zero => simp [powers]
    | succ k ih =>
      change v.reverse ++ (powers v.reverse k ++ v.reverse) =
        (powers v.reverse k ++ v.reverse) ++ v.reverse
      rw [← List.append_assoc, ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powers,List.reverse_append,ih]
    exact swap n

private theorem fixedPowers (s : Nat) (v : List Bool) (h : read d0 s v = s) (n : Nat) :
    read d0 s (powers v n)=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change read d0 s (powers v n ++ v)=s
    rw [readAppend,ih,h]


def rightWord (n : Nat) : List Bool :=
  powers [true] n ++ [true,true,false,false,false,false,false,true,false,false,true,false,false]

def leftWord (three long : Bool) : List Bool :=
  if three then if long then [true,false,true,true,false,true,true,true,false,false,true,true,true] else [true,false,true,true,false,true,true,true,false,false,true,false]
  else if long then [true,false,true,true,false,false,true,true,true] else [true,false,true,true,false,false,true,false]

private theorem loopRail (n s : Nat) (H : s∈cycle) :
    read d0 s (powers ([true] : List Bool).reverse n)∈cycle := by
  induction n with
  | zero => exact H
  | succ n ih =>
    rw [powers,readAppend]
    exact of_decide_eq_true (List.all_eq_true.mp
      (show cycle.all (fun s => decide (read d0 s ([true] : List Bool).reverse∈cycle))=true
        by decide +kernel) _ ih)

private theorem acceptTerminal (n : Nat) (three long : Bool) (L R : List Bool) :
    accepts (bad .A) ⟨true,leftWord three long++L,rightWord n++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,rightWord,List.reverse_append,appendReversePower,readAppend]
  let start := read d0 d0.seed R.reverse
  have B : start∈beforeStates .A := readBefore .A R.reverse _ (beforeRoot .A)
  have init : (beforeStates .A).all (fun s => decide
      (read d0 s ([true,true,false,false,false,false,false,true,false,false,true,false,false] : List Bool).reverse∈cycle))=true :=
    by decide +kernel
  let s := read d0 start ([true,true,false,false,false,false,false,true,false,false,true,false,false] : List Bool).reverse
  have C : s∈cycle := of_decide_eq_true (List.all_eq_true.mp init _ B)
  have D := loopRail n s C
  have mid : cycle.all (fun i => decide (read d0 (d0.tick (d0.tick i .mark) (.bit true))
      (leftWord three long)=97))=true := by cases three <;> cases long <;> decide +kernel
  have W := of_decide_eq_true (List.all_eq_true.mp mid _ D)
  rw [W]
  exact endRead d0 terminalStates L 97 (by decide) (by decide +kernel)
    (fun b=>by cases b <;> decide +kernel)

theorem noTerminal (n : Nat) (three long : Bool) (L R : Stream) :
    ¬ Reach (cfg .A (true ::: paste (leftWord three long) L) (paste (rightWord n) R)) := by
  intro H
  obtain ⟨u,v,root⟩ := reachWord .A true _ _ L R H
  have e := allEncodingsRejected .A _ root
  rw [acceptTerminal n three long u v] at e
  cases e

open BB6.H452.BBDebt (ones atDebt debtReduce)

def rightTail : List Bool :=
  [false,false,false,false,false,true,false,false,true,false,false]

def leftTail (three long : Bool) : List Bool :=
  if three then if long then [false,true,true,true,false,false,true,true,true]
    else [false,true,true,true,false,false,true,false]
  else if long then [false,false,true,true,true]
    else [false,false,true,false]

private theorem powersFront (v : List Bool) (n : Nat) :
    powers v (n+1) = v ++ powers v n := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    change powers v (n+1) ++ v = v ++ (powers v n ++ v)
    rw [ih,List.append_assoc]

private theorem rightRail (m : Nat) (R : Stream) :
    paste (rightWord m) R = ones (m+2) (paste rightTail R) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have E : rightWord (m+1) = true :: rightWord m := by
      unfold rightWord
      rw [powersFront,List.cons_append]
      rfl
    rw [E]
    change (true ::: paste (rightWord m) R) = (true ::: ones (m+2) (paste rightTail R))
    rw [ih]

/-- Excludes the whole conserved-run lane, not just its two-ones
endpoint. The four suffix cylinders include both observed gate endings. -/
theorem noDebtRun (n m : Nat) (three long : Bool) (L R : Stream) :
    ¬ Reach (atDebt (n+2) (m+2) (paste (leftTail three long) L) (paste rightTail R)) := by
  intro H
  have P := (debtReduce n m _ _).mp H
  have E : (true ::: paste (leftWord three long) L) =
      (true ::: true ::: false ::: ones 2 (paste (leftTail three long) L)) := by
    cases three <;> cases long <;> rfl
  have Q : Reach (cfg .A (true ::: paste (leftWord three long) L) (paste (rightWord (m+n)) R)) := by
    rw [E,rightRail]
    exact P
  exact noTerminal (m+n) three long L R Q

#print axioms noDebtRun
#print axioms noTerminal
end BB6.H452.BBDebtTerminal
