import H452AtomicDirectCertificate
import H452MixedEntrance

namespace BB6.H452.AtomicDirect
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.LadderSupport
open BB6.H452.AtomicDirectCertificate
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


def oddRun : Nat → List Bool
  | 0 => [true,false]
  | n+1 => true :: true :: oddRun n

private theorem factorOddAt (k : Nat) (L : Stream)
    (ones : ∀ i < 2*k+1, L i=true) (zero : L (2*k+1)=false) :
    ∃ T, L=paste (oddRun k) T := by
  induction k generalizing L with
  | zero =>
    have E := splitStream L
    have E1 := splitStream (cut L)
    have h0 : L 0=true := ones 0 (by decide)
    have h1 : cut L 0=false := zero
    rw [h0,E1,h1] at E
    exact ⟨cut (cut L),E⟩
  | succ k ih =>
    have E := splitStream L
    have E1 := splitStream (cut L)
    have h0 : L 0=true := ones 0 (by omega)
    have h1 : cut L 0=true := ones 1 (by omega)
    rw [h0,E1,h1] at E
    have H (i : Nat) (hi : i<2*k+1) : cut (cut L) i=true := ones (i+1+1) (by omega)
    have Z : cut (cut L) (2*k+1)=false := by
      change L (2*k+1+1+1)=false
      rwa [show 2*k+1+1+1=2*(k+1)+1 by omega]
    obtain ⟨T,eq⟩ := ih _ H Z
    rw [eq] at E
    exact ⟨T,E⟩

private theorem factorOdd (L : Stream) (h : LeftPrefixOdd L []) :
    ∃ k T, L=paste (oddRun k) T := by
  obtain ⟨k,ones,zero⟩ := h
  obtain ⟨T,E⟩ := factorOddAt k L ones zero
  exact ⟨k,T,E⟩

private theorem loopOdd (k s : Nat) (H : s∈directLoop) :
    read d2 s (oddRun k)∈directEnd := by
  induction k generalizing s with
  | zero =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (show directLoop.all (fun s => decide (read d2 s [true,false]∈directEnd))=true by decide +kernel) _ H)
  | succ k ih =>
    change read d2 (d2.tick (d2.tick s (.bit true)) (.bit true)) (oddRun k)∈directEnd
    apply ih
    exact of_decide_eq_true (List.all_eq_true.mp
      (show directLoop.all (fun s => decide (read d2 s [true,true]∈directLoop))=true by decide +kernel) _ H)

private theorem acceptDirect (k : Nat) (L R : List Bool) :
    accepts (bad .C) ⟨false,[false,false]++oddRun k++L,[false,false]++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let start := read d2 d2.seed R.reverse
  have B : start∈beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have E : (beforeStates .C).all (fun s => decide
      (read d2 (d2.tick (d2.tick (read d2 s [false,false]) .mark) (.bit false)) [false,false]∈directLoop))=true := by decide +kernel
  have J := loopOdd k _ (of_decide_eq_true (List.all_eq_true.mp E _ B))
  exact endRead d2 directEnd L _ J (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

theorem noDirect (L R : Stream) (h : LeftPrefixOdd L []) : ¬ Reach (shortOrigin (false ::: L) R) := by
  intro r
  obtain ⟨k,T,E⟩ := factorOdd L h
  rw [E] at r
  have H : Reach (cfg .C (false ::: paste ([false,false]++oddRun k) T) (paste [false,false] R)) := r
  obtain ⟨u,v,root⟩ := reachWord .C false _ _ T R H
  have e := allEncodingsRejected .C _ root
  rw [acceptDirect k u v] at e
  cases e

private def olderDirectLoop : List Nat := [49,36,19]
private def olderDirectEnd : List Nat := [19]

private theorem olderLoopOdd (k s : Nat) (H : s∈olderDirectLoop) :
    read d2 s (oddRun k)∈olderDirectEnd := by
  induction k generalizing s with
  | zero =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (show olderDirectLoop.all (fun s => decide (read d2 s [true,false]∈olderDirectEnd))=true by decide +kernel) _ H)
  | succ k ih =>
    change read d2 (d2.tick (d2.tick s (.bit true)) (.bit true)) (oddRun k)∈olderDirectEnd
    apply ih
    exact of_decide_eq_true (List.all_eq_true.mp
      (show olderDirectLoop.all (fun s => decide (read d2 s [true,true]∈olderDirectLoop))=true by decide +kernel) _ H)

private theorem acceptOlderDirect (k : Nat) (L R : List Bool) :
    accepts (bad .C) ⟨false,[false,false]++oddRun k++L,[false,true,false,false,false]++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let start := read d2 d2.seed R.reverse
  have B : start∈beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have E : (beforeStates .C).all (fun s => decide
      (read d2 (d2.tick (d2.tick (read d2 s [false,false,false,true,false]) .mark) (.bit false)) [false,false]∈olderDirectLoop))=true := by decide +kernel
  have J := olderLoopOdd k _ (of_decide_eq_true (List.all_eq_true.mp E _ B))
  exact endRead d2 olderDirectEnd L _ J (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

theorem noOlderDirect (L R : Stream) (h : LeftPrefixOdd L []) : ¬ Reach (cfg .C (false ::: false ::: false ::: L) (false ::: true ::: false ::: false ::: false ::: R)) := by
  intro r
  obtain ⟨k,T,E⟩ := factorOdd L h
  rw [E] at r
  have H : Reach (cfg .C (false ::: paste ([false,false]++oddRun k) T) (paste [false,true,false,false,false] R)) := r
  obtain ⟨u,v,root⟩ := reachWord .C false _ _ T R H
  have e := allEncodingsRejected .C _ root
  rw [acceptOlderDirect k u v] at e
  cases e

#print axioms noOlderDirect

def MixedC0 : Prop :=
  ∃ (G : Stream) (U : List BB6.H452.MixedTile.TileKind) (R : Stream),
    Gate G ∧ Reach (shortOrigin (BB6.H452.MixedTile.readWord U G) R)

/-- The direct family is impossible. The remaining mixed family is an
exact blank-tape halt criterion, not a decided verdict. -/
theorem haltIffMixedC0 : (∃ s, Reach s ∧ step s = none) ↔ MixedC0 := by
  rw [haltIffC0Origins]
  constructor
  · rintro ⟨G,hg,⟨L,R,E,r⟩|⟨U,R,r⟩⟩
    · rcases hg with ⟨X,P,hX⟩|⟨X,P,hX⟩
      · have same : L=X := by
          funext i
          exact (congrFun (E.symm.trans P) (i+4))
        exact False.elim (noDirect L R (same.symm ▸ hX) r)
      · have F := congrFun (E.symm.trans P) 2
        change false=true at F
        cases F
    · exact ⟨G,U,R,hg,r⟩
  · rintro ⟨G,U,R,g,r⟩
    exact ⟨G,g,Or.inr ⟨U,R,r⟩⟩

def emptyStem (three : Bool) : List Bool :=
  if three then [false,true,true,true,false,false] else [false,true,true,false,false]

private theorem loopEmpty (k s : Nat) (H : s∈emptyLoop) :
    read d2 s (oddRun k)∈emptyEnd := by
  induction k generalizing s with
  | zero =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (show emptyLoop.all (fun s => decide (read d2 s [true,false]∈emptyEnd))=true by decide +kernel) _ H)
  | succ k ih =>
    change read d2 (d2.tick (d2.tick s (.bit true)) (.bit true)) (oddRun k)∈emptyEnd
    apply ih
    exact of_decide_eq_true (List.all_eq_true.mp
      (show emptyLoop.all (fun s => decide (read d2 s [true,true]∈emptyLoop))=true by decide +kernel) _ H)

private theorem acceptEmpty001 (three : Bool) (k : Nat) (L R : List Bool) :
    accepts (bad .C) ⟨false,emptyStem three++oddRun k++L,[false,false,false,false,true]++R⟩=true := by
  rw [acceptsRead]
  simp only [bad,List.reverse_append,readAppend]
  let start := read d2 d2.seed R.reverse
  have B : start∈beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have E : (beforeStates .C).all (fun s => decide
      (read d2 (d2.tick (d2.tick (read d2 s [true,false,false,false,false]) .mark) (.bit false))
        (emptyStem three)∈emptyLoop))=true := by cases three <;> decide +kernel
  have J := loopEmpty k _ (of_decide_eq_true (List.all_eq_true.mp E _ B))
  exact endRead d2 emptyEnd L _ J (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

theorem noEmpty001 (G R : Stream) (g : Gate G) :
    ¬ Reach (shortOrigin G (false ::: false ::: true ::: R)) := by
  intro r
  have core (three : Bool) (L : Stream) (odd : LeftPrefixOdd L [])
      (eq : G = if three then gate3 L else gate2 L) : False := by
    obtain ⟨k,T,E⟩ := factorOdd L odd
    have H : Reach (cfg .C
        (false ::: paste (emptyStem three++oddRun k) T)
        (paste [false,false,false,false,true] R)) := by
      rw [eq,E] at r
      cases three <;> exact r
    obtain ⟨u,v,root⟩ := reachWord .C false _ _ T R H
    have e := allEncodingsRejected .C _ root
    have a := acceptEmpty001 three k u v
    have ap : (emptyStem three++oddRun k)++u=emptyStem three++oddRun k++u := by simp
    rw [ap,a] at e
    cases e
  rcases g with ⟨L,eq,odd⟩|⟨L,eq,odd⟩
  · exact core false L odd eq
  · exact core true L odd eq

def powers (v : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => powers v n ++ v

def pasTile : List Bool := [true,true,true,false,true,true,false]
def forkBand : List Bool := [true,false,false]
def forkRight (n : Nat) : List Bool :=
  [true,false] ++ powers forkBand n ++ forkBand ++ forkBand ++ [false]
def forkLeft (m : Nat) : List Bool :=
  [false,true,true,false,true,true,false] ++ powers pasTile m ++ [true,true,true,false,false]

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

private theorem fixedPowers (s : Nat) (v : List Bool) (h : read d2 s v = s) (n : Nat) :
    read d2 s (powers v n)=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change read d2 s (powers v n ++ v)=s
    rw [readAppend,ih,h]

private theorem acceptForkDoublePump (n m k : Nat) (L R : List Bool) :
    accepts (bad .C) ⟨false,forkLeft m++oddRun k++L,forkRight n++R⟩=true := by
  rw [acceptsRead]
  simp only [bad, forkRight, forkLeft, List.reverse_append, appendReversePower, readAppend]
  let start := read d2 d2.seed R.reverse
  have B : start∈beforeStates .C := readBefore .C R.reverse _ (beforeRoot .C)
  have H0 : (beforeStates .C).all (fun s => decide
      (read d2 (read d2 (read d2 s ([false] : List Bool).reverse) forkBand.reverse) forkBand.reverse=21))=true :=
    by decide +kernel
  change _ = true
  rw [of_decide_eq_true (List.all_eq_true.mp H0 _ B)]
  rw [fixedPowers 21 forkBand.reverse (by decide +kernel)]
  have mid : read d2 (d2.tick (d2.tick (read d2 21 ([true,false] : List Bool).reverse) .mark)
       (.bit false)) [false,true,true,false,true,true,false] = 242 := by decide +kernel
  rw [mid, fixedPowers 242 pasTile (by decide +kernel)]
  let S : List Nat := [95,36,19]
  have loop (j : Nat) (s : Nat) (H : s∈S) : read d2 s (oddRun j)=19 := by
    induction j generalizing s with
    | zero =>
      exact of_decide_eq_true (List.all_eq_true.mp
        (show S.all (fun s => decide (read d2 s [true,false]=19))=true by decide +kernel) _ H)
    | succ j ih =>
      change read d2 (d2.tick (d2.tick s (.bit true)) (.bit true)) (oddRun j)=19
      exact ih _ (of_decide_eq_true (List.all_eq_true.mp
        (show S.all (fun s => decide (read d2 s [true,true]∈S))=true by decide +kernel) _ H))
  rw [show read d2 242 [true,true,true,false,false]=95 by decide +kernel]
  rw [loop k 95 (by decide)]
  exact endRead d2 [19] L 19 (by decide) (by decide +kernel) (fun b=>by cases b <;> decide +kernel)

/-- Excludes independently unbounded AB repetitions and a positive fork bank,
for the three-leading gate. All farther right and left bits are arbitrary. -/
theorem noForkDoublePump (n m : Nat) (L R : Stream) (odd : LeftPrefixOdd L []) :
    ¬ Reach (cfg .C (false ::: paste (forkLeft m) L) (paste (forkRight n) R)) := by
  intro H
  obtain ⟨k,T,E⟩ := factorOdd L odd
  rw [E] at H
  have join (x y : List Bool) (S : Stream) : paste x (paste y S) = paste (x++y) S := by
    induction x with
    | nil => rfl
    | cons b x ih => simp only [paste,List.cons_append,ih]
  rw [join] at H
  obtain ⟨u,v,root⟩ := reachWord .C false _ _ T R H
  have e := allEncodingsRejected .C _ root
  rw [acceptForkDoublePump n m k u v] at e
  cases e

#print axioms noForkDoublePump

theorem haltIffMixedA0 :
    (∃ s, Reach s ∧ step s = none) ↔ BB6.H452.AtomicCover.MixedA0 :=
  haltIffMixedC0.trans BB6.H452.AtomicCover.mixedC0IffA0

#print axioms noEmpty001
#print axioms haltIffMixedA0

#print axioms noDirect
#print axioms haltIffMixedC0
end BB6.H452.AtomicDirect
