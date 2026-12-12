import F368FiniteProduct

/- A small independent proof of the padding language:
accepted output bytes contain a word of the original DFA,
with only 0s before and after that word. -/
namespace BB6.F368.PaddingSound
open BB6.F368.FiniteProduct

inductive Pos where | before | after | body (q : Nat)
  deriving DecidableEq, Repr

def step (d : DFA) (p : Pos) (b : Nat) : List Pos :=
  match p with
  | .before => (if b=0 then [.before] else [])++[.body (d.next 0 b)]
  | .after => if b=0 then [.after] else []
  | .body q => [.body (d.next q b)]++(if b=0 ∧ d.accept q=true then [.after] else [])

def final (d : DFA) : Pos → Bool
  | .before => false
  | .after => true
  | .body q => d.accept q

def zeros (n : Nat) : List Nat := List.replicate n 0

def Meaning (d : DFA) (w : List Nat) : Pos → Prop
  | .before => ∃ j, w=zeros j
  | .body q => ∃ i u, w=zeros i++u ∧ d.read 0 u=q
  | .after => ∃ i j u, w=zeros i++u++zeros j ∧ d.accept (d.read 0 u)=true

theorem zerosAdd (n : Nat) : zeros n++[0]=zeros (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0::(zeros n++[0])=0::zeros (n+1)
    rw [ih]

theorem readSnoc (d : DFA) (u : List Nat) (b : Nat) :
    d.read 0 (u++[b])=d.next (d.read 0 u) b := by simp [DFA.read,List.foldl_append]

theorem stepMeaning {d : DFA} {w : List Nat} {p q : Pos} {b : Nat}
    (m : Meaning d w p) (h : q∈step d p b) : Meaning d (w++[b]) q := by
  cases p with
  | before =>
    obtain ⟨i,rfl⟩ := m
    by_cases B : b=0
    · subst b
      simp [step] at h
      rcases h with rfl|rfl
      · exact ⟨i+1,zerosAdd _⟩
      · exact ⟨i,[0],rfl,rfl⟩
    · simp [step,B] at h
      subst q
      exact ⟨i,[b],rfl,rfl⟩
  | after =>
    obtain ⟨i,j,u,rfl,A⟩ := m
    by_cases B : b=0
    · simp [step,B] at h
      subst q
      exact ⟨i,j+1,u,by rw [B,List.append_assoc,zerosAdd],A⟩
    · simp [step,B] at h
  | body cur =>
    obtain ⟨i,u,rfl,C⟩ := m
    by_cases B : b=0 ∧ d.accept cur=true
    · have E : step d (.body cur) b=[.body (d.next cur b),.after] := by
        change [_]++(if b=0 ∧ d.accept cur=true then [_] else [])=_
        rw [ite_eq_left B]; rfl
      rw [E] at h
      simp at h
      rcases h with rfl|rfl
      · exact ⟨i,u++[b],by simp [List.append_assoc],by rw [readSnoc,C]⟩
      · exact ⟨i,1,u,by rw [B.1]; rfl,by rw [C]; exact B.2⟩
    · simp [step,B] at h
      subst q
      exact ⟨i,u++[b],by simp [List.append_assoc],by rw [readSnoc,C]⟩

theorem finalMeaning {d : DFA} {w : List Nat} {p : Pos}
    (m : Meaning d w p) (a : final d p=true) :
    ∃ i j u, w=zeros i++u++zeros j ∧ d.accept (d.read 0 u)=true := by
  cases p with
  | before => contradiction
  | after => exact m
  | body q =>
    obtain ⟨i,u,e,h⟩ := m
    refine ⟨i,0,u,by simpa [zeros] using e,?_⟩
    rw [h]; exact a

def subset (as bs : List Pos) : Bool := as.all fun p => decide (p∈bs)
def members (rows : Array (List Pos)) (q : Nat) : List Pos := rows.getD q []

def rowCheck (d pad : DFA) (rows : Array (List Pos)) (q : Nat) : Bool :=
  let states := members rows q
  (!pad.accept q || states.any (final d)) &&
    [0,1,2].all fun b =>
      let q' := pad.next q b
      decide (q'<rows.size) &&
      subset (members rows q') (states.flatMap (fun p => step d p b))

def AllRows (d pad : DFA) (rows : Array (List Pos)) : Prop :=
  ∀ q, q<rows.size → rowCheck d pad rows q=true

theorem moveMeaning {d pad : DFA} {rows : Array (List Pos)} (c : AllRows d pad rows)
    {q b : Nat} {w : List Nat} (bound : q<rows.size) (symbol : b∈[0,1,2])
    (m : ∀ p∈members rows q, Meaning d w p) :
    pad.next q b<rows.size ∧ ∀ p∈members rows (pad.next q b), Meaning d (w++[b]) p := by
  have K := Bool.and_eq_true_iff.mp (c q bound)
  have D := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K.2 b symbol)
  refine ⟨of_decide_eq_true D.1,?_⟩
  intro p P
  have J := of_decide_eq_true (List.all_eq_true.mp D.2 p P)
  obtain ⟨s,S,E⟩ := List.mem_flatMap.mp J
  exact stepMeaning (m s S) E

theorem walkMeaning {d pad : DFA} {rows : Array (List Pos)} (c : AllRows d pad rows)
    {q : Nat} {w bs : List Nat} (bound : q<rows.size)
    (alpha : ∀ b∈bs,b∈[0,1,2])
    (m : ∀ p∈members rows q, Meaning d w p) :
    pad.read q bs<rows.size ∧
    ∀ p∈members rows (pad.read q bs), Meaning d (w++bs) p := by
  induction bs generalizing q w with
  | nil => simpa [DFA.read] using And.intro bound m
  | cons b bs ih =>
    obtain ⟨Q,H⟩ := moveMeaning c bound (alpha b (by simp)) m
    have I := ih (q:=pad.next q b) (w:=w++[b]) Q (fun x X => alpha x (by simp [X])) H
    simpa only [DFA.read,List.foldl_cons,List.append_assoc,List.singleton_append] using I

theorem paddingSound {d pad : DFA} {rows : Array (List Pos)} (c : AllRows d pad rows)
    (start : members rows 0=[.before]) (nonempty : 0<rows.size)
    {w : List Nat} (alpha : ∀ b∈w, b∈[0,1,2]) (accepted : pad.accept (pad.read 0 w)=true) :
    ∃ i j u, w=zeros i++u++zeros j ∧ d.accept (d.read 0 u)=true := by
  have M (p : Pos) (hp : p∈members rows 0) : Meaning d [] p := by
    rw [start] at hp
    have e : p=.before := List.mem_singleton.mp hp
    subst p
    exact ⟨0,rfl⟩
  obtain ⟨bound,I⟩ := walkMeaning c nonempty alpha M
  have K := (Bool.and_eq_true_iff.mp (c _ bound)).1
  simp only [accepted,Bool.not_true,Bool.false_or] at K
  obtain ⟨p,hp,H⟩ := List.any_eq_true.mp K
  exact finalMeaning (by simpa only [List.nil_append] using I p hp) H

#print axioms paddingSound
end BB6.F368.PaddingSound
