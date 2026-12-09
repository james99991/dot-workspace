import H452PayloadCore

namespace BB6.H452.Symbolic
set_option maxHeartbeats 0

/-- Each named increment means twice its environment value. Different
occurrences may refer to independent surpluses. -/
def bonus (env : Nat → Nat) (ts : List Nat) : Nat :=
  ts.foldr (fun i a => 2 * env i + a) 0

@[simp] theorem bonus_nil (env) : bonus env [] = 0 := rfl
@[simp] theorem bonus_append (env) (a b : List Nat) :
    bonus env (a++b)=bonus env a+bonus env b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    change 2*env x+bonus env (a++b)=(2*env x+bonus env a)+bonus env b
    rw [ih,Nat.add_assoc]

theorem bonus_even (env) (ts : List Nat) : bonus env ts % 2 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (2*env t + bonus env ts)%2=0
    omega

abbrev Cell (T : Type) := T × Nat × List Nat
abbrev SL := List (Cell TokL)
abbrev SR := List (Cell TokR)

def evalL (env : Nat → Nat) (s : SL) : List (TokL × Nat) :=
  s.map fun (k,id,ts) => (k, match k with | .W => id + bonus env ts | _ => id)
def evalR (env : Nat → Nat) (s : SR) : List (TokR × Nat) :=
  s.map fun (k,id,ts) => (k, match k with | .W => id + bonus env ts | _ => id)

def spushOL : Nat → SL → SL
  | 0,xs => xs
  | k+1, (.O,d,_)::rest => (.O,d+k+1,[])::rest
  | k+1,xs => (.O,k,[])::xs

/-- The stored count k is physical k+1, so a symbolic W push never
silently removes a payload at a zero-width boundary. -/
def sPushWL (k : Nat) (ts : List Nat) : SL → SL
  | (.W,d,us)::rest => (.W,d+k+1,us++ts)::rest
  | xs => (.W,k,ts)::xs

def spushZ1L : SL → SL
  | [] => []
  | (.Z,d,_)::rest => (.Z,d+1,[])::rest
  | (.W,d,ts)::rest => (.Z,0,[])::(.W,d,ts)::rest
  | (.O,0,_)::rest => (.Z,0,[])::(.O,0,[])::rest
  | (.O,1,_)::rest => sPushWL 0 [] rest
  | (.O,d+2,_)::rest => (.W,0,[])::(.O,d,[])::rest

/-- Deleting a W of stored width zero is legal only with no variables. -/
def sTailWL : Nat → List Nat → SL → Option SL
  | 0,[],xs => some xs
  | 0,_::_,_ => none
  | k+1,ts,xs => some ((.W,k,ts)::xs)

@[simp] theorem evalL_pushO (env) (n) (xs : SL) :
    evalL env (spushOL n xs) = pushOL n (evalL env xs) := by
  cases n with
  | zero => rfl
  | succ k =>
    cases xs with
    | nil => rfl
    | cons h xs => obtain ⟨t,d,ts⟩ := h; cases t <;> rfl

@[simp] theorem evalL_pushW (env) (k) (ts : List Nat) (xs : SL) :
    evalL env (sPushWL k ts xs) = pushWL (k+bonus env ts+1) (evalL env xs) := by
  cases xs with
  | nil => rfl
  | cons h xs =>
    obtain ⟨t,d,us⟩ := h
    cases t <;> simp [evalL,sPushWL,pushWL,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem evalL_pushZ (env) (xs : SL) :
    evalL env (spushZ1L xs) = pushZ1L (evalL env xs) := by
  cases xs with
  | nil => rfl
  | cons h xs =>
    obtain ⟨t,d,ts⟩ := h
    cases t with
    | Z => rfl
    | W => rfl
    | O =>
      cases d with
      | zero => rfl
      | succ d =>
        cases d with
        | zero => simpa [evalL,spushZ1L,pushZ1L] using evalL_pushW env 0 [] xs
        | succ d => rfl

theorem evalL_tailW (env) (k) (ts : List Nat) {xs ys : SL}
    (H : sTailWL k ts xs=some ys) :
    evalL env ys=tailWL (k+bonus env ts) (evalL env xs) := by
  cases k with
  | zero => cases ts <;> simp_all [sTailWL,tailWL]
  | succ k =>
    simp only [sTailWL,Option.some.injEq] at H
    subst ys
    rw [Nat.succ_add]
    rfl

def sTailOL : Nat → SL → SL
  | 0,xs => xs
  | n+1,xs => (.O,n,[])::xs

@[simp] theorem evalL_tailO (env) (k) (xs : SL) :
    evalL env (sTailOL k xs)=tailOL k (evalL env xs) := by
  cases k <;> rfl

def sTailZL : Nat → SL → SL
  | 0,xs => xs
  | n+1,xs => (.Z,n,[])::xs

@[simp] theorem evalL_tailZ (env) (k) (xs : SL) :
    evalL env (sTailZL k xs)=tailZL k (evalL env xs) := by
  cases k <;> rfl

def spushOR : Nat → SR → SR
  | 0,xs => xs
  | k+1, (.O,d,_)::rest => (.O,d+k+1,[])::rest
  | k+1,xs => (.O,k,[])::xs

/-- The stored count k is physical k+1, so a symbolic W push never
silently removes a payload at a zero-width boundary. -/
def sPushWR (k : Nat) (ts : List Nat) : SR → SR
  | (.W,d,us)::rest => (.W,d+k+1,us++ts)::rest
  | xs => (.W,k,ts)::xs

def spushZ1R : SR → SR
  | [] => []
  | (.Z,d,_)::rest => (.Z,d+1,[])::rest
  | (.W,d,ts)::rest => (.Z,0,[])::(.W,d,ts)::rest
  | (.O,0,_)::rest => (.Z,0,[])::(.O,0,[])::rest
  | (.O,1,_)::rest => sPushWR 0 [] rest
  | (.O,d+2,_)::rest => (.W,0,[])::(.O,d,[])::rest

/-- Deleting a W of stored width zero is legal only with no variables. -/
def sTailWR : Nat → List Nat → SR → Option SR
  | 0,[],xs => some xs
  | 0,_::_,_ => none
  | k+1,ts,xs => some ((.W,k,ts)::xs)

@[simp] theorem evalR_pushO (env) (n) (xs : SR) :
    evalR env (spushOR n xs) = pushOR n (evalR env xs) := by
  cases n with
  | zero => rfl
  | succ k =>
    cases xs with
    | nil => rfl
    | cons h xs => obtain ⟨t,d,ts⟩ := h; cases t <;> rfl

@[simp] theorem evalR_pushW (env) (k) (ts : List Nat) (xs : SR) :
    evalR env (sPushWR k ts xs) = pushWR (k+bonus env ts+1) (evalR env xs) := by
  cases xs with
  | nil => rfl
  | cons h xs =>
    obtain ⟨t,d,us⟩ := h
    cases t <;> simp [evalR,sPushWR,pushWR,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem evalR_pushZ (env) (xs : SR) :
    evalR env (spushZ1R xs) = pushZ1R (evalR env xs) := by
  cases xs with
  | nil => rfl
  | cons h xs =>
    obtain ⟨t,d,ts⟩ := h
    cases t with
    | Z => rfl
    | W => rfl
    | O =>
      cases d with
      | zero => rfl
      | succ d =>
        cases d with
        | zero => simpa [evalR,spushZ1R,pushZ1R] using evalR_pushW env 0 [] xs
        | succ d => rfl

theorem evalR_tailW (env) (k) (ts : List Nat) {xs ys : SR}
    (H : sTailWR k ts xs=some ys) :
    evalR env ys=tailWR (k+bonus env ts) (evalR env xs) := by
  cases k with
  | zero => cases ts <;> simp_all [sTailWR,tailWR]
  | succ k =>
    simp only [sTailWR,Option.some.injEq] at H
    subst ys
    rw [Nat.succ_add]
    rfl

def sTailOR : Nat → SR → SR
  | 0,xs => xs
  | n+1,xs => (.O,n,[])::xs

@[simp] theorem evalR_tailO (env) (k) (xs : SR) :
    evalR env (sTailOR k xs)=tailOR k (evalR env xs) := by
  cases k <;> rfl

def sTailZR : Nat → SR → SR
  | 0,xs => xs
  | n+1,xs => (.Z,n,[])::xs

@[simp] theorem evalR_tailZ (env) (k) (xs : SR) :
    evalR env (sTailZR k xs)=tailZR k (evalR env xs) := by
  cases k <;> rfl

def spushZL : Nat → SL → SL
  | 0,xs => xs
  | 1,xs => spushZ1L xs
  | d+2,xs =>
    match spushZ1L xs with
    | [] => []
    | (.Z,w,_)::rest => (.Z,w+d+1,[])::rest
    | ys => (.Z,d,[])::ys

@[simp] theorem evalL_pushZMany (env) (k) (xs : SL) :
    evalL env (spushZL k xs)=pushZL k (evalL env xs) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact evalL_pushZ env xs
    | succ k =>
      simp only [spushZL,pushZL]
      rw [←evalL_pushZ env xs]
      cases U : spushZ1L xs with
      | nil => rfl
      | cons h ys => obtain ⟨t,d,ts⟩ := h; cases t <;> rfl

def sRepZOR (n : Nat) : SR :=
  (repZOR n).map fun (t,v) => (t,v,[])

theorem evalR_repZO (env) (n) : evalR env (sRepZOR n)=repZOR n := by
  unfold sRepZOR
  simp only [evalR,List.map_map,Function.comp_def]
  induction repZOR n with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    simp only [bonus_nil,Nat.add_zero] at ih
    cases k <;> simp [ih]

def sPushPairsR : Nat → SR → SR
  | 0,xs => xs
  | k+1,xs => sRepZOR k ++ spushZ1R (spushOR 1 xs)

@[simp] theorem evalR_pushPairs (env) (n) (xs : SR) :
    evalR env (sPushPairsR n xs)=push01PairsR n (evalR env xs) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold sPushPairsR push01PairsR
    rw [show ∀ a b : SR, evalR env (a++b)=evalR env a++evalR env b by simp [evalR]]
    simp [evalR_repZO]

#print axioms evalL_pushZMany
#print axioms evalR_pushPairs
end BB6.H452.Symbolic
