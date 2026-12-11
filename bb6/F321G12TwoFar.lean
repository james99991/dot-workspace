import F321OlderReset

set_option maxHeartbeats 400000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem highBlockCoordinates {n a d A D : Nat}
    (good : ∀ t<n, highBlockGood a d t)
    (out : run n (a,d)=some (A,D)) :
    A+D=a+d+n ∧ D+3=(d+3)*2^n := by
  have H := highGuardBlock n a d good
  dsimp only at H
  rw [out] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  have zp := Nat.mul_le_mul_left (d+3) (show 1≤2^n from Nat.pow_pos (by decide))
  simp only [Nat.mul_one] at zp
  omega

/-- A guarded interval H^i F H^k F H^g from a previous reset. -/
def TwoFarSource (p c i k g v y : Nat) : Prop :=
  ∃ a d b e A D B E : Nat,
    (∀ t<i, highBlockGood p c t) ∧ run i (p,c)=some (a,d) ∧
    3*a+1≤d ∧ b=4*a+6 ∧ e=d-3*a ∧
    (∀ t<k, highBlockGood b e t) ∧ run k (b,e)=some (A,D) ∧
    3*A+1≤D ∧ B=4*A+6 ∧ E=D-3*A ∧
    (∀ t<g, highBlockGood B E t) ∧ run g (B,E)=some (v,y)

/-- Contract both Far junctions without replacing any guarded
High block by an unguarded extrapolation. R and Z are the second
shifted counters just after the first and second Far, respectively. -/
theorem twoFarSourceCoordinates {p c i k g v y : Nat}
    (route : TwoFarSource p c i k g v y) :
    ∃ R Z : Nat, 4≤R ∧ 4≤Z ∧ y+3=2^g*Z ∧
      4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z ∧
      4*((c+3)*2^i)+3*g+3*k+42=R+3*(v+2)+3*(y+3) ∧
      p+c+i+k+g+12=v+y := by
  rcases route with ⟨a,d,b,e,A,D,B,E,gi,ri,fa,ba,ea,gk,rk,fA,bA,eA,gg,rg⟩
  have hi := highBlockCoordinates gi ri
  have hk := highBlockCoordinates gk rk
  have hg := highBlockCoordinates gg rg
  refine ⟨e+3,E+3,by omega,by omega,?_,?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact hg.2
  · rw [Nat.mul_comm (2^k) (e+3),←hk.2]
    omega
  · rw [←hi.2]
    omega
  · omega

/-- Elimination of the first Far junction gives a moving divisibility
condition in both intervening High lengths. -/
theorem twoFarSourceLedger {c i k g v y R Z : Nat}
    (prod : y+3=2^g*Z)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z)
    (first : 4*((c+3)*2^i)+3*g+3*k+42=R+3*(v+2)+3*(y+3)) :
    (3*(4*2^k+1)*2^g+1)*Z+3*(4*2^k+1)*(v+2)=
      16*2^k*((c+3)*2^i)+12*2^k*(g+k)+168*2^k+3*g+24 := by
  have E := congrArg (fun x : Nat => (4*2^k)*x) first
  simp only [Nat.mul_add] at E
  have O : 4*2^k*R=4*(2^k*R) := Nat.mul_assoc _ _ _
  rw [O] at E
  have L : (4*2^k)*(4*((c+3)*2^i))=16*2^k*((c+3)*2^i) := by
    calc
      _ = (4*4)*2^k*((c+3)*2^i) := by ac_rfl
      _ = _ := rfl
  rw [L] at E
  have M (n : Nat) : (4*2^k)*(3*n)=12*2^k*n := by
    calc
      _ = (4*3)*2^k*n := by ac_rfl
      _ = _ := rfl
  rw [M g,M k,M v,M 2,M y,M 3] at E
  have A : (4*2^k)*42=168*2^k := by
    calc
      _ = (4*42)*2^k := by ac_rfl
      _ = _ := rfl
  rw [A] at E
  have Q (x : Nat) : 3*(4*2^k+1)*x=12*2^k*x+3*x := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    congr 1
    calc
      _ = (3*4)*2^k*x := by ac_rfl
      _ = _ := rfl
  -- Restore the factored left-hand side before substituting the final counter.
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_assoc (3*(4*2^k+1)) (2^g) Z,←prod,Q (y+3),Q (v+2)]
  rw [Nat.mul_add (12*2^k) (y) 3,Nat.mul_add (12*2^k) (v) 2,
    Nat.mul_add (12*2^k) g k]
  omega

private theorem hugePowerDominates {h : Nat} (hmin : 64≤h) :
    1000000000*(h+1000)<2^h := by
  have P (n : Nat) : 1000000000*(64+n+1000)<2^(64+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 64+(n+1)=64+n+1 by omega,Nat.pow_succ]
      omega
  have E := P (h-64)
  rwa [show 64+(h-64)=h by omega] at E

private theorem nextTwoFarG12Bounds {v y W h g k R Z : Nat}
    (big : 1000000000*(h+1000)<2^h)
    (mass : 12*v+W+3*h+27=8*2^h)
    (low : 2^h<3200*W) (high : 2800*W<2^h)
    (ym : v<y ∧ y≤3*v) (rp : 4≤R) (zp : 4≤Z) (kp : 0<k)
    (prod : y+3=2^g*Z)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z) :
    g<h ∧ k<h ∧
    3*2^h+3*g+3*k+42<R+3*(v+2)+3*(y+3) ∧
    R+3*(v+2)+3*(y+3)<10*2^h := by
  have hi := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at hi
  have xmax : y+3<2*2^h := by clear low high prod last; omega
  have gmax : g<h := by
    by_cases q : h≤g
    · have a := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
      have b := Nat.mul_le_mul_left (2^h) zp
      rw [←prod] at a
      clear last
      omega
    · omega
  have jmax : 4*(2^k*R)<10*2^h := by clear prod; omega
  have kmax : k<h := by
    by_cases q : h≤k
    · have a := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
      have b := Nat.mul_le_mul_left (2^h) rp
      clear prod last
      omega
    · omega
  have tw : 2*R≤2^k*R := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show 1≤k from kp))
  clear low prod last
  omega

private theorem twoFarHighIndex {h i c : Nat} (hc : c=1 ∨ c=2)
    (low : 3*2^h<4*((c+3)*2^i)) (high : 4*((c+3)*2^i)<10*2^h) :
    i+2=h ∨ (i+1=h ∧ c=1) := by
  have hl : h≤i+2 := by
    by_cases q : i+3≤h
    · have E := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at E
      change 2^i*8≤2^h at E
      rcases hc with rfl|rfl <;> omega
    · omega
  have hi : i<h := by
    by_cases q : h≤i
    · have E := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rcases hc with rfl|rfl <;> omega
    · omega
  by_cases q : i+2=h
  · exact Or.inl q
  · have eq : i+1=h := by omega
    have H : 2^h=2^i*2 := by rw [←eq,Nat.pow_succ]
    refine Or.inr ⟨eq,?_⟩
    rcases hc with rfl|rfl
    · rfl
    · omega

/-- At the higher first-High depth, the middle High length is
at most 12, uniformly over h and the final High length. -/
private theorem twoFarPhaseOneHighMiddle {h i k g v y W R Z : Nat}
    (dep : i+1=h) (wlo : 2^h<3200*W)
    (mass : 12*v+W+3*h+27=8*2^h)
    (ym : y≤3*v) (zle : Z≤y+3)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z)
    (first : 4*(4*2^i)+3*g+3*k+42=R+3*(v+2)+3*(y+3)) :
    k≤12 := by
  have H : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have r : W<R := by omega
  have upper : 4*(2^k*R)<10*2^h := by omega
  by_cases q : 13≤k
  · have E := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 8192*R≤2^k*R at E
    omega
  · omega

/-- At the lower first-High depth, phase 1 forces at least 13
middle High moves; a small middle block cannot fund the second Far. -/
private theorem twoFarPhaseOneLowMiddle {h i k g v y W R Z : Nat}
    (dep : i+2=h) (big : 1000000000*(h+1000)<2^h)
    (whi : 2800*W<2^h) (gh : g<h) (kh : k<h)
    (mass : 12*v+W+3*h+27=8*2^h)
    (ym : v<y) (zp : 4≤Z)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z)
    (first : 4*(4*2^i)+3*g+3*k+42=R+3*(v+2)+3*(y+3)) :
    13≤k := by
  have H : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have U : 2*R≤W+15*h+75 := by clear last; omega
  have L : 8*2^h≤8*(2^k*R)+W+9*h+31 := by clear first; omega
  by_cases q : k≤12
  · have E := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 2^k*R≤4096*R at E
    clear first last
    omega
  · omega

private theorem g12WWindow {U P W h : Nat}
    (big : 1000000000*(h+1000)<P)
    (ul : 5*P<4*U) (uu : 3*U<4*P)
    (e : 3*U+12289*W=8*P+60) :
    P<3200*W ∧ 2800*W<P := by omega

private theorem twoFarHighIndexFromWindows {i h c A B : Nat}
    (hc : c=1 ∨ c=2)
    (first : 4*((c+3)*2^i)+A=B)
    (LB : 3*2^h+A<B) (UB : B<10*2^h) :
    i+2=h ∨ (i+1=h ∧ c=1) :=
  twoFarHighIndex hc (by omega) (by omega)

/-- All-scale branch reduction for two separated Far moves in the
older phase-one G12 ancestry. The phase-two low-depth arm remains open. -/
theorem nineG12OlderTwoFarCut {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y) :
    g<h ∧ k<h ∧
    ((i+2=h ∧ ((c=1 ∧ 13≤k) ∨ c=2)) ∨
     (i+1=h ∧ c=1 ∧ k≤12)) := by
  have hm : 64≤h := by clear hu e pFrom; omega
  have big := hugePowerDominates hm
  obtain ⟨ul,_,uu⟩ := nineUBounds hu (powerDominates (Nat.le_trans (by decide : 32≤64) hm))
  obtain ⟨wlo,whi⟩ := g12WWindow big ul uu e
  have M := nineG12MiddleMass pFrom mid.1 e
  obtain ⟨R,Z,rp,zp,prod,last,first,_⟩ := twoFarSourceCoordinates route
  obtain ⟨gh,kh,LB,UB⟩ := nextTwoFarG12Bounds big M wlo whi mid.2 rp zp kp prod last
  have hh1 : 4*((c+3)*2^i)+(3*g+3*k+42)=R+3*(v+2)+3*(y+3) := by
    simpa only [Nat.add_assoc] using first
  have LB1 : 3*2^h+(3*g+3*k+42)<R+3*(v+2)+3*(y+3) := by
    simpa only [Nat.add_assoc] using LB
  have P := twoFarHighIndexFromWindows hc hh1 LB1 UB
  refine ⟨gh,kh,?_⟩
  rcases P with dep|⟨dep,rfl⟩
  · refine Or.inl ⟨dep,?_⟩
    rcases hc with rfl|rfl
    · exact Or.inl ⟨rfl,twoFarPhaseOneLowMiddle dep big whi gh kh M mid.2.1 zp last first⟩
    · exact Or.inr rfl
  · have zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
    rw [Nat.one_mul,←prod] at zle
    exact Or.inr ⟨dep,rfl,twoFarPhaseOneHighMiddle dep wlo M mid.2.2 zle last first⟩

#print axioms twoFarSourceCoordinates
#print axioms twoFarSourceLedger
#print axioms nineG12OlderTwoFarCut
end BB6.F321
