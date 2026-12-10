import F321HFReturnHighEquation
namespace BB6.F321
set_option maxHeartbeats 1500000

theorem returnHighFarDown (a d j : Nat) (G : farBlockGood a d (j+1)) :
    farBlockGood a d j := by
  unfold farBlockGood at *
  rw [Nat.pow_succ,←Nat.mul_assoc (4*(a+2)) (4^j) 4] at G
  have P := Nat.mul_le_mul (show 8≤4*(a+2) by omega)
    (show 1≤(4:Nat)^j from Nat.pow_pos (by decide))
  simp only [Nat.mul_one] at P
  omega

theorem returnHighFarFromLast (a d k j : Nat) (J : j≤k)
    (G : farBlockGood a d k) : farBlockGood a d j := by
  induction k with
  | zero =>
    obtain rfl : j=0 := by omega
    exact G
  | succ k ih =>
    by_cases E : j=k+1
    · subst j; exact G
    · exact ih (by omega) (returnHighFarDown a d k G)

theorem returnHighAllHigh (a d n : Nat)
    (E : (d+3)*2^n≤a+d+n+3) : ∀ j<n, highBlockGood a d j := by
  intro j J
  apply oneSwitchHighFromLast a d (n-1) j (by omega)
  have PE : (2:Nat)^n=2*2^(n-1) := by
    calc
      2^n = 2^((n-1)+1) := congrArg (fun k : Nat => 2^k) (by omega)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  unfold highBlockGood
  rw [PE,←Nat.mul_assoc,Nat.mul_comm (d+3) 2] at E
  omega

/-- Sufficient inequalities for an actual H^h F^m H^r trajectory to the gate.
No assertion is made about reachability of (a,d) from blank. -/
theorem returnHighSufficient (a d h m r B : Nat)
    (M : 1≤m)
    (HB : B+(d+3)*2^h=a+d+h+5) (BH : 2≤B)
    (F : 4^m*B+4≤B+((d+3)*2^h+6*m))
    (G : (2*(2:Int)^r*((4:Int)^m-1)+1)*(B:Int)+r =
      (2*(2:Int)^r-1)*(((d+3)*2^h+6*m:Nat):Int)) :
    let D := (d+3)*2^h-3
    let v := 4^m*B-2
    let w := B+((d+3)*2^h+6*m)-4^m*B-3
    (∀ j<h, highBlockGood a d j) ∧ (∀ j<m, farBlockGood (B-2) D j) ∧
      (∀ j<r, highBlockGood v w j) ∧ ∃ k, run (h+m+r) (a,d)=some (k+1,k) := by
  let X := (d+3)*2^h
  let S := X+6*m
  let D := X-3
  let b := B-2
  let Q := (4:Nat)^m
  let P := (2:Nat)^r
  change B+X=a+d+h+5 at HB
  change Q*B+4≤B+S at F
  have XL : 3≤X := by
    have V := Nat.mul_le_mul_left (d+3) (show 1≤(2:Nat)^h from Nat.pow_pos (by decide))
    simp only [Nat.mul_one] at V
    dsimp [X]; omega
  have Qp : 1≤Q := Nat.pow_pos (by decide)
  have Pp : 1≤P := Nat.pow_pos (by decide)
  have QB : 2≤Q*B := by
    have L := Nat.mul_le_mul_right B Qp
    simp at L
    omega
  have H0 : X≤a+d+h+3 := by omega
  obtain ⟨HC, HR⟩ := highGuardBlock h a d (returnHighAllHigh a d h H0)
  change run h (a,d)=some (a+d+h-D,D) at HR
  have E0 : a+d+h-D=b := by dsimp [b,D]; omega
  rw [E0] at HR
  have QE : Q=4*4^(m-1) := by
    unfold Q
    calc
      4^m = 4^((m-1)+1) := congrArg (fun k : Nat => 4^k) (by omega)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  have F0 : farBlockGood b D (m-1) := by
    unfold farBlockGood
    have eB : b+2=B := by dsimp [b]; omega
    rw [eB,Nat.mul_comm 4 B,Nat.mul_assoc,←QE,Nat.mul_comm B Q]
    dsimp [b,D,S] at *
    omega
  obtain ⟨FC,FR⟩ := farGuardBlock m b D
    (fun j J => returnHighFarFromLast b D (m-1) j (by omega) F0)
  let v := Q*B-2
  let w := B+S-Q*B-3
  have VV : (b+2)*4^m-2=v := by
    have eB : b+2=B := by dsimp [b]; omega
    rw [eB,Nat.mul_comm]
  have WW : b+D+6*m-v=w := by dsimp [b,D,v,w,S]; omega
  change run m (b,D)=some ((b+2)*4^m-2,b+D+6*m-((b+2)*4^m-2)) at FR
  rw [VV,WW] at FR
  have BSW : v+w+5=B+S := by dsimp [v,w]; omega
  have W4 : 1≤w := by dsimp [w]; omega
  have WG : (w+3)+Q*B=B+S := by dsimp [w]; omega
  have WI := congrArg (fun n : Nat => (n:Int)) WG
  simp only [Int.natCast_add,Int.natCast_mul] at WI
  have GI : (2*(P:Int)*((Q:Int)-1)+1)*(B:Int)+(r:Int) =
      (2*(P:Int)-1)*(S:Int) := by
    unfold S X P Q
    rw [Int.natCast_pow,Int.natCast_pow]
    exact G
  have GP : 2*((P:Int)*((w:Int)+3))=(B:Int)+(S:Int)+(r:Int) := by
    have WZ := congrArg (fun x : Int => 2*((P:Int)*x)) WI
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc,
      Int.one_mul,Int.mul_one] at GI WZ ⊢
    omega
  have GN : 2*((w+3)*P)=B+S+r := by
    have I : ((2*((w+3)*P):Nat):Int)=((B+S+r:Nat):Int) := by
      rw [Nat.mul_comm (w+3) P]
      simp only [Int.natCast_mul,Int.natCast_add]
      exact GP
    omega
  let Y := (w+3)*P
  have Y4 : 4≤Y := by
    have V := Nat.mul_le_mul_left (w+3) Pp
    simp only [Nat.mul_one] at V
    dsimp [Y]; omega
  have RH : (w+3)*2^r≤v+w+r+3 := by change Y≤_; change 2*Y=_ at GN; omega
  obtain ⟨RC,RR⟩ := highGuardBlock r v w (returnHighAllHigh v w r RH)
  change run r (v,w)=some (v+w+r-(Y-3),Y-3) at RR
  have End : v+w+r-(Y-3)=Y-3+1 := by change 2*Y=_ at GN; omega
  refine ⟨returnHighAllHigh a d h H0,
    fun j J => returnHighFarFromLast b D (m-1) j (by omega) F0,
    returnHighAllHigh v w r RH,Y-3,?_⟩
  rw [show h+m+r=h+(m+r) by omega,run_add_exact,HR]
  change run (m+r) (b,D)=_
  rw [run_add_exact,FR]
  simpa only [End,Option.bind_some] using RR

#print axioms returnHighSufficient
end BB6.F321

namespace BB6.F321
set_option maxHeartbeats 1500000

/-- An arithmetic test for a legal three-block word ending at the stopping diagonal. -/
theorem returnHighCriterion (a d h m r : Nat) (M : 1≤m) :
    let X := (d+3)*2^h
    let B := a+d+h-(X-3)+2
    let S := X+6*m
    let D := X-3
    let v := 4^m*B-2
    let w := B+S-4^m*B-3
    ((∀ j<h, highBlockGood a d j) ∧
     (∀ j<m, farBlockGood (B-2) D j) ∧
     (∀ j<r, highBlockGood v w j) ∧ ∃ k, run (h+m+r) (a,d)=some (k+1,k)) ↔
    B+X=a+d+h+5 ∧ 4^m*B+4≤B+S ∧
      (2*(2:Int)^r*((4:Int)^m-1)+1)*(B:Int)+r =
        (2*(2:Int)^r-1)*(S:Int) := by
  let X := (d+3)*2^h
  let B := a+d+h-(X-3)+2
  let S := X+6*m
  let D := X-3
  let v := 4^m*B-2
  let w := B+S-4^m*B-3
  have B2 : 2≤B := by dsimp [B]; omega
  constructor
  · intro ⟨H,F,R,G⟩
    change ∀ j<m, farBlockGood (B-2) D j at F
    change ∀ j<r, highBlockGood v w j at R
    obtain ⟨HC,_⟩ := highGuardBlock h a d H
    change D≤a+d+h at HC
    have X3 : 3≤X := by
      have V := Nat.mul_le_mul_left (d+3) (show 1≤(2:Nat)^h from Nat.pow_pos (by decide))
      simp only [Nat.mul_one] at V
      dsimp [X]; omega
    have HB : B+X=a+d+h+5 := by dsimp [B,D] at *; omega
    have FL := F (m-1) (by omega)
    have QE : (4:Nat)^m=4*4^(m-1) := calc
      4^m = 4^((m-1)+1) := congrArg (fun k : Nat => 4^k) (by omega)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
    unfold farBlockGood at FL
    have BB : B-2+2=B := by omega
    rw [BB,Nat.mul_comm 4 B,Nat.mul_assoc,←QE,Nat.mul_comm B (4^m)] at FL
    have FB : 4^m*B+4≤B+S := by dsimp [D,S] at *; omega
    have BE : B-2=a+d+h-((d+3)*2^h-3) := by simp [B,X]
    have VE : v=(B-2+2)*4^m-2 := by rw [BB,Nat.mul_comm B]
    have WE : w=B-2+D+6*m-v := by
      have P := Nat.mul_le_mul_right B (show 1≤(4:Nat)^m from Nat.pow_pos (by decide))
      simp only [Nat.one_mul] at P
      dsimp [w,D,v,S]
      omega
    refine ⟨HB,FB,?_⟩
    have E := returnHighGuardEquation a d h m r H (B-2) v w BE F VE WE R G
    dsimp only at E
    have BI := congrArg (fun n : Nat => (n:Int)) BB
    simp only [Int.natCast_add] at BI
    change ((B-2:Nat):Int)+2=(B:Int) at BI
    rw [BI] at E
    exact E
  · intro ⟨HB,FB,G⟩
    exact returnHighSufficient a d h m r B M HB B2 FB G

#print axioms returnHighCriterion
end BB6.F321
