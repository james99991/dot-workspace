import F321G12AdjacentEightMiddleFar
import F321G12TwoFarScale
import F321MovingBase

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentEightEliminateV {P h V U W : Int}
    (mass : 12*V+W+3*h+3=8*P)
    (L : 15364*U+3841*(h+24)=V+10240*P+79872) :
    184368*U+46095*h+147747+W=122888*P := by
  have E := congrArg (fun x : Int => 12*x) L
  clear L
  grind

/-- Eliminate both inherited reset counters through the higher g=8
adjacent ledger, rather than approximating the anchor by a power. -/
theorem adjacentEightOldULinear {P h V U W : Int}
    (mass : 12*V+W+3*h+3=8*P)
    (L : 15364*U+3841*(h+24)=V+10240*P+79872)
    (Wlin : 3171201028*W=1081376*P+193539*h+16395600) :
    584667991130304*U + 146176511579199*h + 468535454679516 =
      389702550847488*P := by
  have E := congrArg (fun x : Int => 3171201028*x) (adjacentEightEliminateV mass L)
  clear mass L
  grind

def eightFarLowD (C : Int) : Int := 194889330376768*C-389702550847488

def eightFarLowW (h g : Nat) : Int :=
  146176511579199*h+194889330376768*(3*(g:Int)+24)+468535454679516

theorem adjacentEightLowEliminate {P V K Z C : Int} {h g : Nat}
    (anchor : 584667991130304*V+146176511579199*(h:Int)+468535454679516=
      389702550847488*P)
    (loc : K*Z+3*V=C*P+3*(g:Int)+24) :
    K*(194889330376768*Z)=eightFarLowD C*P+eightFarLowW h g := by
  have E := congrArg (fun x : Int => 194889330376768*x) loc
  unfold eightFarLowD eightFarLowW
  clear loc
  grind

private theorem adjacentOldAnchorCast {h i b v y p U W V : Nat}
    (dep : i+1=h) (anchor : b+2=4*V)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y) :
    584667991130304*(V:Int)+146176511579199*(h:Int)+468535454679516=
      389702550847488*(2:Int)^h := by
  have L := congrArg (fun x : Nat => (x:Int)) (eightAnchorLinear dep anchor route)
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at L
  change 15364*(V:Int)+3841*((h:Int)+24)=((v:Int)+2)+10240*(2:Int)^h+79872 at L
  exact adjacentEightOldULinear (scaleCastMass (nineG12MiddleMass pFrom pm e)) L
    (twoFarLinearW (scaleCastU hu) (scaleCastW e))

private theorem adjacentLowOneFarCast {h i c V X Z g : Nat}
    (dep : i+2=h) (phase : c=1 ∨ c=2)
    (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*((c+3)*2^i)+3*g+24) :
    (3*(2:Int)^g+1)*(Z:Int)+3*(V:Int)=((c:Int)+3)*(2:Int)^h+3*(g:Int)+24 := by
  have P : 2^h=2^i*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have E : (3*2^g+1)*Z+3*V=(c+3)*2^h+3*g+24 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3 (2^g) Z,←prod]
    have Q : 4*((c+3)*2^i)=(c+3)*2^h := by rw [P]; ac_rfl
    rw [Q] at eq
    omega
  have T := congrArg (fun n : Nat => (n:Int)) E
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at T
  change (3*(2:Int)^g+1)*(Z:Int)+3*(V:Int)=((c:Int)+3)*(2:Int)^h+3*(g:Int)+24 at T
  exact T

/-- Exact lower-depth ledger for either earlier reset phase. -/
theorem nineG12AdjacentEightLowOneFarLedger {h i b v y p U W V r c X Z g : Nat}
    (dep : i+1=h) (anchor : b+2=4*V)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (rd : r+2=h) (phase : c=1 ∨ c=2)
    (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*((c+3)*2^r)+3*g+24) :
    (3*(2:Int)^g+1)*(194889330376768*(Z:Int))=
      eightFarLowD ((c:Int)+3)*(2:Int)^h+eightFarLowW h g := by
  exact adjacentEightLowEliminate (adjacentOldAnchorCast dep anchor hu pFrom pm e route)
    (adjacentLowOneFarCast rd phase prod eq)

def EightLowScaleBound (h g c : Nat) : Prop :=
  let D := eightFarLowD ((c:Int)+3)
  let B := (3:Int)^(h/g)*eightFarLowW h g
  3*(2:Int)^g+1≤D*(B+D)+B

/-- All-scale moving restriction on both previously surviving lower
depths, without enumerating powers or limiting a blank-tape replay. -/
theorem eightLowOneFarMovingBound {h g c : Nat} {Z : Int}
    (phase : c=1 ∨ c=2) (gp : 0<g) (gh : g≤h)
    (led : (3*(2:Int)^g+1)*(194889330376768*Z)=
      eightFarLowD ((c:Int)+3)*(2:Int)^h+eightFarLowW h g) :
    EightLowScaleBound h g c := by
  have dp : 0<eightFarLowD ((c:Int)+3) := by
    rcases phase with rfl|rfl <;> decide
  have D3 : eightFarLowD ((c:Int)+3)%3≠0 := by
    rcases phase with rfl|rfl <;> decide
  have wp : 0≤eightFarLowW h g := by unfold eightFarLowW; omega
  exact baseMovingLedgerCut (L:=3) (by decide) (by decide) gp gh dp wp D3 led

#print axioms adjacentEightOldULinear
#print axioms nineG12AdjacentEightLowOneFarLedger
#print axioms eightLowOneFarMovingBound
end BB6.F321
