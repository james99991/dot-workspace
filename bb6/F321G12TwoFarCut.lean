import F321G12TwoFar
import F321G12TwoFarScale

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace BB6.F321

def TwoFarLead (h i c n : Nat) : Prop :=
  (i+2=h ∧ c=1 ∧ n=16) ∨ (i+2=h ∧ c=2 ∧ n=20) ∨
    (i+1=h ∧ c=1 ∧ n=32)

private theorem normalizeTwoFarLead {h i c n k : Nat}
    (lead : TwoFarLead h i c n) :
    16*2^k*((c+3)*2^i)=n*2^k*2^h := by
  rcases lead with ⟨dep,rfl,rfl⟩|⟨dep,rfl,rfl⟩|⟨dep,rfl,rfl⟩
  · rw [←dep,Nat.pow_add]
    change 16*2^k*(4*2^i)=16*2^k*(2^i*4)
    ac_rfl
  · rw [←dep,Nat.pow_add]
    change 16*2^k*(5*2^i)=20*2^k*(2^i*4)
    have E : (16*5:Nat)=(20*4:Nat) := by decide
    calc
      _ = (16*5)*2^k*2^i := by ac_rfl
      _ = (20*4)*2^k*2^i := congrArg (fun x : Nat => x*2^k*2^i) E
      _ = _ := by ac_rfl
  · rw [←dep,Nat.pow_succ]
    change 16*2^k*(4*2^i)=32*2^k*(2^i*2)
    have E : (16*4:Nat)=(32*2:Nat) := by decide
    calc
      _ = (16*4)*2^k*2^i := by ac_rfl
      _ = (32*2)*2^k*2^i := congrArg (fun x : Nat => x*2^k*2^i) E
      _ = _ := by ac_rfl

theorem scaleCastMass {V W h : Nat}
    (m : 12*V+W+3*h+27=8*2^h) :
    12*((V:Int)+2)+(W:Int)+3*(h:Int)+3=8*(2:Int)^h := by
  have E := congrArg (fun x : Nat => (x:Int)) m
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at E
  change 12*(V:Int)+(W:Int)+3*(h:Int)+27=8*(2:Int)^h at E
  omega

theorem scaleCastU {U h : Nat}
    (u : 258052*U+64513*h+304160=327680*2^h) :
    258052*(U:Int)+64513*(h:Int)+304160=327680*(2:Int)^h := by
  have E := congrArg (fun x : Nat => (x:Int)) u
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at E
  change 258052*(U:Int)+64513*(h:Int)+304160=327680*(2:Int)^h at E
  exact E

theorem scaleCastW {U W h : Nat}
    (w : 3*U+12289*W=8*2^h+60) :
    3*(U:Int)+12289*(W:Int)=8*(2:Int)^h+60 := by
  have E := congrArg (fun x : Nat => (x:Int)) w
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at E
  change 3*(U:Int)+12289*(W:Int)=8*(2:Int)^h+60 at E
  exact E

private theorem scaleCastRoute {h i k g c v y R Z n : Nat}
    (lead : TwoFarLead h i c n)
    (prod : y+3=2^g*Z)
    (last : 4*(2^k*R)+3*g+24=3*(v+2)+3*(y+3)+Z)
    (first : 4*((c+3)*2^i)+3*g+3*k+42=R+3*(v+2)+3*(y+3)) :
    (3*(4*(2:Int)^k+1)*(2:Int)^g+1)*(Z:Int)+3*(4*(2:Int)^k+1)*((v:Int)+2)=
      (n:Int)*(2:Int)^k*(2:Int)^h+12*(2:Int)^k*((g:Int)+(k:Int))+
        168*(2:Int)^k+3*(g:Int)+24 := by
  have E := twoFarSourceLedger prod last first
  rw [normalizeTwoFarLead (k:=k) lead] at E
  have H := congrArg (fun x : Nat => (x:Int)) E
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at H
  change (3*(4*(2:Int)^k+1)*(2:Int)^g+1)*(Z:Int)+3*(4*(2:Int)^k+1)*((v:Int)+2)=
      (n:Int)*(2:Int)^k*(2:Int)^h+12*(2:Int)^k*((g:Int)+(k:Int))+
        168*(2:Int)^k+3*(g:Int)+24 at H
  exact H

def TwoFarScaleBound (h k g n : Nat) : Prop :=
  let L : Int := 3*(4*2^k+1)
  let D := twoFarD (2^k) n
  let B := L^(h/g)*twoFarW (2^k) h k g
  L*2^g+1≤D*(B+D)+B

/-- The guarded two-Far path has the exact affine ledger, including
the zero-length terminal High case. -/
theorem nineG12OlderTwoFarExactLedger {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k)
    (route : TwoFarSource b c i k g v y) :
    ∃ n Z : Nat, TwoFarLead h i c n ∧ g<h ∧
      (3*(4*2^k+1)*2^g+1)*(12684804112*(Z:Int))=
        twoFarD (2^k) n*2^h+twoFarW (2^k) h k g := by
  obtain ⟨gh,_,P⟩ := nineG12OlderTwoFarCut hh hu pFrom mid e hc kp route
  have choice : ∃ n, TwoFarLead h i c n := by
    rcases P with ⟨dep,⟨rfl,_⟩|rfl⟩|⟨dep,rfl,_⟩
    · exact ⟨16,Or.inl ⟨dep,rfl,rfl⟩⟩
    · exact ⟨20,Or.inr (Or.inl ⟨dep,rfl,rfl⟩)⟩
    · exact ⟨32,Or.inr (Or.inr ⟨dep,rfl,rfl⟩)⟩
  obtain ⟨n,L⟩ := choice
  obtain ⟨R,Z,_,_,prod,last,first,_⟩ := twoFarSourceCoordinates route
  have E := twoFarAffineEliminate (scaleCastMass (nineG12MiddleMass pFrom mid.1 e))
    (scaleCastU hu) (scaleCastW e) (scaleCastRoute L prod last first)
  exact ⟨n,Z,L,gh,E⟩

/-- All-scale moving divisibility attached to the checked guarded route,
for the older G12 case. No choice of numerical run cap is involved. -/
theorem nineG12OlderTwoFarMovingCut {h j p v y U W c i k g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (kp : 0<k) (gp : 0<g)
    (route : TwoFarSource b c i k g v y) :
    ∃ n, TwoFarLead h i c n ∧ TwoFarScaleBound h k g n := by
  obtain ⟨n,Z,L,gh,E⟩ := nineG12OlderTwoFarExactLedger hh hu pFrom mid e hc kp route
  have NS : (n:Int)=16 ∨ (n:Int)=20 ∨ (n:Int)=32 := by
    rcases L with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact ⟨n,L,twoFarMovingScaleCut NS gp (Nat.le_of_lt gh) E⟩

#print axioms nineG12OlderTwoFarExactLedger
#print axioms nineG12OlderTwoFarMovingCut
end BB6.F321
