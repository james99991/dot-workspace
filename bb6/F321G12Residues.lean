import F321G12Powers

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321


private theorem g12pow_add (a b : Nat) :
    g12pow (a+b)=(g12pow a*g12pow b)%12289 := by
  simp only [g12pow_eq,Nat.pow_add]
  exact Nat.mul_mod _ _ _

private theorem g12pow_mul (a b : Nat) :
    g12pow (a*b)=(g12pow a)^b%12289 := by
  simp only [g12pow_eq,Nat.pow_mul]
  exact Nat.pow_mod _ _ _

private theorem g12pow_bound (a : Nat) : g12pow a<12289 := by
  rw [g12pow_eq]
  exact Nat.mod_lt _ (by decide)

private theorem g12PowerCycle (j : Nat) :
    g12pow (20892+32256*j)=
      if j%4=0 then 3704 else if j%4=1 then 2678 else if j%4=2 then 8585 else 9611 := by
  have E : 20892+32256*j = (20892+32256*(j%4))+129024*(j/4) := by omega
  have P : g12pow (129024*(j/4))=1 := by
    rw [g12pow_mul,g12Power129024,Nat.one_pow]
  rw [E,g12pow_add,P,Nat.mul_one,Nat.mod_eq_of_lt (g12pow_bound _)]
  have S : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases S with s|s|s|s
  · rw [s]; exact g12Power20892
  · rw [s]; exact g12Power53148
  · rw [s]; exact g12Power85404
  · rw [s]; exact g12Power117660

private theorem invert6562 (t r : Nat) (hr : (6562*t)%12289=r) :
    t%12289=(1354*r)%12289 := by
  calc
    t%12289 = ((1354*6562)*t)%12289 := by
      rw [Nat.mul_mod (1354*6562) t 12289,show (1354*6562)%12289=1 by decide,Nat.one_mul,Nat.mod_mod]
    _ = (1354*(6562*t))%12289 := by rw [Nat.mul_assoc]
    _ = (1354*r)%12289 := by
      rw [Nat.mul_mod 1354 (6562*t) 12289,hr,show 1354%12289=1354 by decide]

private theorem g12EliminateU {P U Y h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*P)
    (eq : 3*U+12289*Y=8*P+60) :
    1081376*P+6242793984*j+4059812388=258052*12289*Y := by

  have E : 258052*(3*U+12289*Y)=258052*(8*P+60) := congrArg (258052*·) eq
  have H : 3*(258052*U+64513*h+304160)=3*(327680*P) := congrArg (3*·) hu
  clear eq hu
  simp only [Nat.mul_add,←Nat.mul_assoc] at E H
  rw [Nat.mul_comm 3 258052] at H
  have R : 1081376*P+193539*h+16395600 =258052*12289*Y := by omega
  rw [hh] at R
  clear E H hh
  omega


private theorem g12CRT {j r d : Nat} (h : j%12289=r) (s : j%4=(r+d)%4)
    (rr : r<12289) (dd : d<4) :
    j%49156=12289*d+r := by
  let q := j/12289
  have J : j=12289*q+r := by dsimp [q]; omega
  have K : q%4=d := by
    have X := congrArg (·%4) J
    change j%4=(12289*q+r)%4 at X
    rw [s,Nat.add_mod (12289*q) r 4,Nat.mul_mod 12289 q 4,show 12289%4=1 by decide,Nat.one_mul,Nat.mod_mod] at X
    clear h J s
    omega

  have Q : q=4*(q/4)+d := by omega
  have W : j=49156*(q/4)+(12289*d+r) := by
    calc
      j = 12289*q+r := J
      _ = 12289*(4*(q/4)+d)+r := congrArg (fun t => 12289*t+r) Q
      _ = _ := by simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
  have B : 12289*d+r<49156 := by
    clear h s J K Q W
    omega
  calc
    _ = (49156*(q/4)+(12289*d+r))%49156 := congrArg (·%49156) W
    _ = _ := by rw [Nat.add_mod (49156*(q/4)) (12289*d+r) 49156,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt B]

/-- Admissible integer quotients for the phase-one route with
the shortest surviving final High block g=12, as a necessary
condition on the terminal family's own index. -/
theorem nineG12IndexCut {h U Y j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (eq : 3*U+12289*Y=8*2^h+60) :
    j%49156=4456 ∨ j%49156=24219 ∨ j%49156=30454 ∨ j%49156=35269 := by
  have L := g12EliminateU (P:=2^h) hh hu eq
  have R : (258052*12289*Y)%12289=0 := by
    rw [Nat.mul_comm 258052 12289,Nat.mul_assoc,Nat.mul_mod_right]
  have rr := congrArg (·%12289) L
  change (1081376*2^h+6242793984*j+4059812388)%12289=(258052*12289*Y)%12289 at rr
  rw [Nat.add_mod (1081376*2^h+6242793984*j) 4059812388 12289,
    Nat.add_mod (1081376*2^h) (6242793984*j) 12289,R,
    Nat.mul_mod 1081376 (2^h) 12289,Nat.mul_mod 6242793984 j 12289,
    show 1081376%12289=12233 by decide,show 6242793984%12289=6562 by decide,
    show 4059812388%12289=6059 by decide,←Nat.mul_mod 6562 j 12289] at rr
  have PP := g12PowerCycle j
  rw [←g12pow_eq,hh,PP] at rr
  clear hu eq L R PP hh
  have s : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases s with s|s|s|s
  · have T : (6562*j)%12289=4741 := by
      simp only [s,ite_true] at rr
      rw [show (12233*3704)%12289=1489 by decide] at rr
      have v := Nat.mod_lt (6562*j) (by decide : 0<12289)
      generalize (6562*j)%12289=u at rr v ⊢
      clear s
      omega
    have H := invert6562 j 4741 T
    change j%12289=4456 at H
    exact Or.inl (g12CRT (j:=j) (r:=4456) (d:=0) H s (by decide) (by decide))
  · have T : (6562*j)%12289=8730 := by
      simp only [s,ite_true,show (1:Nat)≠0 by decide,ite_false] at rr
      rw [show (12233*2678)%12289=9789 by decide] at rr
      have v := Nat.mod_lt (6562*j) (by decide : 0<12289)
      generalize (6562*j)%12289=u at rr v ⊢
      clear s
      omega
    have H := invert6562 j 8730 T
    change j%12289=10691 at H
    exact Or.inr (Or.inr (Or.inr (g12CRT (j:=j) (r:=10691) (d:=2) H s (by decide) (by decide))))
  · have T : (6562*j)%12289=7719 := by
      simp only [s,ite_true,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,ite_false] at rr
      rw [show (12233*8585)%12289=10800 by decide] at rr
      have v := Nat.mod_lt (6562*j) (by decide : 0<12289)
      generalize (6562*j)%12289=u at rr v ⊢
      clear s
      omega
    have H := invert6562 j 7719 T
    change j%12289=5876 at H
    exact Or.inr (Or.inr (Or.inl (g12CRT (j:=j) (r:=5876) (d:=2) H s (by decide) (by decide))))
  · have T : (6562*j)%12289=3730 := by
      simp only [s,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,ite_false] at rr
      rw [show (12233*9611)%12289=2500 by decide] at rr
      have v := Nat.mod_lt (6562*j) (by decide : 0<12289)
      generalize (6562*j)%12289=u at rr v ⊢
      clear s
      omega
    have H := invert6562 j 3730 T
    change j%12289=11930 at H
    exact Or.inr (Or.inl (g12CRT (j:=j) (r:=11930) (d:=1) H s (by decide) (by decide)))

#print axioms nineG12IndexCut
end BB6.F321
