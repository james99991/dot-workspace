import F321OlderReset

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321


private theorem keepLow8192 (w z : Nat) (hw : w=8*z) :
    (64513*w)%8192=w%8192 := by
  rw [hw]
  have E : 64513*(8*z)=8192*(63*z)+8*z := by clear hw; omega
  rw [E,Nat.add_mod (8192*(63*z)) (8*z) 8192,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

private theorem g12SourceSumMod {h U j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    (U+(5223+8064*j))%8192=5880 := by
  let J := 5223+8064*j
  have E : h=4*J := by clear hu; dsimp [J]; omega
  have H := nineUres hh hu
  have L : (U+J)%8=0 := by clear hu; dsimp [J]; omega
  have V : U+J=8*((U+J)/8) := by clear hu; omega
  have form : 64513*(U+J)+76040=81920*2^h := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
    rw [E] at hu ⊢
    simp only [Nat.mul_add,←Nat.mul_assoc] at hu ⊢
    rw [Nat.mul_comm 64513 4] at hu
    exact hu
  have Q := keepLow8192 (U+J) ((U+J)/8) V
  have P : (81920*2^h)%8192=0 := by
    rw [show (81920:Nat)=8192*10 by decide,Nat.mul_assoc,Nat.mul_mod_right]
  have C := congrArg (·%8192) form
  change (64513*(U+J)+76040)%8192=(81920*2^h)%8192 at C
  rw [Nat.add_mod (64513*(U+J)) 76040 8192,Q,P,show 76040%8192=2312 by decide] at C
  clear hu hh E H form
  omega

private theorem g12Yodd {U Y P : Nat} (uo : U%2=1)
    (eq : 3*U+12289*Y=8*P+60) :
    Y%2=1 := by omega

private theorem g12EqualAffineMod {n U Y h j P : Nat}
    (hh : h=20892+32256*j)
    (hs : (U+(5223+8064*j))%8192=5880)
    (eq : 8*n+5*h+53=U+4096*Y+4*P)
    (ym : Y%2=1) (pm : P%8192=0) :
    n%1024=(842+336*j)%1024 := by
  have E : 8*(n+21168*j)+109736=(U+(5223+8064*j))+4096*Y+4*P := by omega
  have R : (8*(n+21168*j)+109736)%8192=1784 := by
    rw [E,Nat.add_mod (U+(5223+8064*j)+4096*Y) (4*P) 8192,
      Nat.add_mod (U+(5223+8064*j)) (4096*Y) 8192,hs]
    have a : (4096*Y)%8192=4096 := by omega
    have b : (4*P)%8192=0 := by omega
    rw [a,b]
  clear hh hs eq ym pm E
  have T : (n+21168*j)%1024=842 := by omega
  have E : (n+21168*j)+336*j=n+1024*(21*j) := by omega
  have P := congrArg (·%1024) E
  change ((n+21168*j)+336*j)%1024=(n+1024*(21*j))%1024 at P
  rw [Nat.add_mod (n+21168*j) (336*j) 1024,T,Nat.add_mod_mod,
    Nat.add_mod n (1024*(21*j)) 1024,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod] at P
  exact P.symm

/-- On the older direct-High route of the g=12 family, the
Equal predecessor is forced onto an exact residue lattice.
This is before trying any backwards branches of its own. -/
theorem nineG12EqualAncestor {h j p b v U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (eq : 3*U+12289*Y=8*2^h+60)
    (line : p+h+23=U+4096*Y)
    (mid : p=4*v+6) (older : b+h+2=v+2^h)
    (hr : CounterReach b 1) :
    ∃ n, CounterReach n n ∧ 4096≤n ∧ n%3=2 ∧ n%1024=(842+336*j)%1024 := by
  have Ures := nineUres hh hu
  have T := g12SourceSumMod hh hu
  have Ym := g12Yodd (by clear hu eq line hr; omega : U%2=1) eq
  have D := scaleDvd (h:=h) (m:=13) (by clear hu eq line; omega)
  obtain ⟨z,hz⟩ := D
  change 2^h=8192*z at hz
  have B : b%4=0 := by clear hu eq hr T; omega
  obtain ⟨n,hn,nb⟩ := equalOnlyAncestor hr B
  have poly := authenticCounterPolarity hn
  unfold CounterPolarity at poly
  have P := powerDominates (h:=h) (by clear hu eq line; omega)
  have S : 8*n+5*h+53=U+4096*Y+4*2^h := by clear hu eq hr; omega
  have M : (2^h)%8192=0 := by rw [hz,Nat.mul_mod_right]
  have Mod := g12EqualAffineMod hh T S Ym M
  clear hu eq line T hr
  exact ⟨n,hn,by omega,by omega,Mod⟩

#print axioms nineG12EqualAncestor
end BB6.F321
