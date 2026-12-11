import F321G12AdjacentThreePrepared

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem g12LiftReducedMod {h d : Nat} {s c : Int}
    (fit : h<2^37)
    (check : (s*(smallPowMod 2 d 37 h:Int)+c)%(d:Int)=0) :
    (s*(2:Int)^h+c)%(d:Int)=0 := by
  let P := (2:Int)^h
  let M := (d:Int)
  have E : (smallPowMod 2 d 37 h:Int)=P%M := by
    rw [smallPowMod_correct _ _ _ _ fit,←Int.ofNat_mod_ofNat,Int.natCast_pow]
    rfl
  change (s*(smallPowMod 2 d 37 h:Int)+c)%M=0 at check
  rw [E] at check
  have Pdec := Int.emod_add_mul_ediv P M
  have L : s*P+c=(s*(P%M)+c)+M*(s*(P/M)) := by
    have X := congrArg (fun x : Int => s*x) Pdec
    change s*(P%M+M*(P/M))=s*P at X
    grind
  change (s*P+c)%M=0
  rw [L,Int.add_mul_emod_self_left,check]

/-- At the specific lifted index, all scaled exact divisions exist.
The V and pre-Far A dividends are reduced after offsetting by 24
and 60, respectively, and using 64 times their denominators. -/
theorem nineG12ThreeLiftModuli :
    let h : Nat := 70546570140
    (327680*(2:Int)^h+(-4551170879745980))%((258052:Nat):Int)=0 ∧
    (1081376*(2:Int)^h+13653512654721060)%((3171201028:Nat):Int)=0 ∧
    (8456175616*(2:Int)^h+(-223721906923898211968-12684804112*24))%
      (((12684804112:Nat)*64):Int)=0 ∧
    (103592206456*(2:Int)^h+(-223721906264288398144-3209255440336*60))%
      (((3209255440336:Nat)*64):Int)=0 := by
  exact ⟨g12LiftReducedMod (h:=70546570140) (d:=258052) (s:=327680)
      (c:=-4551170879745980) (by decide) (by decide),
    g12LiftReducedMod (h:=70546570140) (d:=3171201028) (s:=1081376)
      (c:=13653512654721060) (by decide) (by decide),
    g12LiftReducedMod (h:=70546570140) (d:=12684804112*64) (s:=8456175616)
      (c:=-223721906923898211968-12684804112*24) (by decide) (by decide),
    g12LiftReducedMod (h:=70546570140) (d:=3209255440336*64) (s:=103592206456)
      (c:=-223721906264288398144-3209255440336*60) (by decide) (by decide)⟩

#print axioms nineG12ThreeLiftModuli
end BB6.F321
