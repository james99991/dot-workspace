import F321DirectReset

namespace BB6.F321

@[irreducible] def g12pow (n : Nat) : Nat := 2^n%12289
theorem g12pow_eq (n : Nat) : g12pow n = 2^n%12289 := by unfold g12pow; rfl

private theorem powJoin {a b x y : Nat}
    (h : g12pow a=x) (g : g12pow b=y) :
    g12pow (a+b)=(x*y)%12289 := by
  simp only [g12pow_eq] at h g ⊢
  rw [Nat.pow_add,Nat.mul_mod,h,g]

private theorem r1 : g12pow 1=2 := by rw [g12pow_eq]
private theorem r2 : g12pow 2=4 := by
  have h := powJoin r1 r1
  exact h
private theorem r4 : g12pow 4=16 := by
  have h := powJoin r2 r2
  exact h
private theorem r8 : g12pow 8=256 := by
  have h := powJoin r4 r4
  exact h
private theorem r16 : g12pow 16=4091 := by
  have h := powJoin r8 r8
  exact h
private theorem r32 : g12pow 32=10952 := by
  have h := powJoin r16 r16
  exact h
private theorem r64 : g12pow 64=5664 := by
  have h := powJoin r32 r32
  exact h
private theorem r128 : g12pow 128=6606 := by
  have h := powJoin r64 r64
  exact h
private theorem r256 : g12pow 256=997 := by
  have h := powJoin r128 r128
  exact h
private theorem r512 : g12pow 512=10889 := by
  have h := powJoin r256 r256
  exact h
private theorem r1024 : g12pow 1024=6049 := by
  have h := powJoin r512 r512
  exact h
private theorem r2048 : g12pow 2048=6048 := by
  have h := powJoin r1024 r1024
  exact h
private theorem r4096 : g12pow 4096=6240 := by
  have h := powJoin r2048 r2048
  exact h
private theorem r8192 : g12pow 8192=6048 := by
  have h := powJoin r4096 r4096
  exact h
private theorem r16384 : g12pow 16384=6240 := by
  have h := powJoin r8192 r8192
  exact h
private theorem r32768 : g12pow 32768=6048 := by
  have h := powJoin r16384 r16384
  exact h
private theorem r65536 : g12pow 65536=6240 := by
  have h := powJoin r32768 r32768
  exact h
private theorem piece20892_12 : g12pow 12=4096 := by
  exact powJoin r4 r8
private theorem piece20892_28 : g12pow 28=6829 := by
  exact powJoin piece20892_12 r16
private theorem piece20892_156 : g12pow 156=11744 := by
  exact powJoin piece20892_28 r128
private theorem piece20892_412 : g12pow 412=9640 := by
  exact powJoin piece20892_156 r256
private theorem piece20892_4508 : g12pow 4508=11234 := by
  exact powJoin piece20892_412 r4096
private theorem piece20892_20892 : g12pow 20892=3704 := by
  exact powJoin piece20892_4508 r16384
theorem g12Power20892 : g12pow 20892=3704 := piece20892_20892

private theorem piece53148_12 : g12pow 12=4096 := by
  exact powJoin r4 r8
private theorem piece53148_28 : g12pow 28=6829 := by
  exact powJoin piece53148_12 r16
private theorem piece53148_156 : g12pow 156=11744 := by
  exact powJoin piece53148_28 r128
private theorem piece53148_412 : g12pow 412=9640 := by
  exact powJoin piece53148_156 r256
private theorem piece53148_924 : g12pow 924=9611 := by
  exact powJoin piece53148_412 r512
private theorem piece53148_1948 : g12pow 1948=9969 := by
  exact powJoin piece53148_924 r1024
private theorem piece53148_3996 : g12pow 3996=2678 := by
  exact powJoin piece53148_1948 r2048
private theorem piece53148_20380 : g12pow 20380=9969 := by
  exact powJoin piece53148_3996 r16384
private theorem piece53148_53148 : g12pow 53148=2678 := by
  exact powJoin piece53148_20380 r32768
theorem g12Power53148 : g12pow 53148=2678 := piece53148_53148

private theorem piece85404_12 : g12pow 12=4096 := by
  exact powJoin r4 r8
private theorem piece85404_28 : g12pow 28=6829 := by
  exact powJoin piece85404_12 r16
private theorem piece85404_156 : g12pow 156=11744 := by
  exact powJoin piece85404_28 r128
private theorem piece85404_412 : g12pow 412=9640 := by
  exact powJoin piece85404_156 r256
private theorem piece85404_1436 : g12pow 1436=1055 := by
  exact powJoin piece85404_412 r1024
private theorem piece85404_3484 : g12pow 3484=2649 := by
  exact powJoin piece85404_1436 r2048
private theorem piece85404_19868 : g12pow 19868=1055 := by
  exact powJoin piece85404_3484 r16384
private theorem piece85404_85404 : g12pow 85404=8585 := by
  exact powJoin piece85404_19868 r65536
theorem g12Power85404 : g12pow 85404=8585 := piece85404_85404

private theorem piece117660_12 : g12pow 12=4096 := by
  exact powJoin r4 r8
private theorem piece117660_28 : g12pow 28=6829 := by
  exact powJoin piece117660_12 r16
private theorem piece117660_156 : g12pow 156=11744 := by
  exact powJoin piece117660_28 r128
private theorem piece117660_412 : g12pow 412=9640 := by
  exact powJoin piece117660_156 r256
private theorem piece117660_924 : g12pow 924=9611 := by
  exact powJoin piece117660_412 r512
private theorem piece117660_2972 : g12pow 2972=358 := by
  exact powJoin piece117660_924 r2048
private theorem piece117660_19356 : g12pow 19356=9611 := by
  exact powJoin piece117660_2972 r16384
private theorem piece117660_52124 : g12pow 52124=358 := by
  exact powJoin piece117660_19356 r32768
private theorem piece117660_117660 : g12pow 117660=9611 := by
  exact powJoin piece117660_52124 r65536
theorem g12Power117660 : g12pow 117660=9611 := piece117660_117660

private theorem piece129024_6144 : g12pow 6144=1 := by
  exact powJoin r2048 r4096
private theorem piece129024_14336 : g12pow 14336=6048 := by
  exact powJoin piece129024_6144 r8192
private theorem piece129024_30720 : g12pow 30720=1 := by
  exact powJoin piece129024_14336 r16384
private theorem piece129024_63488 : g12pow 63488=6048 := by
  exact powJoin piece129024_30720 r32768
private theorem piece129024_129024 : g12pow 129024=1 := by
  exact powJoin piece129024_63488 r65536
theorem g12Power129024 : g12pow 129024=1 := piece129024_129024

end BB6.F321

