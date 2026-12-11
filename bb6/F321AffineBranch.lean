import F321BranchJoin

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BB6.F321

private theorem gate181Residue1Leaf0 (j : Nat) : ¬ CounterReach (7488*j+685) (4800*j+437) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+685)+((4800*j+437)-3)/2+2=9888*j+904 := by omega
    have hD : ((4800*j+437)-3)/2=2400*j+217 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+904)+((2400*j+217)-3)/2+2=11088*j+1013 := by omega
      have hD : ((2400*j+217)-3)/2=1200*j+107 := by omega
      rw [hA,hD]
      intro h
      have p := authenticOddFirstModFour h (by omega)
      omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

private theorem gate181Residue1Leaf1 (j : Nat) : ¬ CounterReach (672*j+60) (11616*j+1057) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+60)+((11616*j+1057)-3)/2+2=6480*j+589 := by omega
    have hD : ((11616*j+1057)-3)/2=5808*j+527 := by omega
    rw [hA,hD]
    intro h
    have p := authenticOddFirstModFour h (by omega)
    omega
  · intro par lower guard
    omega

theorem gate181Residue1 (j : Nat) : ¬ CounterReach (6144*j+566) (6144*j+565) := by
  intro h
  have E := gate181RayParents (16*j+1)
  have ea : 384*(16*j+1)+182=6144*j+566 := by omega
  have ed : 384*(16*j+1)+181=6144*j+565 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+1)+217=7488*j+685 := by omega
    have e2 : 300*(16*j+1)+137=4800*j+437 := by omega
    rw [e1,e2] at h
    exact gate181Residue1Leaf0 j h
  · have e1 : 42*(16*j+1)+18=672*j+60 := by omega
    have e2 : 726*(16*j+1)+331=11616*j+1057 := by omega
    rw [e1,e2] at h
    exact gate181Residue1Leaf1 j h

#print axioms gate181Residue1

private theorem gate181Residue3Leaf0 (j : Nat) : ¬ CounterReach (7488*j+1621) (4800*j+1037) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+1621)+((4800*j+1037)-3)/2+2=9888*j+2140 := by omega
    have hD : ((4800*j+1037)-3)/2=2400*j+517 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+2140)+((2400*j+517)-3)/2+2=11088*j+2399 := by omega
      have hD : ((2400*j+517)-3)/2=1200*j+257 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (11088*j+2399)+((1200*j+257)-3)/2+2=11688*j+2528 := by omega
        have hD : ((1200*j+257)-3)/2=600*j+127 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (11688*j+2528)+((600*j+127)-3)/2+2=11988*j+2592 := by omega
          have hD : ((600*j+127)-3)/2=300*j+62 := by omega
          rw [hA,hD]
          intro h
          have p := counterEvenDRequiresFour h (by omega) (by omega)
          omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

private theorem gate181Residue3Leaf1 (j : Nat) : ¬ CounterReach (672*j+144) (11616*j+2509) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+144)+((11616*j+2509)-3)/2+2=6480*j+1399 := by omega
    have hD : ((11616*j+2509)-3)/2=5808*j+1253 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (6480*j+1399)+((5808*j+1253)-3)/2+2=9384*j+2026 := by omega
      have hD : ((5808*j+1253)-3)/2=2904*j+625 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (9384*j+2026)+((2904*j+625)-3)/2+2=10836*j+2339 := by omega
        have hD : ((2904*j+625)-3)/2=1452*j+311 := by omega
        rw [hA,hD]
        intro h
        have p := authenticOddFirstModFour h (by omega)
        omega
      · intro par lower guard
        have hA : ((9384*j+2026)-6)/4=2346*j+505 := by omega
        have hD : (2904*j+625)+3*(((9384*j+2026)-6)/4)=9942*j+2140 := by omega
        rw [hD,hA]
        intro h
        have p := authenticCounterPolarity h
        unfold CounterPolarity at p
        omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

theorem gate181Residue3 (j : Nat) : ¬ CounterReach (6144*j+1334) (6144*j+1333) := by
  intro h
  have E := gate181RayParents (16*j+3)
  have ea : 384*(16*j+3)+182=6144*j+1334 := by omega
  have ed : 384*(16*j+3)+181=6144*j+1333 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+3)+217=7488*j+1621 := by omega
    have e2 : 300*(16*j+3)+137=4800*j+1037 := by omega
    rw [e1,e2] at h
    exact gate181Residue3Leaf0 j h
  · have e1 : 42*(16*j+3)+18=672*j+144 := by omega
    have e2 : 726*(16*j+3)+331=11616*j+2509 := by omega
    rw [e1,e2] at h
    exact gate181Residue3Leaf1 j h

#print axioms gate181Residue3

private theorem gate181Residue5Leaf0 (j : Nat) : ¬ CounterReach (7488*j+2557) (4800*j+1637) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+2557)+((4800*j+1637)-3)/2+2=9888*j+3376 := by omega
    have hD : ((4800*j+1637)-3)/2=2400*j+817 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+3376)+((2400*j+817)-3)/2+2=11088*j+3785 := by omega
      have hD : ((2400*j+817)-3)/2=1200*j+407 := by omega
      rw [hA,hD]
      intro h
      have p := authenticOddFirstModFour h (by omega)
      omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

private theorem gate181Residue5Leaf1 (j : Nat) : ¬ CounterReach (672*j+228) (11616*j+3961) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+228)+((11616*j+3961)-3)/2+2=6480*j+2209 := by omega
    have hD : ((11616*j+3961)-3)/2=5808*j+1979 := by omega
    rw [hA,hD]
    intro h
    have p := authenticOddFirstModFour h (by omega)
    omega
  · intro par lower guard
    omega

theorem gate181Residue5 (j : Nat) : ¬ CounterReach (6144*j+2102) (6144*j+2101) := by
  intro h
  have E := gate181RayParents (16*j+5)
  have ea : 384*(16*j+5)+182=6144*j+2102 := by omega
  have ed : 384*(16*j+5)+181=6144*j+2101 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+5)+217=7488*j+2557 := by omega
    have e2 : 300*(16*j+5)+137=4800*j+1637 := by omega
    rw [e1,e2] at h
    exact gate181Residue5Leaf0 j h
  · have e1 : 42*(16*j+5)+18=672*j+228 := by omega
    have e2 : 726*(16*j+5)+331=11616*j+3961 := by omega
    rw [e1,e2] at h
    exact gate181Residue5Leaf1 j h

#print axioms gate181Residue5

private theorem gate181Residue8Leaf0 (j : Nat) : ¬ CounterReach (7488*j+3961) (4800*j+2537) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+3961)+((4800*j+2537)-3)/2+2=9888*j+5230 := by omega
    have hD : ((4800*j+2537)-3)/2=2400*j+1267 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+5230)+((2400*j+1267)-3)/2+2=11088*j+5864 := by omega
      have hD : ((2400*j+1267)-3)/2=1200*j+632 := by omega
      rw [hA,hD]
      intro h
      have p := counterEvenDRequiresFour h (by omega) (by omega)
      omega
    · intro par lower guard
      have hA : ((9888*j+5230)-6)/4=2472*j+1306 := by omega
      have hD : (2400*j+1267)+3*(((9888*j+5230)-6)/4)=9816*j+5185 := by omega
      rw [hD,hA]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (2472*j+1306)+((9816*j+5185)-3)/2+2=7380*j+3899 := by omega
        have hD : ((9816*j+5185)-3)/2=4908*j+2591 := by omega
        rw [hA,hD]
        intro h
        have p := authenticOddFirstModFour h (by omega)
        omega
      · intro par lower guard
        have hA : ((2472*j+1306)-6)/4=618*j+325 := by omega
        have hD : (9816*j+5185)+3*(((2472*j+1306)-6)/4)=11670*j+6160 := by omega
        rw [hD,hA]
        intro h
        have p := authenticCounterPolarity h
        unfold CounterPolarity at p
        omega
  · intro par lower guard
    omega

private theorem gate181Residue8Leaf1 (j : Nat) : ¬ CounterReach (672*j+354) (11616*j+6139) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+354)+((11616*j+6139)-3)/2+2=6480*j+3424 := by omega
    have hD : ((11616*j+6139)-3)/2=5808*j+3068 := by omega
    rw [hA,hD]
    intro h
    have p := counterEvenDRequiresFour h (by omega) (by omega)
    omega
  · intro par lower guard
    have hA : ((672*j+354)-6)/4=168*j+87 := by omega
    have hD : (11616*j+6139)+3*(((672*j+354)-6)/4)=12120*j+6400 := by omega
    rw [hD,hA]
    intro h
    have p := authenticCounterPolarity h
    unfold CounterPolarity at p
    omega

theorem gate181Residue8 (j : Nat) : ¬ CounterReach (6144*j+3254) (6144*j+3253) := by
  intro h
  have E := gate181RayParents (16*j+8)
  have ea : 384*(16*j+8)+182=6144*j+3254 := by omega
  have ed : 384*(16*j+8)+181=6144*j+3253 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+8)+217=7488*j+3961 := by omega
    have e2 : 300*(16*j+8)+137=4800*j+2537 := by omega
    rw [e1,e2] at h
    exact gate181Residue8Leaf0 j h
  · have e1 : 42*(16*j+8)+18=672*j+354 := by omega
    have e2 : 726*(16*j+8)+331=11616*j+6139 := by omega
    rw [e1,e2] at h
    exact gate181Residue8Leaf1 j h

#print axioms gate181Residue8

private theorem gate181Residue9Leaf0 (j : Nat) : ¬ CounterReach (7488*j+4429) (4800*j+2837) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+4429)+((4800*j+2837)-3)/2+2=9888*j+5848 := by omega
    have hD : ((4800*j+2837)-3)/2=2400*j+1417 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+5848)+((2400*j+1417)-3)/2+2=11088*j+6557 := by omega
      have hD : ((2400*j+1417)-3)/2=1200*j+707 := by omega
      rw [hA,hD]
      intro h
      have p := authenticOddFirstModFour h (by omega)
      omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

private theorem gate181Residue9Leaf1 (j : Nat) : ¬ CounterReach (672*j+396) (11616*j+6865) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+396)+((11616*j+6865)-3)/2+2=6480*j+3829 := by omega
    have hD : ((11616*j+6865)-3)/2=5808*j+3431 := by omega
    rw [hA,hD]
    intro h
    have p := authenticOddFirstModFour h (by omega)
    omega
  · intro par lower guard
    omega

theorem gate181Residue9 (j : Nat) : ¬ CounterReach (6144*j+3638) (6144*j+3637) := by
  intro h
  have E := gate181RayParents (16*j+9)
  have ea : 384*(16*j+9)+182=6144*j+3638 := by omega
  have ed : 384*(16*j+9)+181=6144*j+3637 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+9)+217=7488*j+4429 := by omega
    have e2 : 300*(16*j+9)+137=4800*j+2837 := by omega
    rw [e1,e2] at h
    exact gate181Residue9Leaf0 j h
  · have e1 : 42*(16*j+9)+18=672*j+396 := by omega
    have e2 : 726*(16*j+9)+331=11616*j+6865 := by omega
    rw [e1,e2] at h
    exact gate181Residue9Leaf1 j h

#print axioms gate181Residue9

private theorem gate181Residue12Leaf0 (j : Nat) : ¬ CounterReach (7488*j+5833) (4800*j+3737) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+5833)+((4800*j+3737)-3)/2+2=9888*j+7702 := by omega
    have hD : ((4800*j+3737)-3)/2=2400*j+1867 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+7702)+((2400*j+1867)-3)/2+2=11088*j+8636 := by omega
      have hD : ((2400*j+1867)-3)/2=1200*j+932 := by omega
      rw [hA,hD]
      intro h
      have p := counterEvenDRequiresFour h (by omega) (by omega)
      omega
    · intro par lower guard
      have hA : ((9888*j+7702)-6)/4=2472*j+1924 := by omega
      have hD : (2400*j+1867)+3*(((9888*j+7702)-6)/4)=9816*j+7639 := by omega
      rw [hD,hA]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (2472*j+1924)+((9816*j+7639)-3)/2+2=7380*j+5744 := by omega
        have hD : ((9816*j+7639)-3)/2=4908*j+3818 := by omega
        rw [hA,hD]
        intro h
        have p := counterEvenDRequiresFour h (by omega) (by omega)
        omega
      · intro par lower guard
        omega
  · intro par lower guard
    omega

private theorem gate181Residue12Leaf1 (j : Nat) : ¬ CounterReach (672*j+522) (11616*j+9043) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+522)+((11616*j+9043)-3)/2+2=6480*j+5044 := by omega
    have hD : ((11616*j+9043)-3)/2=5808*j+4520 := by omega
    rw [hA,hD]
    intro h
    have p := counterEvenDRequiresFour h (by omega) (by omega)
    omega
  · intro par lower guard
    have hA : ((672*j+522)-6)/4=168*j+129 := by omega
    have hD : (11616*j+9043)+3*(((672*j+522)-6)/4)=12120*j+9430 := by omega
    rw [hD,hA]
    intro h
    have p := authenticCounterPolarity h
    unfold CounterPolarity at p
    omega

theorem gate181Residue12 (j : Nat) : ¬ CounterReach (6144*j+4790) (6144*j+4789) := by
  intro h
  have E := gate181RayParents (16*j+12)
  have ea : 384*(16*j+12)+182=6144*j+4790 := by omega
  have ed : 384*(16*j+12)+181=6144*j+4789 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+12)+217=7488*j+5833 := by omega
    have e2 : 300*(16*j+12)+137=4800*j+3737 := by omega
    rw [e1,e2] at h
    exact gate181Residue12Leaf0 j h
  · have e1 : 42*(16*j+12)+18=672*j+522 := by omega
    have e2 : 726*(16*j+12)+331=11616*j+9043 := by omega
    rw [e1,e2] at h
    exact gate181Residue12Leaf1 j h

#print axioms gate181Residue12

private theorem gate181Residue13Leaf0 (j : Nat) : ¬ CounterReach (7488*j+6301) (4800*j+4037) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (7488*j+6301)+((4800*j+4037)-3)/2+2=9888*j+8320 := by omega
    have hD : ((4800*j+4037)-3)/2=2400*j+2017 := by omega
    rw [hA,hD]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (9888*j+8320)+((2400*j+2017)-3)/2+2=11088*j+9329 := by omega
      have hD : ((2400*j+2017)-3)/2=1200*j+1007 := by omega
      rw [hA,hD]
      intro h
      have p := authenticOddFirstModFour h (by omega)
      omega
    · intro par lower guard
      omega
  · intro par lower guard
    omega

private theorem gate181Residue13Leaf1 (j : Nat) : ¬ CounterReach (672*j+564) (11616*j+9769) := by
  apply closeAboveReset (by omega)
  · intro par guard
    have hA : (672*j+564)+((11616*j+9769)-3)/2+2=6480*j+5449 := by omega
    have hD : ((11616*j+9769)-3)/2=5808*j+4883 := by omega
    rw [hA,hD]
    intro h
    have p := authenticOddFirstModFour h (by omega)
    omega
  · intro par lower guard
    omega

theorem gate181Residue13 (j : Nat) : ¬ CounterReach (6144*j+5174) (6144*j+5173) := by
  intro h
  have E := gate181RayParents (16*j+13)
  have ea : 384*(16*j+13)+182=6144*j+5174 := by omega
  have ed : 384*(16*j+13)+181=6144*j+5173 := by omega
  rw [ea,ed] at E
  rcases E.mp h with h | h
  · have e1 : 468*(16*j+13)+217=7488*j+6301 := by omega
    have e2 : 300*(16*j+13)+137=4800*j+4037 := by omega
    rw [e1,e2] at h
    exact gate181Residue13Leaf0 j h
  · have e1 : 42*(16*j+13)+18=672*j+564 := by omega
    have e2 : 726*(16*j+13)+331=11616*j+9769 := by omega
    rw [e1,e2] at h
    exact gate181Residue13Leaf1 j h

#print axioms gate181Residue13

private theorem gate277Residue0Leaf0 (j : Nat) : ¬ CounterReach (7488*j+334) (4800*j+212) := by
  intro h
  have p := evenAboveResetOddSource (k:=2) (U:=468*j+21) h (by omega) (by omega) (by simp <;> omega) (by omega)
  omega

theorem gate277Residue0 (j : Nat) : ¬ CounterReach (6144*j+278) (6144*j+277) := by
  intro h
  have E := gate277RaySource (16*j+0)
  have ea : 384*(16*j+0)+278=6144*j+278 := by omega
  have ed : 384*(16*j+0)+277=6144*j+277 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+0)+334=7488*j+334 := by omega
  have e2 : 300*(16*j+0)+212=4800*j+212 := by omega
  rw [e1,e2] at h
  exact gate277Residue0Leaf0 j h

#print axioms gate277Residue0

private theorem gate277Residue1Leaf0 (j : Nat) : ¬ CounterReach (7488*j+802) (4800*j+512) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((7488*j+802)-6)/4=1872*j+199 := by omega
    have hD : (4800*j+512)+3*(((7488*j+802)-6)/4)=10416*j+1109 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (1872*j+199)+((10416*j+1109)-3)/2+2=7080*j+754 := by omega
      have hD : ((10416*j+1109)-3)/2=5208*j+553 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (7080*j+754)+((5208*j+553)-3)/2+2=9684*j+1031 := by omega
        have hD : ((5208*j+553)-3)/2=2604*j+275 := by omega
        rw [hA,hD]
        intro h
        have p := authenticOddFirstModFour h (by omega)
        omega
      · intro par lower guard
        have hA : ((7080*j+754)-6)/4=1770*j+187 := by omega
        have hD : (5208*j+553)+3*(((7080*j+754)-6)/4)=10518*j+1114 := by omega
        rw [hD,hA]
        intro h
        have p := authenticCounterPolarity h
        unfold CounterPolarity at p
        omega
    · intro par lower guard
      omega

theorem gate277Residue1 (j : Nat) : ¬ CounterReach (6144*j+662) (6144*j+661) := by
  intro h
  have E := gate277RaySource (16*j+1)
  have ea : 384*(16*j+1)+278=6144*j+662 := by omega
  have ed : 384*(16*j+1)+277=6144*j+661 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+1)+334=7488*j+802 := by omega
  have e2 : 300*(16*j+1)+212=4800*j+512 := by omega
  rw [e1,e2] at h
  exact gate277Residue1Leaf0 j h

#print axioms gate277Residue1

private theorem gate277Residue2Leaf0 (j : Nat) : ¬ CounterReach (7488*j+1270) (4800*j+812) := by
  intro h
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=468*j+79) (by omega) (by simp <;> omega) h

theorem gate277Residue2 (j : Nat) : ¬ CounterReach (6144*j+1046) (6144*j+1045) := by
  intro h
  have E := gate277RaySource (16*j+2)
  have ea : 384*(16*j+2)+278=6144*j+1046 := by omega
  have ed : 384*(16*j+2)+277=6144*j+1045 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+2)+334=7488*j+1270 := by omega
  have e2 : 300*(16*j+2)+212=4800*j+812 := by omega
  rw [e1,e2] at h
  exact gate277Residue2Leaf0 j h

#print axioms gate277Residue2

private theorem gate277Residue3Leaf0 (j : Nat) : ¬ CounterReach (7488*j+1738) (4800*j+1112) := by
  intro h
  have p := evenAboveResetOddSource (k:=1) (U:=1872*j+435) h (by omega) (by omega) (by simp <;> omega) (by omega)
  omega

theorem gate277Residue3 (j : Nat) : ¬ CounterReach (6144*j+1430) (6144*j+1429) := by
  intro h
  have E := gate277RaySource (16*j+3)
  have ea : 384*(16*j+3)+278=6144*j+1430 := by omega
  have ed : 384*(16*j+3)+277=6144*j+1429 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+3)+334=7488*j+1738 := by omega
  have e2 : 300*(16*j+3)+212=4800*j+1112 := by omega
  rw [e1,e2] at h
  exact gate277Residue3Leaf0 j h

#print axioms gate277Residue3

private theorem gate277Residue4Leaf0 (j : Nat) : ¬ CounterReach (7488*j+2206) (4800*j+1412) := by
  intro h
  exact noAuthenticEvenSecondOddValuation (k:=2) (q:=117*j+34) (by omega) (by simp <;> omega) h

theorem gate277Residue4 (j : Nat) : ¬ CounterReach (6144*j+1814) (6144*j+1813) := by
  intro h
  have E := gate277RaySource (16*j+4)
  have ea : 384*(16*j+4)+278=6144*j+1814 := by omega
  have ed : 384*(16*j+4)+277=6144*j+1813 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+4)+334=7488*j+2206 := by omega
  have e2 : 300*(16*j+4)+212=4800*j+1412 := by omega
  rw [e1,e2] at h
  exact gate277Residue4Leaf0 j h

#print axioms gate277Residue4

private theorem gate277Residue5Leaf0 (j : Nat) : ¬ CounterReach (7488*j+2674) (4800*j+1712) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((7488*j+2674)-6)/4=1872*j+667 := by omega
    have hD : (4800*j+1712)+3*(((7488*j+2674)-6)/4)=10416*j+3713 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (1872*j+667)+((10416*j+3713)-3)/2+2=7080*j+2524 := by omega
      have hD : ((10416*j+3713)-3)/2=5208*j+1855 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (7080*j+2524)+((5208*j+1855)-3)/2+2=9684*j+3452 := by omega
        have hD : ((5208*j+1855)-3)/2=2604*j+926 := by omega
        rw [hA,hD]
        intro h
        have p := counterEvenDRequiresFour h (by omega) (by omega)
        omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

theorem gate277Residue5 (j : Nat) : ¬ CounterReach (6144*j+2198) (6144*j+2197) := by
  intro h
  have E := gate277RaySource (16*j+5)
  have ea : 384*(16*j+5)+278=6144*j+2198 := by omega
  have ed : 384*(16*j+5)+277=6144*j+2197 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+5)+334=7488*j+2674 := by omega
  have e2 : 300*(16*j+5)+212=4800*j+1712 := by omega
  rw [e1,e2] at h
  exact gate277Residue5Leaf0 j h

#print axioms gate277Residue5

private theorem gate277Residue6Leaf0 (j : Nat) : ¬ CounterReach (7488*j+3142) (4800*j+2012) := by
  intro h
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=468*j+196) (by omega) (by simp <;> omega) h

theorem gate277Residue6 (j : Nat) : ¬ CounterReach (6144*j+2582) (6144*j+2581) := by
  intro h
  have E := gate277RaySource (16*j+6)
  have ea : 384*(16*j+6)+278=6144*j+2582 := by omega
  have ed : 384*(16*j+6)+277=6144*j+2581 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+6)+334=7488*j+3142 := by omega
  have e2 : 300*(16*j+6)+212=4800*j+2012 := by omega
  rw [e1,e2] at h
  exact gate277Residue6Leaf0 j h

#print axioms gate277Residue6

private theorem gate277Residue7Leaf0 (j : Nat) : ¬ CounterReach (7488*j+3610) (4800*j+2312) := by
  intro h
  have p := evenAboveResetOddSource (k:=1) (U:=1872*j+903) h (by omega) (by omega) (by simp <;> omega) (by omega)
  omega

theorem gate277Residue7 (j : Nat) : ¬ CounterReach (6144*j+2966) (6144*j+2965) := by
  intro h
  have E := gate277RaySource (16*j+7)
  have ea : 384*(16*j+7)+278=6144*j+2966 := by omega
  have ed : 384*(16*j+7)+277=6144*j+2965 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+7)+334=7488*j+3610 := by omega
  have e2 : 300*(16*j+7)+212=4800*j+2312 := by omega
  rw [e1,e2] at h
  exact gate277Residue7Leaf0 j h

#print axioms gate277Residue7

private theorem gate277Residue10Leaf0 (j : Nat) : ¬ CounterReach (7488*j+5014) (4800*j+3212) := by
  intro h
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=468*j+313) (by omega) (by simp <;> omega) h

theorem gate277Residue10 (j : Nat) : ¬ CounterReach (6144*j+4118) (6144*j+4117) := by
  intro h
  have E := gate277RaySource (16*j+10)
  have ea : 384*(16*j+10)+278=6144*j+4118 := by omega
  have ed : 384*(16*j+10)+277=6144*j+4117 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+10)+334=7488*j+5014 := by omega
  have e2 : 300*(16*j+10)+212=4800*j+3212 := by omega
  rw [e1,e2] at h
  exact gate277Residue10Leaf0 j h

#print axioms gate277Residue10

private theorem gate277Residue11Leaf0 (j : Nat) : ¬ CounterReach (7488*j+5482) (4800*j+3512) := by
  intro h
  have p := evenAboveResetOddSource (k:=1) (U:=1872*j+1371) h (by omega) (by omega) (by simp <;> omega) (by omega)
  omega

theorem gate277Residue11 (j : Nat) : ¬ CounterReach (6144*j+4502) (6144*j+4501) := by
  intro h
  have E := gate277RaySource (16*j+11)
  have ea : 384*(16*j+11)+278=6144*j+4502 := by omega
  have ed : 384*(16*j+11)+277=6144*j+4501 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+11)+334=7488*j+5482 := by omega
  have e2 : 300*(16*j+11)+212=4800*j+3512 := by omega
  rw [e1,e2] at h
  exact gate277Residue11Leaf0 j h

#print axioms gate277Residue11

private theorem gate277Residue14Leaf0 (j : Nat) : ¬ CounterReach (7488*j+6886) (4800*j+4412) := by
  intro h
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=468*j+430) (by omega) (by simp <;> omega) h

theorem gate277Residue14 (j : Nat) : ¬ CounterReach (6144*j+5654) (6144*j+5653) := by
  intro h
  have E := gate277RaySource (16*j+14)
  have ea : 384*(16*j+14)+278=6144*j+5654 := by omega
  have ed : 384*(16*j+14)+277=6144*j+5653 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+14)+334=7488*j+6886 := by omega
  have e2 : 300*(16*j+14)+212=4800*j+4412 := by omega
  rw [e1,e2] at h
  exact gate277Residue14Leaf0 j h

#print axioms gate277Residue14

private theorem gate277Residue15Leaf0 (j : Nat) : ¬ CounterReach (7488*j+7354) (4800*j+4712) := by
  intro h
  have p := evenAboveResetOddSource (k:=1) (U:=1872*j+1839) h (by omega) (by omega) (by simp <;> omega) (by omega)
  omega

theorem gate277Residue15 (j : Nat) : ¬ CounterReach (6144*j+6038) (6144*j+6037) := by
  intro h
  have E := gate277RaySource (16*j+15)
  have ea : 384*(16*j+15)+278=6144*j+6038 := by omega
  have ed : 384*(16*j+15)+277=6144*j+6037 := by omega
  rw [ea,ed] at E
  have h := E.mp h
  have e1 : 468*(16*j+15)+334=7488*j+7354 := by omega
  have e2 : 300*(16*j+15)+212=4800*j+4712 := by omega
  rw [e1,e2] at h
  exact gate277Residue15Leaf0 j h

#print axioms gate277Residue15

theorem gate181Residues (n : Nat) (r : CounterReach (384*n+182) (384*n+181)) :
    n%16=0 ∨ n%16=2 ∨ n%16=4 ∨ n%16=6 ∨ n%16=7 ∨ n%16=10 ∨ n%16=11 ∨ n%16=14 ∨ n%16=15 := by
  apply Classical.byContradiction
  intro h
  have E : n%16=1 ∨ n%16=3 ∨ n%16=5 ∨ n%16=8 ∨ n%16=9 ∨ n%16=12 ∨ n%16=13 := by omega
  rcases E with e | e | e | e | e | e | e
  · have a : 6144*(n/16)+566=384*n+182 := by omega
    have d : 6144*(n/16)+565=384*n+181 := by omega
    exact gate181Residue1 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+1334=384*n+182 := by omega
    have d : 6144*(n/16)+1333=384*n+181 := by omega
    exact gate181Residue3 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+2102=384*n+182 := by omega
    have d : 6144*(n/16)+2101=384*n+181 := by omega
    exact gate181Residue5 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+3254=384*n+182 := by omega
    have d : 6144*(n/16)+3253=384*n+181 := by omega
    exact gate181Residue8 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+3638=384*n+182 := by omega
    have d : 6144*(n/16)+3637=384*n+181 := by omega
    exact gate181Residue9 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+4790=384*n+182 := by omega
    have d : 6144*(n/16)+4789=384*n+181 := by omega
    exact gate181Residue12 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+5174=384*n+182 := by omega
    have d : 6144*(n/16)+5173=384*n+181 := by omega
    exact gate181Residue13 (n/16) (by rwa [a,d])

#print axioms gate181Residues

theorem gate277Residues (n : Nat) (r : CounterReach (384*n+278) (384*n+277)) :
    n%16=8 ∨ n%16=9 ∨ n%16=12 ∨ n%16=13 := by
  apply Classical.byContradiction
  intro h
  have E : n%16=0 ∨ n%16=1 ∨ n%16=2 ∨ n%16=3 ∨ n%16=4 ∨ n%16=5 ∨ n%16=6 ∨ n%16=7 ∨ n%16=10 ∨ n%16=11 ∨ n%16=14 ∨ n%16=15 := by omega
  rcases E with e | e | e | e | e | e | e | e | e | e | e | e
  · have a : 6144*(n/16)+278=384*n+278 := by omega
    have d : 6144*(n/16)+277=384*n+277 := by omega
    exact gate277Residue0 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+662=384*n+278 := by omega
    have d : 6144*(n/16)+661=384*n+277 := by omega
    exact gate277Residue1 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+1046=384*n+278 := by omega
    have d : 6144*(n/16)+1045=384*n+277 := by omega
    exact gate277Residue2 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+1430=384*n+278 := by omega
    have d : 6144*(n/16)+1429=384*n+277 := by omega
    exact gate277Residue3 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+1814=384*n+278 := by omega
    have d : 6144*(n/16)+1813=384*n+277 := by omega
    exact gate277Residue4 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+2198=384*n+278 := by omega
    have d : 6144*(n/16)+2197=384*n+277 := by omega
    exact gate277Residue5 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+2582=384*n+278 := by omega
    have d : 6144*(n/16)+2581=384*n+277 := by omega
    exact gate277Residue6 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+2966=384*n+278 := by omega
    have d : 6144*(n/16)+2965=384*n+277 := by omega
    exact gate277Residue7 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+4118=384*n+278 := by omega
    have d : 6144*(n/16)+4117=384*n+277 := by omega
    exact gate277Residue10 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+4502=384*n+278 := by omega
    have d : 6144*(n/16)+4501=384*n+277 := by omega
    exact gate277Residue11 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+5654=384*n+278 := by omega
    have d : 6144*(n/16)+5653=384*n+277 := by omega
    exact gate277Residue14 (n/16) (by rwa [a,d])
  · have a : 6144*(n/16)+6038=384*n+278 := by omega
    have d : 6144*(n/16)+6037=384*n+277 := by omega
    exact gate277Residue15 (n/16) (by rwa [a,d])

#print axioms gate277Residues

end BB6.F321

