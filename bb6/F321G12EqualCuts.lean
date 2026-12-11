import F321G12Equal

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BB6.F321

private theorem equalBand {n b : Nat} (big : b≤n)
    (m : n%1024=b%1024) (q : n%3=b%3) :
    ∃ k, n=3072*k+b := by
  have E : 1024 ∣ n-b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have F : 3 ∣ n-b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k,K⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 1024 3) E F
  exact ⟨k,by omega⟩

private theorem indexEval {j r : Nat} (h : j%64=r) :
    (842+336*j)%1024=(842+336*r)%1024 := by
  have E : 842+336*j=(842+336*r)+1024*(21*(j/64)) := by omega
  calc
    _ = ((842+336*r)+1024*(21*(j/64)))%1024 := congrArg (·%1024) E
    _ = _ := by
      rw [Nat.add_mod (842+336*r) (1024*(21*(j/64))) 1024,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]

private theorem noEqual826 (j : Nat) : ¬ CounterReach (3072*j+1850) (3072*j+1850) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1850)-6)/4=768*j+461 := by omega
    have hD : (3072*j+1850)+3*(((3072*j+1850)-6)/4)=5376*j+3233 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+461)+((5376*j+3233)-3)/2+2=3456*j+2078 := by omega
      have hD : ((5376*j+3233)-3)/2=2688*j+1615 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2078)+((2688*j+1615)-3)/2+2=4800*j+2886 := by omega
        have hD : ((2688*j+1615)-3)/2=1344*j+806 := by omega
        rw [hA,hD]
        intro h
        exact noAuthenticEvenSecondOddValuation (k:=1) (q:=300*j+180) (by omega) (by simp <;> omega) h
      · intro par lower guard
        have hA : ((3456*j+2078)-6)/4=864*j+518 := by omega
        have hD : (2688*j+1615)+3*(((3456*j+2078)-6)/4)=5280*j+3169 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+518)+((5280*j+3169)-3)/2+2=3504*j+2103 := by omega
          have hD : ((5280*j+3169)-3)/2=2640*j+1583 := by omega
          rw [hA,hD]
          intro h
          have p := authenticOddFirstModFour h (by omega)
          omega
        · intro par lower guard
          have hA : ((864*j+518)-6)/4=216*j+128 := by omega
          have hD : (5280*j+3169)+3*(((864*j+518)-6)/4)=5928*j+3553 := by omega
          rw [hD,hA]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (216*j+128)+((5928*j+3553)-3)/2+2=3180*j+1905 := by omega
            have hD : ((5928*j+3553)-3)/2=2964*j+1775 := by omega
            rw [hA,hD]
            intro h
            have p := authenticOddFirstModFour h (by omega)
            omega
          · intro par lower guard
            omega
    · intro par lower guard
      omega

private theorem noEqualClass826 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=826) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1850) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual826 j

private theorem noEqual122 (j : Nat) : ¬ CounterReach (3072*j+3194) (3072*j+3194) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+3194)-6)/4=768*j+797 := by omega
    have hD : (3072*j+3194)+3*(((3072*j+3194)-6)/4)=5376*j+5585 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+797)+((5376*j+5585)-3)/2+2=3456*j+3590 := by omega
      have hD : ((5376*j+5585)-3)/2=2688*j+2791 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+3590)+((2688*j+2791)-3)/2+2=4800*j+4986 := by omega
        have hD : ((2688*j+2791)-3)/2=1344*j+1394 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          omega
        · intro par lower guard
          have hA : ((4800*j+4986)-6)/4=1200*j+1245 := by omega
          have hD : (1344*j+1394)+3*(((4800*j+4986)-6)/4)=4944*j+5129 := by omega
          rw [hD,hA]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (1200*j+1245)+((4944*j+5129)-3)/2+2=3672*j+3810 := by omega
            have hD : ((4944*j+5129)-3)/2=2472*j+2563 := by omega
            rw [hA,hD]
            apply closeAboveReset (by omega)
            · intro par guard
              have hA : (3672*j+3810)+((2472*j+2563)-3)/2+2=4908*j+5092 := by omega
              have hD : ((2472*j+2563)-3)/2=1236*j+1280 := by omega
              rw [hA,hD]
              intro h
              have p := counterEvenDRequiresFour h (by omega) (by omega)
              omega
            · intro par lower guard
              have hA : ((3672*j+3810)-6)/4=918*j+951 := by omega
              have hD : (2472*j+2563)+3*(((3672*j+3810)-6)/4)=5226*j+5416 := by omega
              rw [hD,hA]
              intro h
              have p := authenticCounterPolarity h
              unfold CounterPolarity at p
              omega
          · intro par lower guard
            omega
      · intro par lower guard
        have hA : ((3456*j+3590)-6)/4=864*j+896 := by omega
        have hD : (2688*j+2791)+3*(((3456*j+3590)-6)/4)=5280*j+5479 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+896)+((5280*j+5479)-3)/2+2=3504*j+3636 := by omega
          have hD : ((5280*j+5479)-3)/2=2640*j+2738 := by omega
          rw [hA,hD]
          intro h
          have p := counterEvenDRequiresFour h (by omega) (by omega)
          omega
        · intro par lower guard
          omega
    · intro par lower guard
      omega

private theorem noEqualClass122 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=122) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=3194) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual122 j

private theorem noEqual458 (j : Nat) : ¬ CounterReach (3072*j+3530) (3072*j+3530) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+3530)-6)/4=768*j+881 := by omega
    have hD : (3072*j+3530)+3*(((3072*j+3530)-6)/4)=5376*j+6173 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+881)+((5376*j+6173)-3)/2+2=3456*j+3968 := by omega
      have hD : ((5376*j+6173)-3)/2=2688*j+3085 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+3968)+((2688*j+3085)-3)/2+2=4800*j+5511 := by omega
        have hD : ((2688*j+3085)-3)/2=1344*j+1541 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+5511)+((1344*j+1541)-3)/2+2=5472*j+6282 := by omega
          have hD : ((1344*j+1541)-3)/2=672*j+769 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+6282)+((672*j+769)-3)/2+2=5808*j+6667 := by omega
            have hD : ((672*j+769)-3)/2=336*j+383 := by omega
            rw [hA,hD]
            intro h
            have p := authenticOddFirstModFour h (by omega)
            omega
          · intro par lower guard
            have hA : ((5472*j+6282)-6)/4=1368*j+1569 := by omega
            have hD : (672*j+769)+3*(((5472*j+6282)-6)/4)=4776*j+5476 := by omega
            rw [hD,hA]
            intro h
            have p := authenticCounterPolarity h
            unfold CounterPolarity at p
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass458 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=458) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=3530) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual458 j

private theorem noEqual442 (j : Nat) : ¬ CounterReach (3072*j+1466) (3072*j+1466) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1466)-6)/4=768*j+365 := by omega
    have hD : (3072*j+1466)+3*(((3072*j+1466)-6)/4)=5376*j+2561 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+365)+((5376*j+2561)-3)/2+2=3456*j+1646 := by omega
      have hD : ((5376*j+2561)-3)/2=2688*j+1279 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+1646)+((2688*j+1279)-3)/2+2=4800*j+2286 := by omega
        have hD : ((2688*j+1279)-3)/2=1344*j+638 := by omega
        rw [hA,hD]
        intro h
        have p := evenAboveResetOddSource (k:=2) (U:=300*j+143) h (by omega) (by omega) (by simp <;> omega) (by omega)
        omega
      · intro par lower guard
        have hA : ((3456*j+1646)-6)/4=864*j+410 := by omega
        have hD : (2688*j+1279)+3*(((3456*j+1646)-6)/4)=5280*j+2509 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+410)+((5280*j+2509)-3)/2+2=3504*j+1665 := by omega
          have hD : ((5280*j+2509)-3)/2=2640*j+1253 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (3504*j+1665)+((2640*j+1253)-3)/2+2=4824*j+2292 := by omega
            have hD : ((2640*j+1253)-3)/2=1320*j+625 := by omega
            rw [hA,hD]
            apply closeAboveReset (by omega)
            · intro par guard
              have hA : (4824*j+2292)+((1320*j+625)-3)/2+2=5484*j+2605 := by omega
              have hD : ((1320*j+625)-3)/2=660*j+311 := by omega
              rw [hA,hD]
              intro h
              have p := authenticOddFirstModFour h (by omega)
              omega
            · intro par lower guard
              omega
          · intro par lower guard
            omega
        · intro par lower guard
          have hA : ((864*j+410)-6)/4=216*j+101 := by omega
          have hD : (5280*j+2509)+3*(((864*j+410)-6)/4)=5928*j+2812 := by omega
          rw [hD,hA]
          intro h
          have p := authenticCounterPolarity h
          unfold CounterPolarity at p
          omega
    · intro par lower guard
      omega

private theorem noEqualClass442 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=442) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1466) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual442 j

private theorem noEqual778 (j : Nat) : ¬ CounterReach (3072*j+1802) (3072*j+1802) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1802)-6)/4=768*j+449 := by omega
    have hD : (3072*j+1802)+3*(((3072*j+1802)-6)/4)=5376*j+3149 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+449)+((5376*j+3149)-3)/2+2=3456*j+2024 := by omega
      have hD : ((5376*j+3149)-3)/2=2688*j+1573 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2024)+((2688*j+1573)-3)/2+2=4800*j+2811 := by omega
        have hD : ((2688*j+1573)-3)/2=1344*j+785 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+2811)+((1344*j+785)-3)/2+2=5472*j+3204 := by omega
          have hD : ((1344*j+785)-3)/2=672*j+391 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+3204)+((672*j+391)-3)/2+2=5808*j+3400 := by omega
            have hD : ((672*j+391)-3)/2=336*j+194 := by omega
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

private theorem noEqualClass778 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=778) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1802) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual778 j

private theorem noEqual378 (j : Nat) : ¬ CounterReach (3072*j+2426) (3072*j+2426) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+2426)-6)/4=768*j+605 := by omega
    have hD : (3072*j+2426)+3*(((3072*j+2426)-6)/4)=5376*j+4241 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+605)+((5376*j+4241)-3)/2+2=3456*j+2726 := by omega
      have hD : ((5376*j+4241)-3)/2=2688*j+2119 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2726)+((2688*j+2119)-3)/2+2=4800*j+3786 := by omega
        have hD : ((2688*j+2119)-3)/2=1344*j+1058 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          omega
        · intro par lower guard
          have hA : ((4800*j+3786)-6)/4=1200*j+945 := by omega
          have hD : (1344*j+1058)+3*(((4800*j+3786)-6)/4)=4944*j+3893 := by omega
          rw [hD,hA]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (1200*j+945)+((4944*j+3893)-3)/2+2=3672*j+2892 := by omega
            have hD : ((4944*j+3893)-3)/2=2472*j+1945 := by omega
            rw [hA,hD]
            apply closeAboveReset (by omega)
            · intro par guard
              have hA : (3672*j+2892)+((2472*j+1945)-3)/2+2=4908*j+3865 := by omega
              have hD : ((2472*j+1945)-3)/2=1236*j+971 := by omega
              rw [hA,hD]
              intro h
              have p := authenticOddFirstModFour h (by omega)
              omega
            · intro par lower guard
              omega
          · intro par lower guard
            omega
      · intro par lower guard
        have hA : ((3456*j+2726)-6)/4=864*j+680 := by omega
        have hD : (2688*j+2119)+3*(((3456*j+2726)-6)/4)=5280*j+4159 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+680)+((5280*j+4159)-3)/2+2=3504*j+2760 := by omega
          have hD : ((5280*j+4159)-3)/2=2640*j+2078 := by omega
          rw [hA,hD]
          intro h
          have p := counterEvenDRequiresFour h (by omega) (by omega)
          omega
        · intro par lower guard
          omega
    · intro par lower guard
      omega

private theorem noEqualClass378 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=378) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=2426) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual378 j

private theorem noEqual714 (j : Nat) : ¬ CounterReach (3072*j+2762) (3072*j+2762) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+2762)-6)/4=768*j+689 := by omega
    have hD : (3072*j+2762)+3*(((3072*j+2762)-6)/4)=5376*j+4829 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+689)+((5376*j+4829)-3)/2+2=3456*j+3104 := by omega
      have hD : ((5376*j+4829)-3)/2=2688*j+2413 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+3104)+((2688*j+2413)-3)/2+2=4800*j+4311 := by omega
        have hD : ((2688*j+2413)-3)/2=1344*j+1205 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+4311)+((1344*j+1205)-3)/2+2=5472*j+4914 := by omega
          have hD : ((1344*j+1205)-3)/2=672*j+601 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+4914)+((672*j+601)-3)/2+2=5808*j+5215 := by omega
            have hD : ((672*j+601)-3)/2=336*j+299 := by omega
            rw [hA,hD]
            intro h
            have p := authenticOddFirstModFour h (by omega)
            omega
          · intro par lower guard
            have hA : ((5472*j+4914)-6)/4=1368*j+1227 := by omega
            have hD : (672*j+601)+3*(((5472*j+4914)-6)/4)=4776*j+4282 := by omega
            rw [hD,hA]
            intro h
            have p := authenticCounterPolarity h
            unfold CounterPolarity at p
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass714 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=714) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=2762) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual714 j

private theorem noEqual10 (j : Nat) : ¬ CounterReach (3072*j+1034) (3072*j+1034) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1034)-6)/4=768*j+257 := by omega
    have hD : (3072*j+1034)+3*(((3072*j+1034)-6)/4)=5376*j+1805 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+257)+((5376*j+1805)-3)/2+2=3456*j+1160 := by omega
      have hD : ((5376*j+1805)-3)/2=2688*j+901 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+1160)+((2688*j+901)-3)/2+2=4800*j+1611 := by omega
        have hD : ((2688*j+901)-3)/2=1344*j+449 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+1611)+((1344*j+449)-3)/2+2=5472*j+1836 := by omega
          have hD : ((1344*j+449)-3)/2=672*j+223 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+1836)+((672*j+223)-3)/2+2=5808*j+1948 := by omega
            have hD : ((672*j+223)-3)/2=336*j+110 := by omega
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

private theorem noEqualClass10 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=10) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1034) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual10 j

private theorem noEqual650 (j : Nat) : ¬ CounterReach (3072*j+3722) (3072*j+3722) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+3722)-6)/4=768*j+929 := by omega
    have hD : (3072*j+3722)+3*(((3072*j+3722)-6)/4)=5376*j+6509 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+929)+((5376*j+6509)-3)/2+2=3456*j+4184 := by omega
      have hD : ((5376*j+6509)-3)/2=2688*j+3253 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+4184)+((2688*j+3253)-3)/2+2=4800*j+5811 := by omega
        have hD : ((2688*j+3253)-3)/2=1344*j+1625 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+5811)+((1344*j+1625)-3)/2+2=5472*j+6624 := by omega
          have hD : ((1344*j+1625)-3)/2=672*j+811 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+6624)+((672*j+811)-3)/2+2=5808*j+7030 := by omega
            have hD : ((672*j+811)-3)/2=336*j+404 := by omega
            rw [hA,hD]
            intro h
            exact noAuthenticEvenSecondOddValuation (k:=1) (q:=363*j+439) (by omega) (by simp <;> omega) h
          · intro par lower guard
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass650 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=650) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=3722) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual650 j

private theorem noEqual970 (j : Nat) : ¬ CounterReach (3072*j+1994) (3072*j+1994) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1994)-6)/4=768*j+497 := by omega
    have hD : (3072*j+1994)+3*(((3072*j+1994)-6)/4)=5376*j+3485 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+497)+((5376*j+3485)-3)/2+2=3456*j+2240 := by omega
      have hD : ((5376*j+3485)-3)/2=2688*j+1741 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2240)+((2688*j+1741)-3)/2+2=4800*j+3111 := by omega
        have hD : ((2688*j+1741)-3)/2=1344*j+869 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+3111)+((1344*j+869)-3)/2+2=5472*j+3546 := by omega
          have hD : ((1344*j+869)-3)/2=672*j+433 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+3546)+((672*j+433)-3)/2+2=5808*j+3763 := by omega
            have hD : ((672*j+433)-3)/2=336*j+215 := by omega
            rw [hA,hD]
            intro h
            have p := authenticOddFirstModFour h (by omega)
            omega
          · intro par lower guard
            have hA : ((5472*j+3546)-6)/4=1368*j+885 := by omega
            have hD : (672*j+433)+3*(((5472*j+3546)-6)/4)=4776*j+3088 := by omega
            rw [hD,hA]
            intro h
            have p := authenticCounterPolarity h
            unfold CounterPolarity at p
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass970 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=970) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1994) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual970 j

private theorem noEqual266 (j : Nat) : ¬ CounterReach (3072*j+3338) (3072*j+3338) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+3338)-6)/4=768*j+833 := by omega
    have hD : (3072*j+3338)+3*(((3072*j+3338)-6)/4)=5376*j+5837 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+833)+((5376*j+5837)-3)/2+2=3456*j+3752 := by omega
      have hD : ((5376*j+5837)-3)/2=2688*j+2917 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+3752)+((2688*j+2917)-3)/2+2=4800*j+5211 := by omega
        have hD : ((2688*j+2917)-3)/2=1344*j+1457 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+5211)+((1344*j+1457)-3)/2+2=5472*j+5940 := by omega
          have hD : ((1344*j+1457)-3)/2=672*j+727 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+5940)+((672*j+727)-3)/2+2=5808*j+6304 := by omega
            have hD : ((672*j+727)-3)/2=336*j+362 := by omega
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

private theorem noEqualClass266 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=266) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=3338) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual266 j

private theorem noEqual250 (j : Nat) : ¬ CounterReach (3072*j+1274) (3072*j+1274) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1274)-6)/4=768*j+317 := by omega
    have hD : (3072*j+1274)+3*(((3072*j+1274)-6)/4)=5376*j+2225 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+317)+((5376*j+2225)-3)/2+2=3456*j+1430 := by omega
      have hD : ((5376*j+2225)-3)/2=2688*j+1111 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+1430)+((2688*j+1111)-3)/2+2=4800*j+1986 := by omega
        have hD : ((2688*j+1111)-3)/2=1344*j+554 := by omega
        rw [hA,hD]
        intro h
        have p := evenAboveResetOddSource (k:=1) (U:=1200*j+497) h (by omega) (by omega) (by simp <;> omega) (by omega)
        omega
      · intro par lower guard
        have hA : ((3456*j+1430)-6)/4=864*j+356 := by omega
        have hD : (2688*j+1111)+3*(((3456*j+1430)-6)/4)=5280*j+2179 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+356)+((5280*j+2179)-3)/2+2=3504*j+1446 := by omega
          have hD : ((5280*j+2179)-3)/2=2640*j+1088 := by omega
          rw [hA,hD]
          intro h
          exact noAuthenticEvenSecondOddValuation (k:=1) (q:=219*j+90) (by omega) (by simp <;> omega) h
        · intro par lower guard
          omega
    · intro par lower guard
      omega

private theorem noEqualClass250 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=250) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1274) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual250 j

private theorem noEqual906 (j : Nat) : ¬ CounterReach (3072*j+2954) (3072*j+2954) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+2954)-6)/4=768*j+737 := by omega
    have hD : (3072*j+2954)+3*(((3072*j+2954)-6)/4)=5376*j+5165 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+737)+((5376*j+5165)-3)/2+2=3456*j+3320 := by omega
      have hD : ((5376*j+5165)-3)/2=2688*j+2581 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+3320)+((2688*j+2581)-3)/2+2=4800*j+4611 := by omega
        have hD : ((2688*j+2581)-3)/2=1344*j+1289 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+4611)+((1344*j+1289)-3)/2+2=5472*j+5256 := by omega
          have hD : ((1344*j+1289)-3)/2=672*j+643 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+5256)+((672*j+643)-3)/2+2=5808*j+5578 := by omega
            have hD : ((672*j+643)-3)/2=336*j+320 := by omega
            rw [hA,hD]
            intro h
            have p := evenAboveResetOddSource (k:=1) (U:=1452*j+1395) h (by omega) (by omega) (by simp <;> omega) (by omega)
            omega
          · intro par lower guard
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass906 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=906) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=2954) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual906 j

private theorem noEqual202 (j : Nat) : ¬ CounterReach (3072*j+1226) (3072*j+1226) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+1226)-6)/4=768*j+305 := by omega
    have hD : (3072*j+1226)+3*(((3072*j+1226)-6)/4)=5376*j+2141 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+305)+((5376*j+2141)-3)/2+2=3456*j+1376 := by omega
      have hD : ((5376*j+2141)-3)/2=2688*j+1069 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+1376)+((2688*j+1069)-3)/2+2=4800*j+1911 := by omega
        have hD : ((2688*j+1069)-3)/2=1344*j+533 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+1911)+((1344*j+533)-3)/2+2=5472*j+2178 := by omega
          have hD : ((1344*j+533)-3)/2=672*j+265 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+2178)+((672*j+265)-3)/2+2=5808*j+2311 := by omega
            have hD : ((672*j+265)-3)/2=336*j+131 := by omega
            rw [hA,hD]
            intro h
            have p := authenticOddFirstModFour h (by omega)
            omega
          · intro par lower guard
            have hA : ((5472*j+2178)-6)/4=1368*j+543 := by omega
            have hD : (672*j+265)+3*(((5472*j+2178)-6)/4)=4776*j+1894 := by omega
            rw [hD,hA]
            intro h
            have p := authenticCounterPolarity h
            unfold CounterPolarity at p
            omega
        · intro par lower guard
          omega
      · intro par lower guard
        omega
    · intro par lower guard
      omega

private theorem noEqualClass202 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=202) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=1226) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual202 j

private theorem noEqual186 (j : Nat) : ¬ CounterReach (3072*j+2234) (3072*j+2234) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+2234)-6)/4=768*j+557 := by omega
    have hD : (3072*j+2234)+3*(((3072*j+2234)-6)/4)=5376*j+3905 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+557)+((5376*j+3905)-3)/2+2=3456*j+2510 := by omega
      have hD : ((5376*j+3905)-3)/2=2688*j+1951 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2510)+((2688*j+1951)-3)/2+2=4800*j+3486 := by omega
        have hD : ((2688*j+1951)-3)/2=1344*j+974 := by omega
        rw [hA,hD]
        intro h
        exact noAuthenticEvenSecondOddValuation (k:=2) (q:=75*j+54) (by omega) (by simp <;> omega) h
      · intro par lower guard
        have hA : ((3456*j+2510)-6)/4=864*j+626 := by omega
        have hD : (2688*j+1951)+3*(((3456*j+2510)-6)/4)=5280*j+3829 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+626)+((5280*j+3829)-3)/2+2=3504*j+2541 := by omega
          have hD : ((5280*j+3829)-3)/2=2640*j+1913 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (3504*j+2541)+((2640*j+1913)-3)/2+2=4824*j+3498 := by omega
            have hD : ((2640*j+1913)-3)/2=1320*j+955 := by omega
            rw [hA,hD]
            apply closeAboveReset (by omega)
            · intro par guard
              have hA : (4824*j+3498)+((1320*j+955)-3)/2+2=5484*j+3976 := by omega
              have hD : ((1320*j+955)-3)/2=660*j+476 := by omega
              rw [hA,hD]
              intro h
              have p := counterEvenDRequiresFour h (by omega) (by omega)
              omega
            · intro par lower guard
              have hA : ((4824*j+3498)-6)/4=1206*j+873 := by omega
              have hD : (1320*j+955)+3*(((4824*j+3498)-6)/4)=4938*j+3574 := by omega
              rw [hD,hA]
              intro h
              have p := authenticCounterPolarity h
              unfold CounterPolarity at p
              omega
          · intro par lower guard
            omega
        · intro par lower guard
          have hA : ((864*j+626)-6)/4=216*j+155 := by omega
          have hD : (5280*j+3829)+3*(((864*j+626)-6)/4)=5928*j+4294 := by omega
          rw [hD,hA]
          intro h
          have p := authenticCounterPolarity h
          unfold CounterPolarity at p
          omega
    · intro par lower guard
      omega

private theorem noEqualClass186 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=186) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=2234) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual186 j

private theorem noEqual522 (j : Nat) : ¬ CounterReach (3072*j+2570) (3072*j+2570) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+2570)-6)/4=768*j+641 := by omega
    have hD : (3072*j+2570)+3*(((3072*j+2570)-6)/4)=5376*j+4493 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+641)+((5376*j+4493)-3)/2+2=3456*j+2888 := by omega
      have hD : ((5376*j+4493)-3)/2=2688*j+2245 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+2888)+((2688*j+2245)-3)/2+2=4800*j+4011 := by omega
        have hD : ((2688*j+2245)-3)/2=1344*j+1121 := by omega
        rw [hA,hD]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (4800*j+4011)+((1344*j+1121)-3)/2+2=5472*j+4572 := by omega
          have hD : ((1344*j+1121)-3)/2=672*j+559 := by omega
          rw [hA,hD]
          apply closeAboveReset (by omega)
          · intro par guard
            have hA : (5472*j+4572)+((672*j+559)-3)/2+2=5808*j+4852 := by omega
            have hD : ((672*j+559)-3)/2=336*j+278 := by omega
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

private theorem noEqualClass522 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=522) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=2570) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual522 j

private theorem noEqual506 (j : Nat) : ¬ CounterReach (3072*j+3578) (3072*j+3578) := by
  apply closeAboveReset (by omega)
  · intro par guard
    omega
  · intro par lower guard
    have hA : ((3072*j+3578)-6)/4=768*j+893 := by omega
    have hD : (3072*j+3578)+3*(((3072*j+3578)-6)/4)=5376*j+6257 := by omega
    rw [hD,hA]
    apply closeAboveReset (by omega)
    · intro par guard
      have hA : (768*j+893)+((5376*j+6257)-3)/2+2=3456*j+4022 := by omega
      have hD : ((5376*j+6257)-3)/2=2688*j+3127 := by omega
      rw [hA,hD]
      apply closeAboveReset (by omega)
      · intro par guard
        have hA : (3456*j+4022)+((2688*j+3127)-3)/2+2=4800*j+5586 := by omega
        have hD : ((2688*j+3127)-3)/2=1344*j+1562 := by omega
        rw [hA,hD]
        intro h
        have p := evenAboveResetOddSource (k:=1) (U:=1200*j+1397) h (by omega) (by omega) (by simp <;> omega) (by omega)
        omega
      · intro par lower guard
        have hA : ((3456*j+4022)-6)/4=864*j+1004 := by omega
        have hD : (2688*j+3127)+3*(((3456*j+4022)-6)/4)=5280*j+6139 := by omega
        rw [hD,hA]
        apply closeAboveReset (by omega)
        · intro par guard
          have hA : (864*j+1004)+((5280*j+6139)-3)/2+2=3504*j+4074 := by omega
          have hD : ((5280*j+6139)-3)/2=2640*j+3068 := by omega
          rw [hA,hD]
          intro h
          have p := evenAboveResetOddSource (k:=1) (U:=876*j+1019) h (by omega) (by omega) (by simp <;> omega) (by omega)
          omega
        · intro par lower guard
          omega
    · intro par lower guard
      omega

private theorem noEqualClass506 {a : Nat} (big : 4096≤a) (phase : a%3=2)
    (res : a%1024=506) : ¬ CounterReach a a := by
  have H := equalBand (n:=a) (b:=3578) (by omega) (by simpa using res) (by simpa using phase)
  obtain ⟨j,rfl⟩ := H
  exact noEqual506 j

private theorem rejectTwoOldClasses {j n : Nat}
    (res : n%1024=(842+336*j)%1024) (hit : CounterReach n n) :
    j%4≠1 ∧ j%4≠2 := by
  have E : CounterReach (2*n+4) 1 := by
    apply CounterReach.next hit
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have C : n%64=(842+336*j)%64 := by
    have H := congrArg (·%64) res
    change (n%1024)%64=((842+336*j)%1024)%64 at H
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 64∣1024)] using H
  constructor
  · intro jOne
    have S : n%64=26 := by clear res E hit; omega
    exact phaseOne56NoReach (by clear res C hit; omega) E
  · intro jTwo
    have S : n%64=42 := by clear res E hit; omega
    exact phaseOne88NoReach (by clear res C hit; omega) E


theorem g12EqualAllowed64 {j n : Nat} (big : 4096≤n) (phase : n%3=2)
    (res : n%1024=(842+336*j)%1024) (reach : CounterReach n n) :
    j%64=0 ∨ j%64=4 ∨ j%64=15 ∨ j%64=16 ∨ j%64=19 ∨ j%64=20 ∨ j%64=27 ∨ j%64=31 ∨ j%64=32 ∨ j%64=35 ∨ j%64=39 ∨ j%64=43 ∨ j%64=48 ∨ j%64=51 ∨ j%64=55 := by
  apply Classical.byContradiction
  intro neg
  have forbid := rejectTwoOldClasses res reach
  have src : j%64=3 ∨ j%64=7 ∨ j%64=8 ∨ j%64=11 ∨ j%64=12 ∨ j%64=23 ∨ j%64=24 ∨ j%64=28 ∨ j%64=36 ∨ j%64=40 ∨ j%64=44 ∨ j%64=47 ∨ j%64=52 ∨ j%64=56 ∨ j%64=59 ∨ j%64=60 ∨ j%64=63 := by
    have B : j%64<64 := Nat.mod_lt _ (by decide)
    have E : j%4=(j%64)%4 := (Nat.mod_mod_of_dvd _ (by decide : 4∣64)).symm
    rw [E] at forbid
    clear res phase reach big E
    generalize j%64=r at B forbid neg ⊢
    omega
  rcases src with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass826 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass122 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass458 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass442 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass778 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass378 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass714 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass10 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass650 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass970 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass266 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass250 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass906 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass202 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass186 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass522 big phase res reach
  · have R := indexEval r
    rw [R] at res
    exact noEqualClass506 big phase res reach

#print axioms g12EqualAllowed64
end BB6.F321

