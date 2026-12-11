import F321PhaseTwoConnector
import F321OddSourceTower

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem scaleGrow (j U : Nat) (hU : 3≤U) :
    U+6*j≤4^j*U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

/-- Avoid truncating either endpoint by adding the common shift to X.
The final Middle pre-state's first counter is 4^j U-2. -/
def DirectBand (j U X : Nat) : Prop :=
  2*(4^j*U)+2≤X+U+6*j ∧ X+U+6*j+3≤4*(4^j*U)

theorem directBandOrder {j U X Y : Nat} (hU : 3≤U)
    (hx : DirectBand j U X) (hy : DirectBand j U Y) : Y<4*X := by
  unfold DirectBand at *
  have E := scaleGrow j U hU
  omega

/-- The guarded High endpoint suffices. The exact second coordinate
greatly simplifies the inequality at the last High. -/
theorem highEndReconstruct {p c g U X : Nat}
    (hU : 2≤U) (hc : 1≤c) (hg : 1≤g)
    (hX : X=(c+3)*2^g) (hs : p+c+g+5=U+X) :
    run g (p,c)=some (U-2,X-3) := by
  let n := g-1
  have gn : g=n+1 := by dsimp [n]; omega
  have hlast : highBlockGood p c n := by
    unfold highBlockGood
    have H := hX
    rw [gn,Nat.pow_succ] at H
    have E : 2*(c+3)*2^n=(c+3)*(2^n*2) := by ac_rfl
    omega
  have down (i : Nat) (h : highBlockGood p c (i+1)) : highBlockGood p c i := by
    unfold highBlockGood at *
    rw [Nat.pow_succ,←Nat.mul_assoc] at h
    have H : 0<2*(c+3)*2^i := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    omega
  have pref (i : Nat) (h : highBlockGood p c i) : ∀ t≤i, highBlockGood p c t := by
    induction i with
    | zero =>
      intro t ht
      obtain rfl : t=0 := by omega
      exact h
    | succ i ih =>
      intro t ht
      by_cases e : t=i+1
      · simpa only [e] using h
      · exact ih (down i h) t (by omega)
  have hh := highGuardBlock g p c (fun t ht => pref n hlast t (by omega))
  have pX : 3≤X := by
    have G := Nat.mul_le_mul_left (c+3) (show 1≤2^g from Nat.pow_pos (by decide))
    rw [hX]
    have H := G; simp only [Nat.mul_one] at H; omega
  dsimp only at hh
  rw [←hX] at hh
  have E : p+c+g-(X-3)=U-2 := by omega
  simpa only [E] using hh.2

theorem farEndReconstruct {j U X : Nat} (hU : 3≤U) (hX : 3≤X)
    (hB : DirectBand j U X) :
    let a := 4^j*U-2
    let d := X+U+6*j-5-a
    run j (U-2,X-3)=some (a,d) := by
  dsimp only
  have S := scaleGrow j U hU
  have hg (i : Nat) (hi : i<j) : farBlockGood (U-2) (X-3) i := by
    have P := Nat.pow_le_pow_right (by decide : 1≤(4:Nat)) (show i+1≤j by omega)
    have G := Nat.mul_le_mul_right U P
    have E : 4*(U-2+2)*4^i=4^(i+1)*U := by
      rw [show U-2+2=U by omega,Nat.pow_succ]
      ac_rfl
    unfold farBlockGood
    rw [E]
    unfold DirectBand at hB
    omega
  have hh := farGuardBlock j (U-2) (X-3) hg
  dsimp only at hh
  rw [show U-2+2=U by omega,Nat.mul_comm U] at hh
  have E : U-2+(X-3)+6*j=X+U+6*j-5 := by omega
  simpa only [E] using hh.2

/-- This predicate carries an actual previous reset-shaped state,
not just a prepared solution for the terminal word. Phase 1's
seed is excluded by the parity of the first counter. -/
def DirectSource (p c g j U X : Nat) : Prop :=
  (c=1 ∨ c=2) ∧ 1≤g ∧
  X=(c+3)*2^g ∧ (if c=1 then g%2=1 else g%2=0) ∧
  p+c+g+5=U+X ∧ DirectBand j U X

theorem directPreparedRun {p c g j U X a : Nat}
    (hU : 3≤U) (hUo : U%2=1) (ha : a+2=4^(j+1)*U)
    (h : DirectSource p c g j U X) :
    run (g+j+1) (p,c)=some (a,2) := by
  obtain ⟨hc,hg,hx,_,hs,hB⟩ := h
  have Xmin : 3≤X := by
    have factor := Nat.mul_le_mul_left (c+3) (show 1≤2^g from Nat.pow_pos (by decide))
    rw [hx]
    have H := factor; simp only [Nat.mul_one] at H; omega
  have Xe : X%2=0 := by
    have P : g=(g-1)+1 := by omega
    rw [hx,P,Nat.pow_succ,←Nat.mul_assoc]
    omega
  have hhi := highEndReconstruct (by omega) (by omega : 1≤c) hg hx hs
  have hfa := farEndReconstruct hU Xmin hB
  let b := 4^j*U-2
  let d := X+U+6*j-5-b
  change run j (U-2,X-3)=some (b,d) at hfa
  have G := scaleGrow j U hU
  have hb : b+2=4^j*U := by dsimp [b]; omega
  have A : a=4*b+6 := by
    rw [Nat.pow_succ,Nat.mul_right_comm,←hb] at ha
    omega
  unfold DirectBand at hB
  have H : step b d=some (a,2) := by
    unfold step
    rw [ite_eq_right (by dsimp [d]; omega),ite_eq_right (by dsimp [d]; omega),
      ite_eq_right (by dsimp [d]; omega),ite_eq_right (by dsimp [d]; omega),
      ite_eq_left (by dsimp [d]; omega),A]
  rw [run_add_exact,run_add_exact,hhi,Option.bind_some,hfa,Option.bind_some,run,H,Option.bind_some,run]

theorem directAuthentic {p c g j U X a : Nat}
    (hr : CounterReach p c) (hU : 3≤U) (ho : U%2=1)
    (ha : a+2=4^(j+1)*U) (h : DirectSource p c g j U X) : CounterReach a 2 :=
  counterRunReach _ _ _ _ _ hr (directPreparedRun hU ho ha h)


theorem powerTwoModThree (g : Nat) :
    2^g%3=if g%2=0 then 1 else 2 := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases h : g%2=0
    · simp [h,show (g+1)%2≠0 by omega]
    · simp [h,show (g+1)%2=0 by omega]

/-- Every genuine direct interval fits the arithmetic predicate.
The input guards identify the consecutive High and Far blocks;
the displayed Middle guard identifies the final reset. -/
theorem directNecessary {p c g j b d r s U : Nat}
    (hr : CounterReach p c) (hc : c=1 ∨ c=2) (he : p%2=0)
    (hu : b+2=U) (ho : U%2=1)
    (hhg : ∀ i<g, highBlockGood p c i) (hh : run g (p,c)=some (b,d))
    (hfg : ∀ i<j, farBlockGood b d i) (hf : run j (b,d)=some (r,s))
    (hm : r+2≤s ∧ s≤3*r) :
    DirectSource p c g j U (d+3) := by
  have H := highGuardBlock g p c hhg
  dsimp only at H
  rw [hh] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  have F := farGuardBlock j b d hfg
  dsimp only at F
  rw [hf] at F
  simp only [Option.some.injEq,Prod.mk.injEq,hu] at F
  have Ug : (4^j*U)≥2 := by
    have := scaleGrow j U (by omega : 3≤U)
    omega
  have gpos : 1≤g := by
    by_cases h : g=0
    · simp [h,run] at hh
      omega
    · omega
  have Dg : d+3=(c+3)*2^g := by
    have P := Nat.mul_le_mul_left (c+3) (show 1≤2^g from Nat.pow_pos (by decide))
    simp only [Nat.mul_one] at P
    omega
  have pol := authenticCounterPolarity (counterRunReach _ _ _ _ _ hr hh)
  unfold CounterPolarity at pol
  have bo : b%2=1 := by omega
  have Dmod : (d+3)%3=2 := by
    rcases pol with seed|p1|p2
    · have h : d=1 := seed.2
      have D := Dg
      rw [show g=(g-1)+1 by omega,Nat.pow_succ,←Nat.mul_assoc] at D
      have G := Nat.mul_le_mul_right (2:Nat) (Nat.mul_le_mul (show 4≤c+3 by omega) (show 1≤2^(g-1) from Nat.pow_pos (by decide)))
      simp only [Nat.mul_one] at G
      omega
    · have e := p1.2.1
      omega
    · have e := p2.1
      omega
  rw [Dg,Nat.mul_mod,powerTwoModThree] at Dmod
  have ps : if c=1 then g%2=1 else g%2=0 := by
    rcases hc with rfl|rfl <;> by_cases e : g%2=0 <;> simp [e] at Dmod ⊢ <;> omega
  refine ⟨hc,gpos,Dg,ps,by omega,?_⟩
  unfold DirectBand
  have Y : r+s+5=U+(d+3)+6*j := by omega
  rw [Nat.mul_comm U] at F
  have Ry : r+2=4^j*U := by omega
  omega

theorem atMostOneDirectHigh {p p' c g g' j U X Y : Nat} (hU : 3≤U)
    (h : DirectSource p c g j U X) (h' : DirectSource p' c g' j U Y) :
    p=p' ∧ g=g' := by
  obtain ⟨hc,_,hx,pg,hs,bx⟩ := h
  obtain ⟨_,_,hy,pg',hs',bY⟩ := h'
  have ord (i l : Nat) (hl : i+2≤l) : (c+3)*2^i*4≤(c+3)*2^l := by
    have H := Nat.mul_le_mul_left (c+3)
      (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hl)
    rw [Nat.pow_add] at H
    simpa only [show (2:Nat)^2=4 by decide,←Nat.mul_assoc] using H
  have ge : g=g' := by
    have xy := directBandOrder hU bx bY
    have yx := directBandOrder hU bY bx
    by_cases e : c=1 <;> simp [e] at pg pg'
    · by_cases s : g<g'
      · have P := ord g g' (by omega)
        omega
      · by_cases t : g'<g
        · have P := ord g' g (by omega)
          omega
        · omega
    · by_cases s : g<g'
      · have P := ord g g' (by omega)
        omega
      · by_cases t : g'<g
        · have P := ord g' g (by omega)
          omega
        · omega
  exact ⟨by rw [ge] at hx hs; omega,ge⟩


theorem powerDominates {h : Nat} (hmin : 32≤h) :
    1000*(h+1000)<2^h := by
  have P (n : Nat) : 1000*(32+n+1000)<2^(32+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 32+(n+1)=32+n+1 by omega,Nat.pow_succ]
      omega
  have J := P (h-32)
  rwa [show 32+(h-32)=h by omega] at J

theorem scaleDvd {h m : Nat} (hmin : m≤h) :
    2^m ∣ 2^h := by
  refine ⟨2^(h-m),?_⟩
  have E : h=m+(h-m) := by omega
  calc
    2^h = 2^(m+(h-m)) := congrArg (fun n : Nat => (2:Nat)^n) E
    _ = _ := by rw [Nat.pow_add]

private theorem atMostLastIfNine {h g c X : Nat}
    (hc : c=1 ∨ c=2) (hx : X=(c+3)*2^g)
    (lo : 5*2^h<4*X) (hi : X<4*2^h) :
    h=g+1 := by
  have one : ¬ h≤g := by
    intro hg
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hg
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at hx <;> omega
  have two : ¬ g+2≤h := by
    intro hg
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hg
    rw [Nat.pow_add] at H
    change 2^g*4≤2^h at H
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at hx <;> omega
  omega



private theorem scaledLower {A B C D R K E U P : Nat}
    (h : A*U+E=B*P) (gap : D*B=A*C+R)
    (bound : D*E+A*K<R*P) : C*P+K<D*U := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  calc
    A*(C*P+K) = (A*C)*P+A*K := by rw [Nat.mul_add,Nat.mul_assoc]
    _ < (A*C)*P+R*P-D*E := by omega
    _ = D*(B*P)-D*E := by rw [←Nat.add_mul,←gap,Nat.mul_assoc]
    _ = A*(D*U) := by
      rw [←h,Nat.mul_add]
      have E : D*(A*U)=A*(D*U) := by ac_rfl
      rw [E]
      omega

private theorem scaledUpper {A B C D E U P : Nat}
    (h : A*U+E=B*P) (gap : D*B<A*C) (p : 0<P) : D*U<C*P := by
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  calc
    A*(D*U) = D*(A*U) := by ac_rfl
    _ ≤ D*(B*P) := Nat.mul_le_mul_left D (by omega)
    _ < A*(C*P) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right gap p

theorem nineUBounds {U h : Nat}
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pow : 1000*(h+1000)<2^h) :
    5*2^h<4*U ∧ 99*U<128*2^h ∧ 3*U<4*2^h := by
  have E : 4*(64513*h+304160)+258052*0 < 20460*2^h :=
    calc
      _ ≤ 300*(1000*(h+1000)) := by omega
      _ < 300*2^h := Nat.mul_lt_mul_of_pos_left pow (by decide)
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hu' : 258052*U+(64513*h+304160)=327680*2^h := by
    simpa only [Nat.add_assoc] using hu
  have L := scaledLower (A:=258052) (B:=327680) (C:=5) (D:=4) (R:=20460) (K:=0)
    (E:=64513*h+304160) (U:=U) (P:=2^h) hu' (by decide) E
  have q : 0<2^h := Nat.pow_pos (by decide)
  exact ⟨by simpa only [Nat.add_zero] using L,
    scaledUpper (D:=99) (C:=128) hu' (by decide) q,
    scaledUpper (D:=3) (C:=4) hu' (by decide) q⟩

private theorem sevenUBounds {U h : Nat}
    (hu : 49216*U+769*h+2322=5120*2^h)
    (pow : 1000*(h+1000)<2^h) :
    3*2^h+10<31*U ∧ 63*U<7*2^h := by
  have E : 31*(769*h+2322)+49216*10 < 11072*2^h :=
    calc
      _ ≤ 100*(1000*(h+1000)) := by omega
      _ < 100*2^h := Nat.mul_lt_mul_of_pos_left pow (by decide)
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hu' : 49216*U+(769*h+2322)=5120*2^h := by
    simpa only [Nat.add_assoc] using hu
  exact ⟨scaledLower (C:=3) (D:=31) hu' (by decide) E,
    scaledUpper (D:=63) (C:=7) hu' (by decide) (Nat.pow_pos (by decide))⟩

theorem nineUres {U h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%64=17 := by
  have hm : h%256=156 := by omega
  have L : (258052*U)%256=(4*U)%256 := by
    rw [Nat.mul_mod 258052 U 256,Nat.mul_mod 4 U 256]
  have H : (64513*h)%256=156 := by rw [Nat.mul_mod,hm]
  have R : (327680*2^h)%256=0 := by
    rw [Nat.mul_mod,show 327680%256=0 by decide,Nat.zero_mul]
  have E := congrArg (·%256) hu
  change (258052*U+64513*h+304160)%256=(327680*2^h)%256 at E
  rw [Nat.add_mod (258052*U+64513*h) 304160 256, Nat.add_mod (258052*U) (64513*h) 256,
    L,H,R,show 304160%256=32 by decide] at E
  clear hu hh H hm L R
  omega

/-- The large F^3/H^9 family does not admit a direct return from
an authentic preceding reset, even though its prepared terminal
word is real. Only mixed previous histories remain. -/
theorem nineNoDirect {p c g U X h j : Nat}
    (hh : h=20892+32256*j)
    (hU : 258052*U+64513*h+304160=327680*2^h)
    (ds : DirectSource p c g 0 U X) :
    ¬ CounterReach p c := by
  obtain ⟨hc,hg,hx,hpar,hs,hB⟩ := ds
  have pow := powerDominates (h:=h) (by omega)
  simp only [DirectBand,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at hB
  obtain ⟨ubLo,_,ubHi⟩ := nineUBounds hU pow
  have Ures := nineUres hh hU
  clear hU pow
  have E := atMostLastIfNine (h:=h) hc hx (by clear hh hx; omega) (by clear hh hx; omega)
  have he : h%2=0 := by omega
  have co : c=1 := by
    rcases hc with H|H
    · exact H
    · subst c
      simp only [show (2:Nat)≠1 by decide,ite_false] at hpar
      omega
  subst c
  have exp : 2^h=2^g*2 := by rw [E,Nat.pow_succ]
  simp only [show (1:Nat)+3=4 by decide] at hx
  have Xform : X=2*2^h := by omega
  have P := scaleDvd (h:=h) (m:=8) (by omega)
  obtain ⟨t,pt⟩ := P
  change 2^h=256*t at pt
  have Hres : h%64=28 := by omega
  have pres : p%64=48 := by
    clear hh hB hg hc hx hpar ubLo ubHi exp he
    omega
  have Q : p=64*(p/64)+48 := by omega
  clear hh hB hg hc hx hpar ubLo ubHi exp he
  exact equalOutputOddValuationNotAuthentic (n:=32*(p/64)+22) (k:=1) (q:=2*(p/64)+1)
    (by omega) (by omega) (by omega) (by simp <;> omega)

private theorem atMostCenterIfSeven {h g c X : Nat}
    (hc : c=1 ∨ c=2) (hx : X=(c+3)*2^g)
    (lo : 3*2^h<X) (hi : X<7*2^h) : h=g := by
  have one : ¬ h+1≤g := by
    intro hg
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hg
    rw [Nat.pow_succ] at H
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at hx <;> omega
  have two : ¬ g+1≤h := by
    intro hg
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hg
    rw [Nat.pow_succ] at H
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at hx <;> omega
  omega

/-- The surviving direct history of the shorter F/H^7 family is
at the same exponent, and is forced into phase two. -/
theorem sevenDirectEquation {p c g U X h j : Nat}
    (hh : h=174+384*j)
    (hU : 49216*U+769*h+2322=5120*2^h)
    (ds : DirectSource p c g 2 U X) :
    c=2 ∧ g=h ∧ 769*(p+2)+139778+299910*j=3925*2^h := by
  obtain ⟨hc,hg,hx,hpar,hs,hB⟩ := ds
  have pow := powerDominates (h:=h) (by omega)
  change 2*(16*U)+2≤X+U+12 ∧ X+U+12+3≤4*(16*U) at hB
  obtain ⟨ubLo,ubHi⟩ := sevenUBounds hU pow
  have E := atMostCenterIfSeven (h:=h) hc hx (by clear hU hh pow hx; omega) (by clear hU hh pow hx; omega)
  have he : h%2=0 := by omega
  have co : c=2 := by
    rcases hc with H|H
    · subst c
      simp only [ite_true] at hpar
      omega
    · exact H
  refine ⟨co,E.symm,?_⟩
  subst c
  rw [←E] at hx hs
  change X=5*2^h at hx
  have A : 64*(769*U+2127+4614*j)=64*(80*2^h) := by
    generalize 2^h=P at hU ⊢
    clear hx pow ubLo ubHi
    omega
  have B := Nat.eq_of_mul_eq_mul_left (by decide : 0<64) A
  calc
    769*(p+2)+139778+299910*j = 769*(p+2+h+5)+2127+4614*j := by
      clear A B hx hU pow ubLo ubHi
      omega
    _ = 769*(U+X)+2127+4614*j := by
      rw [show p+2+h+5=U+X by omega]
    _ = (769*U+2127+4614*j)+769*X := by rw [Nat.mul_add]; omega
    _ = 3925*2^h := by rw [B,hx]; omega

theorem sevenNoDirect {p c g U X h j : Nat}
    (hh : h=174+384*j)
    (hU : 49216*U+769*h+2322=5120*2^h)
    (ds : DirectSource p c g 2 U X)
    (bad : j%2=0 ∨ j%8=1) :
    ¬ CounterReach p c := by
  obtain ⟨rfl,_,E⟩ := sevenDirectEquation hh hU ds
  have P := scaleDvd (h:=h) (m:=4) (by omega)
  obtain ⟨t,pt⟩ := P
  change 2^h=16*t at pt
  have E' := congrArg (·%16) E
  change (769*(p+2)+139778+299910*j)%16=(3925*2^h)%16 at E'
  have r : (3925*2^h)%16=0 := by rw [pt]; omega
  rw [Nat.add_mod (769*(p+2)+139778) (299910*j) 16,
    Nat.add_mod (769*(p+2)) 139778 16,
    Nat.mul_mod 769 (p+2) 16,Nat.mul_mod 299910 j 16,r] at E'
  simp only [show 769%16=1 by decide,Nat.one_mul,Nat.mod_mod,
    show 139778%16=2 by decide,show 299910%16=6 by decide] at E'
  clear hh hU ds E pt r t
  rcases bad with ev|md
  · have V : p+2=2*(4^0*(2*((p+2)/4)+1)) := by simp; omega
    exact noAuthenticEvenSecondOddValuation (by decide) V
  · have V : p+2=2*(4^1*(2*((p+2)/16)+1)) := by simp; omega
    exact noAuthenticEvenSecondOddValuation (by decide) V

/-- For an earlier interval with one Far between the two High
blocks, Y is the shifted second counter immediately after Far.
Eliminate the initial anchor and both intermediate first counters. -/
theorem oneFarEquation {p c i g a d b e U X : Nat}
    (hi : ∀ t<i, highBlockGood p c t) (h1 : run i (p,c)=some (a,d))
    (hf : 3*a+1≤d) (be : b=4*a+6 ∧ e=d-3*a)
    (hg : ∀ t<g, highBlockGood b e t)
    (h2 : run g (b,e)=some (U-2,X-3)) (hu : 2≤U) (hx : 3≤X) :
    ∃ Y, 4≤Y ∧ X=2^g*Y ∧
      3*U+3*X+Y=4*((c+3)*2^i)+3*g+24 := by
  have H := highGuardBlock i p c hi
  dsimp only at H
  rw [h1] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  have G := highGuardBlock g b e hg
  dsimp only at G
  rw [h2] at G
  simp only [Option.some.injEq,Prod.mk.injEq] at G
  have P := Nat.mul_le_mul_left (c+3) (show 1≤2^i from Nat.pow_pos (by decide))
  have Q := Nat.mul_le_mul_left (e+3) (show 1≤2^g from Nat.pow_pos (by decide))
  simp only [Nat.mul_one] at P Q
  refine ⟨e+3,by omega,?_,?_⟩
  · rw [Nat.mul_comm]
    omega
  · omega



/-- If the moving affine term has even valuation, the older
phase-two reset would have odd valuation. No fixed modulus or
upper bound on the exponent of four is imposed. -/
theorem sevenNoDirectMoving {p c g U X h j k q : Nat}
    (hh : h=174+384*j)
    (hU : 49216*U+769*h+2322=5120*2^h)
    (ds : DirectSource p c g 2 U X)
    (valuation : 69889+149955*j=4^k*(2*q+1)) :
    ¬ CounterReach p c := by
  obtain ⟨rfl,_,E⟩ := sevenDirectEquation hh hU ds
  have P := powerDominates (h:=h) (by omega)
  have short : 2*(69889+149955*j)<2^h := by
    clear hU ds
    omega
  let m := 2*k+1
  let B := 2^m
  have Bform : B=2*4^k := by
    dsimp [B,m]
    rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]
  have E' : 769*(p+2)+B*(2*q+1)=3925*2^h := by
    rw [Bform,Nat.mul_assoc,←valuation]
    omega
  have Bt : B≤2*(69889+149955*j) := by
    rw [Bform,valuation,←Nat.mul_assoc]
    have T := Nat.mul_le_mul_left (2*4^k) (show 1≤2*q+1 by omega)
    simpa only [Nat.mul_one] using T
  have exp : m+1≤h := by
    by_cases t : h≤m
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) t
      change 2^h≤B at R
      omega
    · omega
  obtain ⟨z,hz⟩ := scaleDvd exp
  rw [Nat.pow_succ] at hz
  change 2^h=B*2*z at hz
  have R : 3925*2^h=B*(2*(3925*z)) := by rw [hz]; ac_rfl
  have L : B∣769*(p+2) := by
    have D := Nat.dvd_sub (show B∣3925*2^h by rw [R]; exact ⟨_,rfl⟩)
      (show B∣B*(2*q+1) by exact ⟨_,rfl⟩)
    have S : 3925*2^h-B*(2*q+1)=769*(p+2) := by omega
    rwa [S] at D
  have Cp : Nat.Coprime B 769 :=
    Nat.Coprime.pow_left m (by decide : Nat.Coprime 2 769)
  obtain ⟨r,rr⟩ := Cp.dvd_of_dvd_mul_left L
  rw [rr,R] at E'
  have RR : B*(769*r+(2*q+1))=B*(2*(3925*z)) := by
    rw [Nat.mul_add,←Nat.mul_assoc, Nat.mul_comm B 769,Nat.mul_assoc]
    exact E'
  have rOdd := Nat.eq_of_mul_eq_mul_left (show 0<B from Nat.pow_pos (by decide)) RR
  have fact : p+2=2*(4^k*(2*(r/2)+1)) := by
    rw [rr,Bform,Nat.mul_assoc]
    have T : r=2*(r/2)+1 := by omega
    rw [←T]
  exact noAuthenticEvenSecondOddValuation (by decide) fact


/-- Bridge the notation of the existing prepared three-block
certificates back to the scaled odd-source equation. -/
theorem nineFamilySourceEq {a B h U : Nat}
    (hB : 64513*B=5115*2^h+18405) (ha : a+h+7=B+5*2^h)
    (hA : a+2=4*U) :
    258052*U+64513*h+304160=327680*2^h := by
  have E := congrArg (64513*·) ha
  have P : 64513*(a+h+7)=64513*(B+5*2^h) := E
  clear E ha
  simp only [Nat.mul_add,←Nat.mul_assoc,hB] at P
  have Q := congrArg (64513*·) hA
  have G : 64513*(a+2)=64513*(4*U) := Q
  clear Q hA hB
  simp only [Nat.mul_add,←Nat.mul_assoc] at G
  omega

theorem sevenFamilySourceEq {a B h U : Nat}
    (hB : 769*B=1275*2^h+1523) (ha : a+h+7=B+5*2^h)
    (hA : a+2=64*U) :
    49216*U+769*h+2322=5120*2^h := by
  have E := congrArg (769*·) ha
  have P : 769*(a+h+7)=769*(B+5*2^h) := E
  clear E ha
  simp only [Nat.mul_add,←Nat.mul_assoc,hB] at P
  have Q := congrArg (769*·) hA
  have G : 769*(a+2)=769*(64*U) := Q
  clear Q hA hB
  simp only [Nat.mul_add,←Nat.mul_assoc] at G
  omega

theorem nineFamilyNoDirect {a B h U j : Nat}
    (hh : h=20892+32256*j)
    (hB : 64513*B=5115*2^h+18405) (ha : a+h+7=B+5*2^h)
    (hA : a+2=4*U) :
    ¬ ∃ p c g X, CounterReach p c ∧ DirectSource p c g 0 U X := by
  rintro ⟨p,c,g,X,r,ds⟩
  exact nineNoDirect hh (nineFamilySourceEq hB ha hA) ds r

#print axioms nineFamilyNoDirect

#print axioms sevenNoDirectMoving

#print axioms oneFarEquation
#print axioms nineNoDirect
#print axioms sevenDirectEquation
#print axioms sevenNoDirect
#print axioms directNecessary
#print axioms atMostOneDirectHigh
#print axioms directBandOrder
#print axioms highEndReconstruct
#print axioms farEndReconstruct
#print axioms directPreparedRun
end BB6.F321
