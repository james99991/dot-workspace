private theorem arcPow_pos (xs : List Nat) : 1≤arcPow xs :=
  Nat.one_le_pow _ _ (by decide)


private theorem p6PowLinear (k : Nat) : k+1≤4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega


private theorem p6BudgetEight (j a b c d e f g h : Nat)
    (J : j%2=0)
    (A : a%2=1) (B : b%2=1) (C : c%2=1) (D : d%2=1)
    (E : e%2=1) (F : f%2=1) (G : g%2=1) (H : h%2=1) :
    ClockBudget j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g+4096*j,h] := by
  simp only [ClockBudget,←Nat.mul_assoc]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
     by omega,by omega,by omega,by omega,by omega,by omega,H⟩


private theorem p6SpendEight (j a b c d e f g h : Nat) :
    clockSweep j [a+j,b+4*j,c+16*j,d+64*j,e+256*j,f+1024*j,g+4096*j,h] =
      [a,b,c,d,e,f,g,h+16384*j] := by
  -- The coefficients are [1,4,16,64,256,1024,4096,16384].
  -- Stop symbolic reduction before specializing any large constant.
  simp only [clockSweep,←Nat.mul_assoc,Nat.add_sub_cancel]


private theorem p6GeoArgsAppend (f : Nat) (A B : List Nat) :
    geoArgs f (A++B)=geoArgs (f*4^B.length) A ++ geoArgs f B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append,geoArgs,List.length_append,ih,Nat.pow_add]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]


private theorem p6GeoUpReverse (f : Nat) (L : List Nat) : (geoArgs f L.reverse).reverse=p6GeoUp f L := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons,p6GeoArgsAppend,List.reverse_append]
    simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append]
    simp only [show (4:Nat)^(0+1)=4 by decide]
    rw [Nat.mul_comm f 4,ih]
    rfl


private theorem p6GeoPeelLast (p q g l : Nat) (xs : List Nat) :
    peelEnd p q (xs++[g,l])=(g,l) ∧
       peelDonors p q (xs++[g,l])=(p::q::xs).map (fun v => 2*v+1) := by
  induction xs generalizing p q with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨A,B⟩ := ih q a
    exact ⟨A,by simpa only [peelDonors,List.cons_append,List.map_cons] using congrArg (fun L => (2*p+1)::L) B⟩


private theorem p6GeoDebit (m b : Nat) (U R : List Nat) (MB : b≤m) (BP : 1≤b) :
    debitPrefix (2*b-2) ((p6GeoUp m U).map (fun x => 2*x+1) ++ R) =
      p6GeoFeedPrefix (m-b) U ++ debitPrefix (2*(b*4^U.length)-2) R := by
  induction U generalizing m b with
  | nil => simp [p6GeoFeedPrefix,p6GeoUp]
  | cons x U ih =>
    simp only [p6GeoUp,List.map_cons,List.cons_append,debitPrefix,p6GeoFeedPrefix,List.length_cons,Nat.pow_succ]
    have h : 2*(m-1+x)+1-(2*b-2)=2*(m-b+x)+1 := by omega
    rw [h,show 6+4*(2*b-2)=2*(4*b)-2 by omega,ih (4*m) (4*b) (by omega) (by omega),
      ←Nat.mul_sub]
    have K : 4*b*4^U.length=b*(4^U.length*4) := by ac_rfl
    rw [K]


private theorem p6GeoPeelSplit (P f x y g l : Nat) (U : List Nat) :
    p6GeoPeel P f x y g l U =
      ((22528*P-161)::(1536*P-14)::geoArgs (16*f) (x::y::U.reverse)) ++
        [4*f-1+g,f-1+l] := by
  unfold p6GeoPeel
  rw [p6GeoArgsAppend]
  simp only [List.length_cons,List.length_nil,show (0+1+1:Nat)=2 by decide,
    show (4:Nat)^2=16 by decide,Nat.mul_comm f 16,List.cons_append]
  simp only [geoArgs,List.length_cons,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.zero_add,
    show (4:Nat)^(0+1)=4 by decide,Nat.mul_comm f 4]


private theorem p6GeoPow (U : List Nat) :
    ∀ f x y g l, arcPow (p6GeoPeel (arcPow U) f x y g l U)=4096*arcPow U := by
  intro f x y g l
  change 4^(p6GeoPeel (arcPow U) f x y g l U).length=_
  have L : (p6GeoPeel (arcPow U) f x y g l U).length=U.length+6 := by
    simp [p6GeoPeel,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [L,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  rfl


private theorem p6GeoFeedAppend (a : Nat) (U V : List Nat) :
    p6GeoFeedPrefix a (U++V)=p6GeoFeedPrefix a U++p6GeoFeedPrefix (a*4^U.length) V := by
  induction U generalizing a with
  | nil => simp [p6GeoFeedPrefix]
  | cons c U ih =>
    simp only [List.cons_append,p6GeoFeedPrefix,List.length_cons,Nat.pow_succ,ih]
    have K : 4*a*4^U.length=a*(4^U.length*4) := by ac_rfl
    rw [K]


private theorem p6GeoOuterPacket (P : Nat) (HP : 4≤P) :
    debitPrefix (768*P-2)
      [2*(1536*P-14)+1,2*(22528*P-161)+1,2*(8192*P-1933)+1,2*(98304*P-23198)+1] ++
    clockSweep (48*(4096*P)-2) [2*(131072*P+92787)+1,9] =
      [2304*P-25,41984*P-319,4096*P-3863,147456*P-46393,65536*P+185577,786432*P+1] := by
  simp only [debitPrefix,clockSweep,List.append_nil,List.cons_append,List.nil_append,List.cons.injEq,and_true]
  repeat' constructor <;> omega


private theorem p6GeoOrdinaryTime (U : List Nat) (k : Nat) (K : k=U.length+6) :
    3456*(4096*arcPow U)+38-k+p6TriadChainTime U.length 8+1380748+18*U.length =
      4608*(4096*arcPow U)+6*(U.length+5)-3337842 := by
  let P := arcPow U
  have P0 : U.length+1≤P := p6PowLinear U.length
  have A : U.length+1≤4718592*P := by omega
  have L : U.length≤P-1 := by omega
  unfold p6TriadChainTime
  change 3456*(4096*P)+38-k+(4718592*(P-1)-11*U.length)+1380748+18*U.length =
      4608*(4096*P)+6*(U.length+5)-3337842
  rw [←Nat.mul_assoc 3456,←Nat.mul_assoc 4608]
  omega


private theorem p6HalfNormalize (u d t : Nat) (H : d≤u) (E : 2*d=t+3) :
    2*(u-d)+3=2*u-t := by omega


private theorem p6FeedPrefixDebitTwice (a b : Nat) (U : List Nat) (H : b≤a) :
    p6PrefixDebit (2*b) (p6GeoFeedPrefix a U)=p6GeoFeedPrefix (a-b) U := by
  induction U generalizing a b with
  | nil => rfl
  | cons s U ih =>
    simp only [p6PrefixDebit,p6GeoFeedPrefix]
    have K : 4*(2*b)=2*(4*b) := by ac_rfl
    have I : 2*(a+s)+1-2*b=2*(a-b+s)+1 := by omega
    rw [K,I,ih _ _ (by omega),←Nat.mul_sub]


private theorem p6GeoGenerated (m p q : Nat) (U T : List Nat) (HP : 1≤p) (HM : 1≤m) :
    p6GeneratedWidths U.length p q T (p6GeoFeedPrefix (m+8) U) =
      (p6GeoFeedPrefix m U).reverse ++ (2*p+1)::(2*q+3)::T.map (fun v => 2*v+3) := by
  induction U generalizing m p q T with
  | nil => rfl
  | cons s U ih =>
    have E : (2*(m+8+s)+1-17)/2=m+s := by omega
    have G : p6PrefixDebit 48 (p6GeoFeedPrefix (4*(m+8)) U) = p6GeoFeedPrefix (4*m+8) U := by
      exact (p6FeedPrefixDebitTwice (4*(m+8)) 24 U (by omega)).trans
        (congrArg (fun x => p6GeoFeedPrefix x U) (by omega))
    simp only [List.length_cons,p6GeneratedWidths,p6GeoFeedPrefix,List.reverse_cons,List.append_assoc,
       List.cons_append,List.nil_append]
    rw [E,G,ih (4*m) (m+s) (p-1) (q::T) (by omega) (by omega)]
    simp only [List.cons_append,List.nil_append,List.map_cons,show 2*(p-1)+3=2*p+1 by omega]


private theorem p6GeoWidthsAppend (f : Nat) (U V : List Nat) :
    geoWidths f (U++V)=geoWidths (f*4^V.length) U++geoWidths f V := by
  induction U with
  | nil => rfl
  | cons s U ih =>
    simp only [List.cons_append,geoWidths,List.length_append,ih,Nat.pow_add]
    rw [←Nat.mul_assoc,Nat.mul_right_comm]


private theorem p6GeoFeedReverse (m : Nat) (U : List Nat) :
    (p6GeoFeedPrefix m U).reverse=geoWidths (2*m) U.reverse := by
  induction U generalizing m with
  | nil => rfl
  | cons s U ih =>
    rw [List.reverse_cons,p6GeoWidthsAppend]
    simp only [p6GeoFeedPrefix,List.reverse_cons,List.length_cons,List.length_nil,Nat.pow_zero,
      Nat.mul_one,Nat.zero_add,geoWidths,ih]
    simp only [show (4:Nat)^1=4 by decide,Nat.mul_add]
    have K : 2*(4*m)=2*m*4 := by ac_rfl
    rw [K]


private theorem splitP6Tail (z u v t : Nat) (xs : List Nat) :
    ∃ (U : List Nat) (g l : Nat), z::u::v::t::xs=U.reverse++[g,l] ∧ U.length=xs.length+2 := by
  let L := z::u::v::t::xs
  have H := List.length_reverse (as:=L)
  cases E : L.reverse with
  | nil => simp [L,E] at H
  | cons l S =>
    cases S with
    | nil => simp [L,E] at H
    | cons g U =>
      have A : L=U.reverse++[g,l] := by
        have J := congrArg List.reverse E
        simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,List.cons_append,
          List.nil_append] using J
      rw [E] at H
      simp only [L,List.length_cons] at H
      exact ⟨U,g,l,A,by omega⟩


private theorem p7PeelSplitLast (V : List Nat) (g l p q : Nat) (R : List Nat)
    (h : p::q::R=V++[g,l]) :
    peelEnd p q R=(g,l) ∧ peelDonors p q R=V.map (fun x => 2*x+1) := by
  induction V generalizing p q R with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons a V ih =>
    cases R with
    | nil =>
      have L := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at L
      omega
    | cons b R =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,gH⟩ := h
      obtain ⟨E,F⟩ := ih q b R gH
      exact ⟨E,by simpa only [peelDonors,List.map_cons] using congrArg (fun L => (2*p+1)::L) F⟩


private theorem p7ZeroFeed (s : Nat) (U : List Nat) :
    p7SealFeedPrefix s 0 U=p6GeoFeedPrefix s U := by
  induction U generalizing s with
  | nil => rfl
  | cons a U ih => simp only [p7SealFeedPrefix,p6GeoFeedPrefix,Nat.add_zero,Nat.mul_zero,ih]


private theorem p7OpenScale (P : Nat) (HP : 1≤P) :
    1048576*P=4*(262144*(P-1))+1048576 := by
  rw [←Nat.mul_assoc]
  omega


private theorem p7GeomExponent (P k t : Nat) (HP : P=4^(t+1)) :
    4^(t+2+k)=4*P*4^k := by
  rw [HP,Nat.pow_add,show t+2=t+1+1 by omega,Nat.pow_succ]
  ac_rfl


private theorem p7LastTwoExists (a b : Nat) (U : List Nat) :
    ∃ V g l, a::b::U=V++[g,l] := by
  let L := a::b::U
  have B := List.length_reverse (as:=L)
  cases E : L.reverse with
  | nil => simp [L,E] at B
  | cons l S =>
    cases S with
    | nil => simp [L,E] at B
    | cons g V =>
      have F := congrArg List.reverse E
      rw [List.reverse_reverse] at F
      refine ⟨V.reverse,g,l,?_⟩
      simpa only [L,List.reverse_cons,List.nil_append,List.append_assoc,
        List.cons_append] using F


