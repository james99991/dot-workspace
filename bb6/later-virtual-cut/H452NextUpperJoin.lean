import H452NextUpperConnectors
namespace BB6.H452
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- All widths A,B,C,D,E,F,H,K,M,R here are physical. Only w is stored.
The transition theorems below operate on the original macro configuration. -/
theorem bH452JoinUpperToEleven {n : Nat}
    (A B C D E F H k q m z w : Nat) (T : List (TokL × Nat))
    (EqA : A=2*m+6*q+12) (EqB : B=24*q+48)
    (EqC : C=6*z+200+2*(k+1)+96*q+6*m)
    (P : D%2=1 ∧ E%2=0 ∧ F%2=0 ∧ H%2=0)
    (Bnd : 2*q+2*z+11≤D ∧ 4*C+16*(k+1)+210≤E ∧ 2≤F ∧ 8≤H ∧ 1≤m)
    (At : MacroAt n
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,C-2*(k+1)-5)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,B-3)::(.O,1)::(.W,A-1)::(.O,1)::(.W,2)::
        (.Z,0)::(.W,D-1)::(.Z,0)::(.W,H-1)::(.O,1)::(.W,0)::(.Z,0)::(.W,w)::T,
        [(.Z,0),(.O,0),(.W,E-24*(k+1)-179),(.O,1),(.W,F+96*(k+1)+711)]⟩) :
    let K := D-5-2*q-2*z
    let M := E-4*C-16*(k+1)-168
    let R := F+16*C+64*(k+1)+672
    MacroAt (n+59748+27648*q+1728*m+1728*z)
      ⟨.mBR,(.O,0)::(.W,w)::T,
        [(.O,0),(.Z,0),(.O,0),(.Z,0),(.W,H-2),(.O,1),(.W,K-5),
         (.O,1),(.W,M-41),(.O,1),(.W,R+159)]⟩ := by
  let J := k+1
  let T0 := (.Z,0)::(.W,H-1)::(.O,1)::(.W,0)::(.Z,0)::(.W,w)::T
  let a5 := (C-2*J-96*q-96)/2
  let c5 := (A-6*q-8)/2
  let d5 := (D-2*q-3)/2
  let p5 := (E-24*J-384*q-558)/2
  let r5 := (F+96*J+710)/2
  have H5 : MacroAt n
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a5+96*q+91)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,24*q+45)::(.O,1)::(.W,2*c5+6*q+7)::
        (.O,1)::(.W,2)::(.Z,0)::(.W,2*d5+2*q+2)::T0,
        [(.Z,0),(.O,0),(.W,2*p5+384*q+379),(.O,1),(.W,2*r5+1)]⟩ := by
    rw [show 2*a5+96*q+91=C-2*J-5 by dsimp only [a5]; omega,
        show 24*q+45=B-3 by omega,
        show 2*c5+6*q+7=A-1 by dsimp only [c5]; omega,
        show 2*d5+2*q+2=D-1 by dsimp only [d5]; omega,
        show 2*p5+384*q+379=E-24*J-179 by dsimp only [p5]; omega,
        show 2*r5+1=F+96*J+711 by dsimp only [r5]; omega]
    exact At
  have F5 := bH452NormalizeSecondFourThroughFive q a5 c5 d5 p5 r5 T0 H5
  let t5 := n+27213+27648*q
  let a3 := (D-2*q-5)/2
  let b3 := m-1
  let c3 := (C-2*J-96*q-180)/2
  let d3 := (E-24*J-384*q-894)/2
  let r3 := (F+96*J+2222+1536*q)/2
  have H3 : MacroAt t5
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*a3+2)::T0,
        [(.Z,0),(.O,0),(.W,2*b3+7),(.O,1),(.W,23),(.O,1),(.W,2*c3+85),
         (.O,1),(.W,2*d3+337),(.O,1),(.W,2*r3+1)]⟩ := by
    rw [show 2*a3+2=2*d5 by dsimp only [a3,d5]; omega,
        show 2*b3+7=2*c5+1 by dsimp only [b3,c5]; omega,
        show 2*c3+85=2*a5+1 by dsimp only [c3,a5]; omega,
        show 2*d3+337=2*p5+1 by dsimp only [d3,p5]; omega,
        show 2*r3+1=2*r5+1513+1536*q by dsimp only [r3,r5]; omega]
    exact F5
  have F3In := bH452NormalizeFiveToThree a3 b3 c3 d3 r3 T0 H3
  let xs := c3-3*m
  let ys := d3-12*m
  have HF3 : MacroAt (t5+24188)
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*m)::(.Z,0)::(.W,1)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,2*a3)::T0,
        [(.Z,0),(.O,0),(.W,2*xs+6*m+1),(.O,1),(.W,2*ys+24*m+1),(.O,1),(.W,2*r3+1345)]⟩ := by
    rw [show 2*m=2*b3+2 by dsimp only [b3]; omega,
        show 2*xs+6*m+1=2*c3+1 by dsimp only [xs,c3]; omega,
        show 2*ys+24*m+1=2*d3+1 by dsimp only [ys,d3]; omega]
    exact F3In
  have F3 := bH452NormalizeThreeFuel a3 m xs ys (2*r3+1345) (by omega) T0 HF3
  let aa := a3-z-1
  let bb := (H-4)/2
  let rr := ys-12*z-38
  let ss := r3+672+48*m
  let T1 := (.O,1)::(.W,0)::(.Z,0)::(.W,w)::T
  have HA : MacroAt (t5+24188+1728*m)
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::
        (.Z,0)::(.W,2*aa+2*z+2)::(.Z,0)::(.W,2*bb+3)::T1,
        [(.Z,0),(.O,0),(.W,6*z+21),(.O,1),(.W,2*rr+24*z+77),(.O,1),(.W,2*ss+1)]⟩ := by
    rw [show 2*aa+2*z+2=2*a3 by dsimp only [aa,a3]; omega,
        show 2*bb+3=H-1 by dsimp only [bb]; omega,
        show 6*z+21=2*xs+1 by dsimp only [xs,c3]; omega,
        show 2*rr+24*z+77=2*ys+1 by dsimp only [rr,ys,d3]; omega,
        show 2*ss+1=2*r3+1345+96*m by dsimp only [ss]; omega]
    exact F3
  have AR := bH452NormalizeThreeThroughSecondALong z aa bb rr ss T1 HA
  intro K M R
  let ae := aa-2
  let pe := rr-20
  let re := ss+152+48*z
  have HA2 : MacroAt (t5+24188+1728*m+5483+1728*z)
      ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*ae+5)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,2*bb+1)::T1,
        [(.W,3),(.O,1),(.W,2*pe+41),(.O,1),(.W,2*re+1)]⟩ := by
    rw [show 2*ae+5=2*aa+1 by dsimp only [ae,aa,a3]; omega,
        show 2*pe+41=2*rr+1 by dsimp only [pe,rr,ys,d3]; omega,
        show 2*re+1=2*ss+305+96*z by dsimp only [re]; omega]
    rw [show t5+24188+1728*m+5483+1728*z=(t5+24188+1728*m)+(5483+1728*z) by omega]
    simpa only [Nat.add_assoc] using AR
  have End := bH452NormalizeSecondALongToEleven ae bb pe re w T HA2
  have Ck : 2*ae+1=K-5 := by dsimp only [ae,aa,a3,K]; omega
  have Cm : 2*pe+1=M-41 := by dsimp only [pe,rr,ys,d3,M]; omega
  have Cr : 2*re+161=R+159 := by dsimp only [re,ss,r3,R]; omega
  have Ch : 2*bb+2=H-2 := by dsimp only [bb]; omega
  rw [Ck,Cm,Cr,Ch] at End
  rw [show n+59748+27648*q+1728*m+1728*z=
      t5+24188+1728*m+5483+1728*z+2864 by dsimp only [t5]; omega]
  exact End

#print axioms bH452JoinUpperToEleven
end BB6.H452
