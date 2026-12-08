import ThinNextStartup8
namespace BB6.H452
set_option maxHeartbeats 1500000

def h452GapLeftStencil (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : Nat)
    (T : List (TokL × Nat)) : List (TokL × Nat) :=
  (.O,0)::(.W,2*v0+192184922)::(.Z,0)::(.W,2*v1+48046232)::(.Z,0)::(.W,2*v2+12011559)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T

def H452GapLeftShape (L : List (TokL × Nat)) : Prop :=
  ∃ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : Nat) (T : List (TokL × Nat)),
    L=h452GapLeftStencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 T

theorem h452GapLeftFromStartup
    (l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29 g : Nat)
    (T : List (TokL × Nat)) :
    let S := h452NormalizeStartupTail l1 l3 l5 l7 l9 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 r27 r29
      ((.Z,1)::(.W,2*g+1)::T)
    (.O,0)::(.W,2*r23+4285825624)::S.drop 2 =
      h452GapLeftStencil
      (r23+2046820351) (r21+2122317823) (r19+2141192191) (r17+2145910783) (r15+2147090431) (r13+2147385343) (r11+2147459071) (r9+2147477503) (r7+2147482111) (r5+2147483263) (r3+2147483551) (l1+2147483623) (l3+2147483641) (l5+2147483646) (l7+2147483646) (l9+2147483648) (g+0) T := by
  simp only [h452NormalizeStartupTail,h452GapLeftStencil,List.drop_succ_cons,List.drop_zero,
    Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]

#print axioms h452GapLeftFromStartup
end BB6.H452
