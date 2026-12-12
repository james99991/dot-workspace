import H452Backward

/- Exact sparse predecessor certificates. All cells outside a pattern are
   unrestricted, and each certificate excludes it at every primitive step. -/
namespace BB6.H452.GateRightPrefix
open BB6.H452.Backward
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def bAllowed (T : Int → Bool) : Prop :=
  [T 1,T 2,T 3,T 4,T 5,T 6,T 7,T 8] ∈ [[false,false,true,true,false,false,true,true],[false,false,true,true,false,true,true,false],[false,false,true,true,false,true,true,true]]

def eAllowed (T : Int → Bool) : Prop :=
  [T 1,T 2,T 3,T 4,T 5,T 6,T 7] ∈ [[false,true,true,false,false,true,true],[false,true,true,false,true,true,false],[false,true,true,false,true,true,true]]

private def bCut1 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,true)]⟩
private theorem bCut1OK : certificateOK (ball 1 bCut1)=true := by decide
private theorem bCut1Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = true) : False := by
  apply certificateSound _ bCut1OK hr bCut1 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut1,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl <;> assumption

private def bCut01 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,true)]⟩
private theorem bCut01OK : certificateOK (ball 1 bCut01)=true := by decide
private theorem bCut01Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) : False := by
  apply certificateSound _ bCut01OK hr bCut01 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut01,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut000 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,false)]⟩
private theorem bCut000OK : certificateOK (ball 2 bCut000)=true := by decide
private theorem bCut000Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = false) : False := by
  apply certificateSound _ bCut000OK hr bCut000 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut000,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut0010 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,true),(4,false)]⟩
private theorem bCut0010OK : certificateOK (ball 3 bCut0010)=true := by decide
private theorem bCut0010Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = true) (hR4 : T 4 = false) : False := by
  apply certificateSound _ bCut0010OK hr bCut0010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut0010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut00111 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,true),(4,true),(5,true)]⟩
private theorem bCut00111OK : certificateOK (ball 6 bCut00111)=true := by decide
private theorem bCut00111Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = true) (hR4 : T 4 = true) (hR5 : T 5 = true) : False := by
  apply certificateSound _ bCut00111OK hr bCut00111 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut00111,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut0011000 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,true),(4,true),(5,false),(6,false),(7,false)]⟩
private theorem bCut0011000OK : certificateOK (ball 6 bCut0011000)=true := by decide
private theorem bCut0011000Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = true) (hR4 : T 4 = true) (hR5 : T 5 = false) (hR6 : T 6 = false) (hR7 : T 7 = false) : False := by
  apply certificateSound _ bCut0011000OK hr bCut0011000 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut0011000,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut0011010 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,true),(4,true),(5,false),(6,true),(7,false)]⟩
private theorem bCut0011010OK : certificateOK (ball 6 bCut0011010)=true := by decide
private theorem bCut0011010Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = true) (hR4 : T 4 = true) (hR5 : T 5 = false) (hR6 : T 6 = true) (hR7 : T 7 = false) : False := by
  apply certificateSound _ bCut0011010OK hr bCut0011010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut0011010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def bCut00110010 : Pat := ⟨.B,[(-2,true),(-1,false),(0,false),(1,false),(2,false),(3,true),(4,true),(5,false),(6,false),(7,true),(8,false)]⟩
private theorem bCut00110010OK : certificateOK (ball 7 bCut00110010)=true := by decide
private theorem bCut00110010Not {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) (hR3 : T 3 = true) (hR4 : T 4 = true) (hR5 : T 5 = false) (hR6 : T 6 = false) (hR7 : T 7 = true) (hR8 : T 8 = false) : False := by
  apply certificateSound _ bCut00110010OK hr bCut00110010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [bCut00110010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem bReachRight {T : Int → Bool} (hr : Reach ⟨.B,T⟩)
    (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false)
    : bAllowed T := by
  cases hR1 : T 1
  case false =>
    cases hR2 : T 2
    case false =>
      cases hR3 : T 3
      case false =>
        exact False.elim (bCut000Not hr hL2 hL1 hL0 hR1 hR2 hR3)
      case true =>
        cases hR4 : T 4
        case false =>
          exact False.elim (bCut0010Not hr hL2 hL1 hL0 hR1 hR2 hR3 hR4)
        case true =>
          cases hR5 : T 5
          case false =>
            cases hR6 : T 6
            case false =>
              cases hR7 : T 7
              case false =>
                exact False.elim (bCut0011000Not hr hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6 hR7)
              case true =>
                cases hR8 : T 8
                case false =>
                  exact False.elim (bCut00110010Not hr hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8)
                case true =>
                  simp [bAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7,hR8]
            case true =>
              cases hR7 : T 7
              case false =>
                exact False.elim (bCut0011010Not hr hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6 hR7)
              case true =>
                cases hR8 : T 8
                case false =>
                  simp [bAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7,hR8]
                case true =>
                  simp [bAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7,hR8]
          case true =>
            exact False.elim (bCut00111Not hr hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5)
    case true =>
      exact False.elim (bCut01Not hr hL2 hL1 hL0 hR1 hR2)
  case true =>
    exact False.elim (bCut1Not hr hL2 hL1 hL0 hR1)

private def esCut1 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,true)]⟩
private theorem esCut1OK : certificateOK (ball 0 esCut1)=true := by decide
private theorem esCut1Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = true) : False := by
  apply certificateSound _ esCut1OK hr esCut1 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut1,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut00 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,false)]⟩
private theorem esCut00OK : certificateOK (ball 1 esCut00)=true := by decide
private theorem esCut00Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) : False := by
  apply certificateSound _ esCut00OK hr esCut00 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut00,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut010 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,false)]⟩
private theorem esCut010OK : certificateOK (ball 2 esCut010)=true := by decide
private theorem esCut010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = false) : False := by
  apply certificateSound _ esCut010OK hr esCut010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut0111 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,true)]⟩
private theorem esCut0111OK : certificateOK (ball 11 esCut0111)=true := by decide
private theorem esCut0111Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = true) : False := by
  apply certificateSound _ esCut0111OK hr esCut0111 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut0111,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut011000 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,false),(6,false)]⟩
private theorem esCut011000OK : certificateOK (ball 11 esCut011000)=true := by decide
private theorem esCut011000Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = false) (hR6 : T 6 = false) : False := by
  apply certificateSound _ esCut011000OK hr esCut011000 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut011000,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut011010 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,true),(6,false)]⟩
private theorem esCut011010OK : certificateOK (ball 11 esCut011010)=true := by decide
private theorem esCut011010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = true) (hR6 : T 6 = false) : False := by
  apply certificateSound _ esCut011010OK hr esCut011010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut011010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def esCut0110010 : Pat := ⟨.E,[(-3,false),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,false),(6,true),(7,false)]⟩
private theorem esCut0110010OK : certificateOK (ball 11 esCut0110010)=true := by decide
private theorem esCut0110010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = false) (hR6 : T 6 = true) (hR7 : T 7 = false) : False := by
  apply certificateSound _ esCut0110010OK hr esCut0110010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [esCut0110010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem esReachRight {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL3 : T (-3) = false) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false)
    : eAllowed T := by
  cases hR1 : T 1
  case false =>
    cases hR2 : T 2
    case false =>
      exact False.elim (esCut00Not hr hL3 hL2 hL1 hL0 hR1 hR2)
    case true =>
      cases hR3 : T 3
      case false =>
        exact False.elim (esCut010Not hr hL3 hL2 hL1 hL0 hR1 hR2 hR3)
      case true =>
        cases hR4 : T 4
        case false =>
          cases hR5 : T 5
          case false =>
            cases hR6 : T 6
            case false =>
              exact False.elim (esCut011000Not hr hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6)
            case true =>
              cases hR7 : T 7
              case false =>
                exact False.elim (esCut0110010Not hr hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6 hR7)
              case true =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
          case true =>
            cases hR6 : T 6
            case false =>
              exact False.elim (esCut011010Not hr hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6)
            case true =>
              cases hR7 : T 7
              case false =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
              case true =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
        case true =>
          exact False.elim (esCut0111Not hr hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4)
  case true =>
    exact False.elim (esCut1Not hr hL3 hL2 hL1 hL0 hR1)

private def elCut1 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,true)]⟩
private theorem elCut1OK : certificateOK (ball 0 elCut1)=true := by decide
private theorem elCut1Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = true) : False := by
  apply certificateSound _ elCut1OK hr elCut1 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut1,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut00 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,false)]⟩
private theorem elCut00OK : certificateOK (ball 1 elCut00)=true := by decide
private theorem elCut00Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = false) : False := by
  apply certificateSound _ elCut00OK hr elCut00 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut00,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut010 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,false)]⟩
private theorem elCut010OK : certificateOK (ball 2 elCut010)=true := by decide
private theorem elCut010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = false) : False := by
  apply certificateSound _ elCut010OK hr elCut010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut0111 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,true)]⟩
private theorem elCut0111OK : certificateOK (ball 11 elCut0111)=true := by decide
private theorem elCut0111Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = true) : False := by
  apply certificateSound _ elCut0111OK hr elCut0111 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut0111,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut011000 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,false),(6,false)]⟩
private theorem elCut011000OK : certificateOK (ball 11 elCut011000)=true := by decide
private theorem elCut011000Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = false) (hR6 : T 6 = false) : False := by
  apply certificateSound _ elCut011000OK hr elCut011000 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut011000,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut011010 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,true),(6,false)]⟩
private theorem elCut011010OK : certificateOK (ball 11 elCut011010)=true := by decide
private theorem elCut011010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = true) (hR6 : T 6 = false) : False := by
  apply certificateSound _ elCut011010OK hr elCut011010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut011010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def elCut0110010 : Pat := ⟨.E,[(-4,true),(-3,true),(-2,true),(-1,false),(0,false),(1,false),(2,true),(3,true),(4,false),(5,false),(6,true),(7,false)]⟩
private theorem elCut0110010OK : certificateOK (ball 11 elCut0110010)=true := by decide
private theorem elCut0110010Not {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false) (hR1 : T 1 = false) (hR2 : T 2 = true) (hR3 : T 3 = true) (hR4 : T 4 = false) (hR5 : T 5 = false) (hR6 : T 6 = true) (hR7 : T 7 = false) : False := by
  apply certificateSound _ elCut0110010OK hr elCut0110010 (by simp [ball])
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [elCut0110010,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem elReachRight {T : Int → Bool} (hr : Reach ⟨.E,T⟩)
    (hL4 : T (-4) = true) (hL3 : T (-3) = true) (hL2 : T (-2) = true) (hL1 : T (-1) = false) (hL0 : T 0 = false)
    : eAllowed T := by
  cases hR1 : T 1
  case false =>
    cases hR2 : T 2
    case false =>
      exact False.elim (elCut00Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2)
    case true =>
      cases hR3 : T 3
      case false =>
        exact False.elim (elCut010Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2 hR3)
      case true =>
        cases hR4 : T 4
        case false =>
          cases hR5 : T 5
          case false =>
            cases hR6 : T 6
            case false =>
              exact False.elim (elCut011000Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6)
            case true =>
              cases hR7 : T 7
              case false =>
                exact False.elim (elCut0110010Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6 hR7)
              case true =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
          case true =>
            cases hR6 : T 6
            case false =>
              exact False.elim (elCut011010Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4 hR5 hR6)
            case true =>
              cases hR7 : T 7
              case false =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
              case true =>
                simp [eAllowed,hR1,hR2,hR3,hR4,hR5,hR6,hR7]
        case true =>
          exact False.elim (elCut0111Not hr hL4 hL3 hL2 hL1 hL0 hR1 hR2 hR3 hR4)
  case true =>
    exact False.elim (elCut1Not hr hL4 hL3 hL2 hL1 hL0 hR1)


def CoupledGate (s : Cfg) : Prop :=
  OddCPre s ∧ ((s.mode = .B ∧ bAllowed s.tape) ∨ (s.mode = .E ∧ eAllowed s.tape))

theorem rightPrefixNecessary {s : Cfg} (hr : Reach s) (h : OddCPre s) : CoupledGate s := by
  refine ⟨h,?_⟩
  rcases s with ⟨q,T⟩
  obtain ⟨hm,h0,h1,j,run,stop⟩ := h
  have two : T (-2)=true := run 1 (by decide) (by omega)
  rcases hm with B | E
  · change q = .B at B
    subst q
    exact Or.inl ⟨rfl,bReachRight hr two h1 h0⟩
  · change q = .E at E
    subst q
    refine Or.inr ⟨rfl,?_⟩
    cases j with
    | zero =>
      have three : T (-3)=false := stop
      exact esReachRight hr three two h1 h0
    | succ k =>
      have three : T (-3)=true := run 2 (by decide) (by omega)
      have four : T (-4)=true := run 3 (by decide) (by omega)
      exact elReachRight hr four three two h1 h0

theorem literal_halt_iff_reachable_coupled_gate :
    (∃ s, Reach s ∧ step s = none) ↔ ∃ s, Reach s ∧ CoupledGate s := by
  rw [literal_halt_iff_reachable_pre]
  constructor
  · rintro ⟨s,r,h⟩
    exact ⟨s,r,rightPrefixNecessary r h⟩
  · rintro ⟨s,r,h⟩
    exact ⟨s,r,h.1⟩

/-- The extra B zero and the fixed E writes are gone at the earlier C cut. -/
def cAllowed (T : Int → Bool) : Prop :=
  [T 1,T 2,T 3,T 4,T 5] ∈ [[true,false,false,true,true],
       [true,false,true,true,false],[true,false,true,true,true]]

private theorem leftAdvance {q r : Mode} {b w : Bool} {T : Int → Bool} {ps : List Bool}
    (hi : instruction q b = some (w,-1,r)) (hr : Reach ⟨q,T⟩)
    (hw : LeftPrefixOdd (readsLeft T) (b::ps)) :
    Reach ⟨r,moved (-1) w T⟩ ∧ LeftPrefixOdd (readsLeft (moved (-1) w T)) ps := by
  have hb : T 0 = b := hw.1
  constructor
  · exact .next hr (by simp [step,hb,hi])
  · have eq : readsLeft (moved (-1) w T) = fun i => readsLeft T (i+1) := by
      funext i
      unfold readsLeft moved
      have hn : -(i : Int) + (-1) ≠ 0 := by omega
      have hsum : -(i : Int) + (-1) = -((i+1 : Nat) : Int) := by omega
      rw [if_neg hn,hsum]
    rw [eq]
    exact hw.2

private theorem toPre {q : Mode} {U : Int → Bool} (mode : q = .B ∨ q = .E)
    (h : LeftPrefixOdd (readsLeft U) [false,false]) :
    OddCPre ⟨q,U⟩ := by
  obtain ⟨h0,h1,j,run,stop⟩ := h
  refine ⟨mode,h0,h1,j,?_,?_⟩
  · intro i hi hj
    have e : i-1+1+1=i+1 := by omega
    simpa [readsLeft,e] using run (i-1) (by omega)
  · simpa [readsLeft,show 2*j+1+1+1=2*j+3 by omega] using stop

theorem earlierCRightNecessary {T : Int → Bool} (h : Reach ⟨.C,T⟩)
    (left : LeftPrefixOdd (readsLeft T) [true,true,false,false] ∨
            LeftPrefixOdd (readsLeft T) [true,true,true,false,false]) :
    cAllowed T := by
  rcases left with two | three
  · obtain ⟨hd,dl⟩ := leftAdvance (q:=.C) (r:=.D) (w:=true) rfl h two
    obtain ⟨he,el⟩ := leftAdvance (q:=.D) (r:=.E) (w:=false) rfl hd dl
    obtain ⟨_,hb | he'⟩ := rightPrefixNecessary he (toPre (Or.inr rfl) el)
    · cases hb.1
    · simpa [eAllowed,cAllowed,moved] using he'.2
  · obtain ⟨hd,dl⟩ := leftAdvance (q:=.C) (r:=.D) (w:=true) rfl h three
    obtain ⟨he,el⟩ := leftAdvance (q:=.D) (r:=.E) (w:=false) rfl hd dl
    obtain ⟨hb,bl⟩ := leftAdvance (q:=.E) (r:=.B) (w:=false) rfl he el
    obtain ⟨_,hb' | he'⟩ := rightPrefixNecessary hb (toPre (Or.inl rfl) bl)
    · simpa [bAllowed,cAllowed,moved] using hb'.2
    · cases he'.1

theorem literal_halt_iff_reachable_c_with_right :
    (∃ s, Reach s ∧ step s = none) ↔
      ∃ T, Reach ⟨.C,T⟩ ∧
        (LeftPrefixOdd (readsLeft T) [true,true,false,false] ∨
         LeftPrefixOdd (readsLeft T) [true,true,true,false,false]) ∧ cAllowed T := by
  rw [literal_halt_iff_reachable_c_pair]
  constructor
  · rintro ⟨T,h,l⟩
    exact ⟨T,h,l,earlierCRightNecessary h l⟩
  · rintro ⟨T,h,l,_⟩
    exact ⟨T,h,l⟩

#print axioms literal_halt_iff_reachable_c_with_right
#print axioms rightPrefixNecessary
#print axioms literal_halt_iff_reachable_coupled_gate
end BB6.H452.GateRightPrefix
