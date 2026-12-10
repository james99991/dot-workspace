import H452CanonJoinBudget
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Lblock (d : Nat) (V : SL) : SL := (.Z,1,[])::(.W,2*d+1,[])::V

theorem entryEvalChunk (e : Nat → Nat) (ws : List Nat) (T : SL) :
    evalL e (ws.foldr Lblock T) = canonicalLeftWords ws (evalL e T) := by
  induction ws with
  | nil => rfl
  | cons d ws ih =>
    change (.Z,1)::(.W,2*d+1)::evalL e (ws.foldr Lblock T) =
      (.Z,1)::(.W,2*d+1)::canonicalLeftWords ws (evalL e T)
    rw [ih]

theorem entryAppendChunk (ws : List Nat) (T K : SL) :
    ws.foldr Lblock T ++ K = ws.foldr Lblock (T++K) := by
  induction ws with
  | nil => rfl
  | cons d ws ih =>
    change (.Z,1,[])::(.W,2*d+1,[])::(ws.foldr Lblock T++K) =
      (.Z,1,[])::(.W,2*d+1,[])::ws.foldr Lblock (T++K)
    rw [ih]


end BB6.H452.Symbolic.CanonJoin
