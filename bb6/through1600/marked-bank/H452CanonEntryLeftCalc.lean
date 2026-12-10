import H452CanonEntryFold
import H452CanonJoinEntryConcrete
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem leftHeadClosed :
    evalL (fun _ => 0) headLeft = (h452Normalize33Frame fifthCanonicalBase [] []).L := by
  decide +kernel

private theorem leftHead (e : Nat → Nat) :
    evalL e headLeft = (h452Normalize33Frame (RX e) [] []).L :=
  (show evalL e headLeft = evalL (fun _ => 0) headLeft from rfl).trans leftHeadClosed

private theorem leftExact (e : Nat → Nat) (U V : List Nat) :
    evalL e headLeft ++ canonicalLeftWords U (canonicalLeftWords V [(.O,1)]) =
      (h452Normalize33Frame (RX e) (U++V) [(.O,1)]).L := by
  refine (congrArg (fun p => p ++ canonicalLeftWords U (canonicalLeftWords V [(.O,1)]))
    (leftHead e)).trans ?_
  have appendFold :
      canonicalLeftWords U (canonicalLeftWords V [(.O,1)]) =
        canonicalLeftWords (U++V) [(.O,1)] := by
    simp only [canonicalLeftWords,List.foldr_append]
  exact congrArg (fun s => (h452Normalize33Frame (RX e) [] []).L ++ s) appendFold

private theorem leftSplice (e : Nat → Nat) (U : List Nat) (T K : SL) :
    evalL e ((headLeft ++ U.foldr Lblock T) ++ K) =
      evalL e headLeft ++ canonicalLeftWords U (evalL e (T++K)) := by
  rw [List.append_assoc,entryAppendChunk]
  have V (X Y : SL) : evalL e (X++Y)=evalL e X++evalL e Y := by simp [evalL,List.map_append]
  rw [V,entryEvalChunk]

theorem entryL (e : Nat → Nat) :
    evalL e (ContextPart5008Done.L++deepC) = (h452Normalize33Frame (RX e) (WX e) [(.O,1)]).L := by
  let T : SL := [(.Z,1,[])]
  let V := deepR.map (canonicalRail e)++[0]
  have C : ContextPart5008Done.L = headLeft ++ first11.foldr Lblock T := entryConcreteLeft
  have E : evalL e (T++deepC) = canonicalLeftWords V [(.O,1)] :=
    canonicalTailRead e deepR deepOdd
  have J : first11++V=WX e := (List.append_assoc ..).symm
  calc
    _ = evalL e ((headLeft++first11.foldr Lblock T)++deepC) :=
      congrArg (fun u => evalL e (u++deepC)) C
    _ = evalL e headLeft ++ canonicalLeftWords first11 (evalL e (T++deepC)) :=
      leftSplice e first11 T deepC
    _ = evalL e headLeft ++ canonicalLeftWords first11 (canonicalLeftWords V [(.O,1)]) :=
      congrArg (fun u => evalL e headLeft ++ canonicalLeftWords first11 u) E
    _ = (h452Normalize33Frame (RX e) (first11++V) [(.O,1)]).L :=
      leftExact e first11 V
    _ = _ := congrArg (fun u => (h452Normalize33Frame (RX e) u [(.O,1)]).L) J

#print axioms entryL
end BB6.H452.Symbolic.CanonJoin
