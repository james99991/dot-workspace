"""Generate a small kernel compiler regression at the actual nominal paid-F/failed-B boundary."""
from pathlib import Path
import json,sys
d=json.load(open(sys.argv[1]))
s=list(map(int,d['storedWidths']))
n=int(sys.argv[2])
assert 0<n<=64
w=[v+(1 if i+1==len(s) else -1)*3336*4**i for i,v in enumerate(s)]
assert all(v>=1 and v%2==1 for v in w)
print("""import H452TallCut
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
""")
print(f"def nominalTallStart : TallCutEntry := ⟨0,0,{w[0]},["+",".join(map(str,w[1:]))+"],[]⟩")
print(f"""def nominalTallNext : TallCutEntry := (h452TallFourthRun {n} nominalTallStart).getD nominalTallStart

private theorem nominalTallSome : (h452TallFourthRun {n} nominalTallStart).isSome=true := by
  decide +kernel

theorem nominalTallCert : h452TallFourthRun {n} nominalTallStart=some nominalTallNext := by
  unfold nominalTallNext
  generalize he : h452TallFourthRun {n} nominalTallStart = t
  cases t with
  | none => have C := nominalTallSome; rw [he] at C; cases C
  | some x => rfl

theorem h452NominalTallCutProbe (t : Nat) (T : List (TokL × Nat))
    (H : MacroAt (nominalTallStart.frame t T).time (nominalTallStart.frame t T).config) :
    MacroAt (nominalTallNext.frame t T).time (nominalTallNext.frame t T).config :=
  h452TallFourthRun_sound {n} _ _ (h452TallFourthRun_frame {n} _ _ t T nominalTallCert) H

#print axioms nominalTallCert
#print axioms h452NominalTallCutProbe
end BB6.H452""")
