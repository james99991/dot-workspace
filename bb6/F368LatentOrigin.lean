import F368PhaseOrigin

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace BB6.F368.LatentOrigin
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q)
open BB6.F368.TailPhase (qpPower alternatingAdd)
open BB6.F368.DigitGrammar (thinA)
open BB6.F368.PhaseOrigin (witnessR witnessSpawn fixed commonLedger d0Triples)
open BB6.F368.RightLanguage (Lang acceptedTokenWord Tokens)

private theorem zPush : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

/-- In this prepared family the entire old left reappears unchanged
at the thin A1 leader. This provenance alone is not a safety guard. -/
theorem witnessThin (L : Side) :
    zrun 75 (a false L witnessR) =
      some (a true (push true (alternating 3 L)) (thinA (alternating 2 zeroSide))) := by
  rw [show 75=31+44 by rfl,zrunAdd,witnessSpawn,Option.bind_some]
  have E : zrun 44 (a false (push true (alternating 3 L))
      (P (qpPower 1 (pre [false,false,false,false,false,false] zeroSide)))) =
      some (a true (push true (alternating 3 L))
        (thinA (alternating 2 (pre [false,false,false,false,false] zeroSide)))) := rfl
  have Z5 : pre [false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false (zeroSide)))))=zeroSide
    simp only [zPush]
  have Z6 : pre [false,false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false (push false (zeroSide))))))=zeroSide
    simp only [zPush]
  simpa only [Z5,Z6] using E

theorem emitLatent (R : Side) :
    zrun 6 (d0 (alternating 1 zeroSide) R) =
      some (a false zeroSide (P (P R))) := rfl

/-- At every third length in this source family, the virtual 1 of
the new thin scan leaves a lone 1 followed by two padding zeros.
Those zeros create the extra internal P, even with no old ones. -/
theorem latentEveryThird (j : Nat) :
    zrun (98+8*j) (a false (alternating (3*j) zeroSide) witnessR) =
      some (a false zeroSide (P (P (qpPower (j+1) fixed)))) := by
  rw [show 98+8*j=(84+8*(j+1))+6 by omega,zrunAdd,zrunAdd,commonLedger,Option.bind_some,
    show 3*j+4=3*(j+1)+1 by omega,alternatingAdd,d0Triples,Option.bind_some,emitLatent]

def fatalR : Side := pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true] zeroSide
def parentR : Side := pre [true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true] zeroSide

def fatal (U : Side) : Zip := a false U fatalR
def terminal (U : Side) : Zip := d1 (pre [false,true,false,true] U) (P (Q (qpPower 7 zeroSide)))

/-- The witness can start with an empty left and no internal P, and
even has the stronger P K right prefix. Right-9 is not enough. -/
theorem fatalRight : Lang fatalR := by
  refine ⟨[true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true],rfl,?_⟩
  exact Or.inl rfl

-- The left tail is a variable at every checkpoint. The right
-- encodes a fixed window plus explicit blanks to its far boundary.
private def cut0 (U : Side) : Zip := ⟨.a, false, pre [] U, (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false] zeroSide)⟩
private def cut16 (U : Side) : Zip := ⟨.a, true, pre [false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false] zeroSide)⟩
private def cut32 (U : Side) : Zip := ⟨.a, false, pre [false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false] zeroSide)⟩
private def cut48 (U : Side) : Zip := ⟨.a, false, pre [false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,false,false,false,false,false] zeroSide)⟩
private def cut64 (U : Side) : Zip := ⟨.f, false, pre [false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [false,true,false,true,true,true,false,true,false,false,false,false,false] zeroSide)⟩
private def cut65 (U : Side) : Zip := ⟨.a, false, pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,false,true,true,true,false,true,false,false,false,false,false] zeroSide)⟩
private def cut80 (U : Side) : Zip := ⟨.e, false, pre [true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,false,false,false] zeroSide)⟩
private def cut96 (U : Side) : Zip := ⟨.f, false, pre [true,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [false,true,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut109 (U : Side) : Zip := ⟨.a, true, pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut112 (U : Side) : Zip := ⟨.b, true, pre [true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut128 (U : Side) : Zip := ⟨.d, false, pre [false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut142 (U : Side) : Zip := ⟨.a, true, pre [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut144 (U : Side) : Zip := ⟨.a, false, pre [false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut160 (U : Side) : Zip := ⟨.d, false, pre [false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut176 (U : Side) : Zip := ⟨.e, false, pre [false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut192 (U : Side) : Zip := ⟨.a, false, pre [false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U, (pre [true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut208 (U : Side) : Zip := ⟨.e, true, pre [false,true,false,false,false,true,false,true,false,true] U, (pre [true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut224 (U : Side) : Zip := ⟨.b, true, pre [true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut240 (U : Side) : Zip := ⟨.b, true, pre [true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut256 (U : Side) : Zip := ⟨.e, false, pre [true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut272 (U : Side) : Zip := ⟨.f, false, pre [true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut288 (U : Side) : Zip := ⟨.b, true, pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut304 (U : Side) : Zip := ⟨.b, false, pre [true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut320 (U : Side) : Zip := ⟨.a, false, pre [false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut336 (U : Side) : Zip := ⟨.a, true, pre [false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)⟩
private def cut352 (U : Side) : Zip := ⟨.a, false, pre [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,false,false,false,false] zeroSide)⟩
private def cut368 (U : Side) : Zip := ⟨.f, true, pre [false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private def cut384 (U : Side) : Zip := ⟨.d, false, pre [false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private def cut400 (U : Side) : Zip := ⟨.a, false, pre [false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private def cut416 (U : Side) : Zip := ⟨.c, false, pre [false,false,false,false,true,false,true,false,true,true,false,true,false,true] U, (pre [true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private def cut432 (U : Side) : Zip := ⟨.e, true, pre [false,true,true,false,true,false,true,true,false,true,false,true] U, (pre [true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private def cut444 (U : Side) : Zip := ⟨.d, true, pre [false,true,false,true] U, (pre [true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)⟩
private theorem link16 (U : Side) : zrun 16 (cut0 U)=some (cut16 U) := rfl
private theorem reach16 (U : Side) : zrun 16 (cut0 U)=some (cut16 U) := by
  exact link16 U
private theorem link32 (U : Side) : zrun 16 (cut16 U)=some (cut32 U) := rfl
private theorem reach32 (U : Side) : zrun 32 (cut0 U)=some (cut32 U) := by
  rw [show 32=16+16 by rfl,zrunAdd,reach16,Option.bind_some]
  exact link32 U
private theorem link48 (U : Side) : zrun 16 (cut32 U)=some (cut48 U) := rfl
private theorem reach48 (U : Side) : zrun 48 (cut0 U)=some (cut48 U) := by
  rw [show 48=32+16 by rfl,zrunAdd,reach32,Option.bind_some]
  exact link48 U
private theorem link64 (U : Side) : zrun 16 (cut48 U)=some (cut64 U) := rfl
private theorem reach64 (U : Side) : zrun 64 (cut0 U)=some (cut64 U) := by
  rw [show 64=48+16 by rfl,zrunAdd,reach48,Option.bind_some]
  exact link64 U
private theorem link65 (U : Side) : zrun 1 (cut64 U)=some (cut65 U) := rfl
private theorem reach65 (U : Side) : zrun 65 (cut0 U)=some (cut65 U) := by
  rw [show 65=64+1 by rfl,zrunAdd,reach64,Option.bind_some]
  exact link65 U
private theorem link80 (U : Side) : zrun 15 (cut65 U)=some (cut80 U) := rfl
private theorem reach80 (U : Side) : zrun 80 (cut0 U)=some (cut80 U) := by
  rw [show 80=65+15 by rfl,zrunAdd,reach65,Option.bind_some]
  exact link80 U
private theorem link96 (U : Side) : zrun 16 (cut80 U)=some (cut96 U) := rfl
private theorem reach96 (U : Side) : zrun 96 (cut0 U)=some (cut96 U) := by
  rw [show 96=80+16 by rfl,zrunAdd,reach80,Option.bind_some]
  exact link96 U
private theorem link109 (U : Side) : zrun 13 (cut96 U)=some (cut109 U) := rfl
private theorem reach109 (U : Side) : zrun 109 (cut0 U)=some (cut109 U) := by
  rw [show 109=96+13 by rfl,zrunAdd,reach96,Option.bind_some]
  exact link109 U
private theorem link112 (U : Side) : zrun 3 (cut109 U)=some (cut112 U) := rfl
private theorem reach112 (U : Side) : zrun 112 (cut0 U)=some (cut112 U) := by
  rw [show 112=109+3 by rfl,zrunAdd,reach109,Option.bind_some]
  exact link112 U
private theorem link128 (U : Side) : zrun 16 (cut112 U)=some (cut128 U) := rfl
private theorem reach128 (U : Side) : zrun 128 (cut0 U)=some (cut128 U) := by
  rw [show 128=112+16 by rfl,zrunAdd,reach112,Option.bind_some]
  exact link128 U
private theorem link142 (U : Side) : zrun 14 (cut128 U)=some (cut142 U) := rfl
private theorem reach142 (U : Side) : zrun 142 (cut0 U)=some (cut142 U) := by
  rw [show 142=128+14 by rfl,zrunAdd,reach128,Option.bind_some]
  exact link142 U
private theorem link144 (U : Side) : zrun 2 (cut142 U)=some (cut144 U) := rfl
private theorem reach144 (U : Side) : zrun 144 (cut0 U)=some (cut144 U) := by
  rw [show 144=142+2 by rfl,zrunAdd,reach142,Option.bind_some]
  exact link144 U
private theorem link160 (U : Side) : zrun 16 (cut144 U)=some (cut160 U) := rfl
private theorem reach160 (U : Side) : zrun 160 (cut0 U)=some (cut160 U) := by
  rw [show 160=144+16 by rfl,zrunAdd,reach144,Option.bind_some]
  exact link160 U
private theorem link176 (U : Side) : zrun 16 (cut160 U)=some (cut176 U) := rfl
private theorem reach176 (U : Side) : zrun 176 (cut0 U)=some (cut176 U) := by
  rw [show 176=160+16 by rfl,zrunAdd,reach160,Option.bind_some]
  exact link176 U
private theorem link192 (U : Side) : zrun 16 (cut176 U)=some (cut192 U) := rfl
private theorem reach192 (U : Side) : zrun 192 (cut0 U)=some (cut192 U) := by
  rw [show 192=176+16 by rfl,zrunAdd,reach176,Option.bind_some]
  exact link192 U
private theorem link208 (U : Side) : zrun 16 (cut192 U)=some (cut208 U) := rfl
private theorem reach208 (U : Side) : zrun 208 (cut0 U)=some (cut208 U) := by
  rw [show 208=192+16 by rfl,zrunAdd,reach192,Option.bind_some]
  exact link208 U
private theorem link224 (U : Side) : zrun 16 (cut208 U)=some (cut224 U) := rfl
private theorem reach224 (U : Side) : zrun 224 (cut0 U)=some (cut224 U) := by
  rw [show 224=208+16 by rfl,zrunAdd,reach208,Option.bind_some]
  exact link224 U
private theorem link240 (U : Side) : zrun 16 (cut224 U)=some (cut240 U) := rfl
private theorem reach240 (U : Side) : zrun 240 (cut0 U)=some (cut240 U) := by
  rw [show 240=224+16 by rfl,zrunAdd,reach224,Option.bind_some]
  exact link240 U
private theorem link256 (U : Side) : zrun 16 (cut240 U)=some (cut256 U) := rfl
private theorem reach256 (U : Side) : zrun 256 (cut0 U)=some (cut256 U) := by
  rw [show 256=240+16 by rfl,zrunAdd,reach240,Option.bind_some]
  exact link256 U
private theorem link272 (U : Side) : zrun 16 (cut256 U)=some (cut272 U) := rfl
private theorem reach272 (U : Side) : zrun 272 (cut0 U)=some (cut272 U) := by
  rw [show 272=256+16 by rfl,zrunAdd,reach256,Option.bind_some]
  exact link272 U
private theorem link288 (U : Side) : zrun 16 (cut272 U)=some (cut288 U) := rfl
private theorem reach288 (U : Side) : zrun 288 (cut0 U)=some (cut288 U) := by
  rw [show 288=272+16 by rfl,zrunAdd,reach272,Option.bind_some]
  exact link288 U
private theorem link304 (U : Side) : zrun 16 (cut288 U)=some (cut304 U) := rfl
private theorem reach304 (U : Side) : zrun 304 (cut0 U)=some (cut304 U) := by
  rw [show 304=288+16 by rfl,zrunAdd,reach288,Option.bind_some]
  exact link304 U
private theorem link320 (U : Side) : zrun 16 (cut304 U)=some (cut320 U) := rfl
private theorem reach320 (U : Side) : zrun 320 (cut0 U)=some (cut320 U) := by
  rw [show 320=304+16 by rfl,zrunAdd,reach304,Option.bind_some]
  exact link320 U
private theorem link336 (U : Side) : zrun 16 (cut320 U)=some (cut336 U) := rfl
private theorem reach336 (U : Side) : zrun 336 (cut0 U)=some (cut336 U) := by
  rw [show 336=320+16 by rfl,zrunAdd,reach320,Option.bind_some]
  exact link336 U
private theorem link352 (U : Side) : zrun 16 (cut336 U)=some (cut352 U) := rfl
private theorem reach352 (U : Side) : zrun 352 (cut0 U)=some (cut352 U) := by
  rw [show 352=336+16 by rfl,zrunAdd,reach336,Option.bind_some]
  exact link352 U
private theorem link368 (U : Side) : zrun 16 (cut352 U)=some (cut368 U) := rfl
private theorem reach368 (U : Side) : zrun 368 (cut0 U)=some (cut368 U) := by
  rw [show 368=352+16 by rfl,zrunAdd,reach352,Option.bind_some]
  exact link368 U
private theorem link384 (U : Side) : zrun 16 (cut368 U)=some (cut384 U) := rfl
private theorem reach384 (U : Side) : zrun 384 (cut0 U)=some (cut384 U) := by
  rw [show 384=368+16 by rfl,zrunAdd,reach368,Option.bind_some]
  exact link384 U
private theorem link400 (U : Side) : zrun 16 (cut384 U)=some (cut400 U) := rfl
private theorem reach400 (U : Side) : zrun 400 (cut0 U)=some (cut400 U) := by
  rw [show 400=384+16 by rfl,zrunAdd,reach384,Option.bind_some]
  exact link400 U
private theorem link416 (U : Side) : zrun 16 (cut400 U)=some (cut416 U) := rfl
private theorem reach416 (U : Side) : zrun 416 (cut0 U)=some (cut416 U) := by
  rw [show 416=400+16 by rfl,zrunAdd,reach400,Option.bind_some]
  exact link416 U
private theorem link432 (U : Side) : zrun 16 (cut416 U)=some (cut432 U) := rfl
private theorem reach432 (U : Side) : zrun 432 (cut0 U)=some (cut432 U) := by
  rw [show 432=416+16 by rfl,zrunAdd,reach416,Option.bind_some]
  exact link432 U
private theorem link444 (U : Side) : zrun 12 (cut432 U)=some (cut444 U) := rfl
private theorem reach444 (U : Side) : zrun 444 (cut0 U)=some (cut444 U) := by
  rw [show 444=432+12 by rfl,zrunAdd,reach432,Option.bind_some]
  exact link444 U

private theorem startEq (U : Side) : cut0 U=fatal U := by
  have E : (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false] zeroSide)=pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true] (pre [false,false,false,false,false,false] zeroSide) := rfl
  have Z : pre [false,false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false (push false (zeroSide))))))=zeroSide
    simp only [zPush]
  rw [Z] at E
  unfold cut0
  rw [E]
  rfl


private theorem seamEq (U : Side) : cut65 U=a false (pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (P (qpPower 1 zeroSide)) := by
  have E : (pre [true,false,true,false,true,true,true,false,true,false,false,false,false,false] zeroSide)=pre [true,false,true,false,true,true,true,false,true] (pre [false,false,false,false,false] zeroSide) := rfl
  have Z : pre [false,false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (push false (zeroSide)))))=zeroSide
    simp only [zPush]
  rw [Z] at E
  unfold cut65
  rw [E]
  rfl

theorem fatalSeam (U : Side) : zrun 65 (fatal U) = some (a false (pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (P (qpPower 1 zeroSide))) := by
  simpa only [startEq,seamEq] using reach65 U

private theorem leadEq (U : Side) : cut109 U=a true (pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (thinA (alternating 2 zeroSide)) := by
  have E : (pre [true,false,true,true,false,true,false,true,false,true,false,false,false,false] zeroSide)=pre [true,false,true,true,false,true,false,true,false,true] (pre [false,false,false,false] zeroSide) := rfl
  have Z : pre [false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (zeroSide))))=zeroSide
    simp only [zPush]
  rw [Z] at E
  unfold cut109
  rw [E]
  rfl

theorem fatalLead (U : Side) : zrun 109 (fatal U) = some (a true (pre [true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (thinA (alternating 2 zeroSide))) := by
  simpa only [startEq,leadEq] using reach109 U

private theorem latentEq (U : Side) : cut142 U=a true (pre [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (P (P (qpPower 2 (P (alternating 3 zeroSide))))) := by
  have E : (pre [true,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false] zeroSide)=pre [true,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (pre [false,false,false,false] zeroSide) := rfl
  have Z : pre [false,false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (push false (zeroSide))))=zeroSide
    simp only [zPush]
  rw [Z] at E
  unfold cut142
  rw [E]
  rfl

theorem fatalIntroducesLatent (U : Side) : zrun 142 (fatal U) = some (a true (pre [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] U) (P (P (qpPower 2 (P (alternating 3 zeroSide)))))) := by
  simpa only [startEq,latentEq] using reach142 U

private theorem endEq (U : Side) : cut444 U=terminal U := by
  have E : (pre [true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false] zeroSide)=pre [true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (pre [false,false,false] zeroSide) := rfl
  have Z : pre [false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false (zeroSide)))=zeroSide
    simp only [zPush]
  rw [Z] at E
  unfold cut444
  rw [E]
  rfl

theorem fatalEnd (U : Side) : zrun 444 (fatal U) = some (terminal U) := by
  simpa only [startEq,endEq] using reach444 U

theorem fatalFirstUndefined (U : Side) :
    zrun 444 (fatal U)=some (terminal U) ∧ zrun 445 (fatal U)=none := by
  refine ⟨fatalEnd U,?_⟩
  rw [show 445=444+1 by rfl,zrunAdd,fatalEnd,Option.bind_some]
  rfl

theorem fatalParent : zrun 19 (a false zeroSide parentR)=some (fatal zeroSide) := rfl

#print axioms witnessThin
#print axioms latentEveryThird
#print axioms fatalRight
#print axioms fatalIntroducesLatent
#print axioms fatalFirstUndefined
#print axioms fatalParent
end BB6.F368.LatentOrigin
