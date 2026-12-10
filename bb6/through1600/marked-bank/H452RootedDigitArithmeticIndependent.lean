import Init.Omega
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def detGap : Nat := 547593982015114007179373222912627019627846493621191960567869638709085386652551915262117919532182508052751775305867812588747402352300448129313047657431390108217661526579664563146788585705646853322965959324195185711685364088
def detDigits : List Nat := List.replicate 769 3 ++ "2133002333332310233231111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111103103011220".toList.map (fun x => x.toNat - '0'.toNat)
def detValue : List Nat → Nat
  | [] => 0
  | m::ms => m*4^ms.length+detValue ms
def detLiteral (m : Nat) : Nat := match m with | 0 => 7 | 1 => 14 | 2 => 39 | _ => 46
theorem detGapCertificate : (4:Nat)^368 < detGap ∧ detGap < (4:Nat)^369 := by decide +kernel
theorem detDigitsCertificate :
  detDigits.length=1136 ∧ detDigits.all (fun m => decide (m≤3)) = true ∧
  16*detValue detDigits + 8 + detGap = 16*4^1136 := by decide +kernel
theorem detCallsCertificate :
   (detDigits.map detLiteral).sum + detDigits.sum = 43754 := by decide +kernel
#print axioms detGapCertificate
#print axioms detDigitsCertificate
#print axioms detCallsCertificate
end BB6.H452
