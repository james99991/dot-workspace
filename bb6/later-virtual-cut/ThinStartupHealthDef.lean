import ThinStartupTailHealth
namespace BB6.H452
/-- The nonterminal word pays a geometric debit plus nine;
the terminal word is not debited and only needs odd parity. -/
def h452NormalizeTallHealth (k : Nat) : List Nat → Prop
  | [] => False
  | [w] => w%2=1
  | w::x::R => w%2=1 ∧ k+9≤w ∧ h452NormalizeTallHealth (4*k) (x::R)
end BB6.H452
