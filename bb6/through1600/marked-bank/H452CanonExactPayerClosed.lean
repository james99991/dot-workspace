import CanonicalRenewal
import H452ReserveTransport
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def fifthExactPayerAt5008 : Nat := 3654349268449349055046874778846018026587821116726148309909432073940211186014785317839769970843680678102247390667770402426026055317042621356367081451201716806166562351955461119821629914704383269264382927176255728258488814073895682933513242644437948505862856688672625835029266669397373230796825136575425181304297474658984011135648603472282891295839079400615949944634778625835637388127659405917919748057092664627042064289602398565840213711624857115669468010796350359062446503737494111826246858444616004710715010840226362163359581143902932535396131643764698530005402678348921929433598189520956649997505924987858609101317587077612741873621564139283025269867792758089649321132454753263632510031433

theorem h452ThirdOldRailAfterSweep (fee x y z : Nat) (R : List Nat)
    (N : R≠[]) :
    (clockSweep fee (x::y::z::R))[2]? = some (z-16*fee) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons _ _ =>
    change some (z-4*(4*fee))=some (z-16*fee)
    rw [←Nat.mul_assoc]

private theorem h452PayerReserveClosed :
    h452Normalize33Reserve 1141 = 4*4^1141-4 := by
  exact Nat.eq_sub_of_add_eq (h452Normalize33ReserveClosed 1141)

theorem h452FifthExactPayerAfterCanonical :
    reserveAt ((fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1) 1143 = 251 := by
  rw [h452PayerReserveClosed]
  decide +kernel

/-- This particular old rail, unlike other inputs to the sweep, is exact.
It fails both measured output guards after relocation by two indices. -/
theorem h452FifthExactPayerAfterTransfers :
    let x := (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1
    reserveAt (x-188*4^1143) 1145=3 ∧
    reserveAt (x-220*4^1143) 1145=1 := by
  rw [h452PayerReserveClosed]
  decide +kernel

#print axioms h452ThirdOldRailAfterSweep
#print axioms h452FifthExactPayerAfterCanonical
#print axioms h452FifthExactPayerAfterTransfers
end BB6.H452
