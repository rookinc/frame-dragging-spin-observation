import Thalion.SwapRecovery

/-!
# Port swaps at a common deadline

The test inputs are arrival times in natural-number ticks. The ports begin
with clear flags on each run. Only the pair of terminal flag pairs enters
the decoder. The first run sends plus to A and minus to B, and the second
run crosses those assignments.

The last three collisions change one assumption at a time. In each case
the true order is constant across the two runs inside a world, while two
worlds of opposite order yield identical flags at the same deadline. They
show that the recovery guarantee is lost in the enlarged model. The
counterexamples make no assertion that every timing perturbation causes
an error.
-/
namespace Thalion.SwapExamples

open SwapWindow (Receipt receipt lag)
open SwapRecovery (decode)
open PulseWindow (sign registered)

/-- Arrivals 1 (plus) and 2 (minus), with lag 2 at A and lag 0 at B. -/
def trial (D : Nat) : Receipt := receipt (lag 2) (lag 0) 1 2 D

theorem firstDeadline :
    trial 1 = ((false, false), (false, true)) ∧
    decode (trial 1) = some (sign (1 : Nat) 2) := by decide

theorem blindDeadline :
    trial 2 = ((false, true), (false, true)) ∧ decode (trial 2) = none := by decide

theorem lastDeadline :
    trial 3 = ((true, true), (false, true)) ∧
    decode (trial 3) = some (sign (1 : Nat) 2) := by decide

/-- The successful integer deadlines form two disjoint singletons. -/
theorem onlyUsefulDeadlines (D : Nat) :
    SwapWindow.window (lag 2) (lag 0) 1 2 D ↔ D = 1 ∨ D = 3 := by
  change ((3 ≤ D ∧ D < 4) ∨ (1 ≤ D ∧ D < 2)) ↔ _
  omega

/-- Quantify over arbitrary readers of the complete four-bit receipt. -/
def NoReader (r s : Receipt) : Prop :=
  ¬ ∃ read : Receipt → Ordering, read r = .lt ∧ read s = .gt

theorem noReaderOfSame {r s : Receipt} (h : r = s) : NoReader r s := by
  rintro ⟨read, hr, hs⟩
  have eq := hr.symm.trans ((congrArg read h).trans hs)
  cases eq

theorem blindCollision :
    trial 2 = receipt (lag 2) (lag 0) 2 1 2 ∧
    NoReader (trial 2) (receipt (lag 2) (lag 0) 2 1 2) :=
  ⟨rfl, noReaderOfSame rfl⟩

/-- Two runs with explicit port delays and arrival times for each run. -/
def varied (a₁ b₁ a₂ b₂ p₁ m₁ p₂ m₂ D : Nat) : Receipt :=
  ((registered (p₁+a₁) D, registered (m₁+b₁) D),
   (registered (m₂+a₂) D, registered (p₂+b₂) D))

theorem varied_fixed (a b p m D : Nat) :
    varied a b a b p m p m D = receipt (lag a) (lag b) p m D := rfl

/-- A two-tick write lag follows the plus direction through the swap. -/
def directionDelay (p m : Nat) : Receipt := varied 2 0 0 2 p m p m 2

theorem directionDelayCollision :
    directionDelay 1 2 = ((false,true),(true,false)) ∧
    directionDelay 1 2 = directionDelay 2 1 ∧
    decode (directionDelay 1 2) = some .gt ∧
    NoReader (directionDelay 1 2) (directionDelay 2 1) :=
  ⟨rfl, rfl, by decide, noReaderOfSame rfl⟩

/-- Both ports have an extra two ticks in the first run. Their lag difference stays fixed. -/
def commonDrift (p m : Nat) : Receipt := varied (1+2) (4+2) 1 4 p m p m 3

theorem commonDriftCollision :
    commonDrift 1 2 = ((false,false),(true,false)) ∧
    commonDrift 1 2 = commonDrift 2 1 ∧
    decode (commonDrift 1 2) = some .gt ∧
    NoReader (commonDrift 1 2) (commonDrift 2 1) :=
  ⟨rfl, rfl, by decide, noReaderOfSame rfl⟩

/-- The arrivals are two ticks later in run one. Port lags remain unchanged. -/
def shifted (p m : Nat) : Receipt := varied 2 0 2 0 (p+2) (m+2) p m 3

theorem shiftedArrivalCollision :
    sign (2 : Nat) 3 = .lt ∧ sign (0 : Nat) 1 = .lt ∧
    sign (3 : Nat) 2 = .gt ∧ sign (1 : Nat) 0 = .gt ∧
    shifted 0 1 = ((false,true),(true,true)) ∧
    shifted 0 1 = shifted 1 0 ∧
    decode (shifted 0 1) = some .gt ∧
    NoReader (shifted 0 1) (shifted 1 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, noReaderOfSame rfl⟩

/-- Adding a common lag to both ports in both runs translates the deadlines. -/
theorem translatedReceipt (a b p m D c : Nat) :
    receipt (lag (a+c)) (lag (b+c)) p m (D+c) = receipt (lag a) (lag b) p m D := by
  simp [receipt, lag, registered, ← Nat.add_assoc]

/-- In a discrete model with known lag values the common profile can isolate a tie.
The strict-order decoder abstains, while the complete fixed-apparatus fibre is a singleton. -/
theorem isolatedTie (p m : Nat) :
    receipt (lag 1) (lag 0) p m 1 = ((false,true),(false,true)) ↔ p = 1 ∧ m = 1 := by
  simp [receipt, lag, registered]
  omega

end Thalion.SwapExamples
