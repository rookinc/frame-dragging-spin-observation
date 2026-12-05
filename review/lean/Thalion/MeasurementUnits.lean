import Std

/-!
# Units, whole counts, and retained remainders

This module uses an exact encoding of nonnegative rational coordinates in a
chosen symbolic length unit. The pair `(p, q)`, with the explicit provision
`0 < q`, denotes the coordinate p/q. It is an encoding by two natural numbers,
not a real field and not an assertion that physical lengths are rational.

In particular, Lean's natural-number expression `p / q` below is the *floor
readout* of that coordinate; it must not be confused with the encoded rational
value. `Whole p q` says exactly when the encoding represents a whole number of
the chosen units. The numerator/denominator pair need not be reduced.

Theorems establish the counting provision, its invariance under common positive
rescaling of the encoding, and the information lost by keeping only the floor
readout. They neither identify the symbolic unit with a physical Planck length
nor derive a minimum length, physical quantization, or an instrument's accuracy.
All arithmetic is on `Nat`; no floating-point operation is used.
-/

namespace Thalion.MeasurementUnits

/-- The encoded coordinate p/q is a whole number exactly when p = q*n.
Rational-coordinate interpretation requires the separate premise `0 < q`. -/
def Whole (p q : Nat) : Prop := ∃ n : Nat, p = q * n

/-- A floor-only readout. For q > 0 this reports completed units. -/
def quotientReceipt (p q : Nat) : Nat := p / q

/-- At a fixed known denominator, retain both completed units and remainder. -/
def completeReceipt (p q : Nat) : Nat × Nat := (p / q, p % q)

/-- Whole-number representability is precisely divisibility. -/
theorem whole_iff_dvd (p q : Nat) : Whole p q ↔ q ∣ p := Iff.rfl

/-- A zero remainder is necessary and sufficient for a whole-number value. -/
theorem whole_iff_zero_remainder (p q : Nat) :
    Whole p q ↔ p % q = 0 := Nat.dvd_iff_mod_eq_zero

/-- The floor readout is exact precisely on whole-number coordinates. -/
theorem whole_iff_readout_exact (p q : Nat) :
    Whole p q ↔ q * quotientReceipt p q = p := by
  constructor
  · intro h
    exact Nat.mul_div_cancel' h
  · intro h
    exact ⟨quotientReceipt p q, h.symm⟩

/-- A proposed whole count is correct exactly when the quotient agrees and the
remainder vanishes. Positivity rules out a zero-denominator encoding. -/
theorem whole_count_iff (p q n : Nat) (hq : 0 < q) :
    p = q * n ↔ quotientReceipt p q = n ∧ p % q = 0 := by
  constructor
  · intro h
    constructor
    · exact Nat.div_eq_of_eq_mul_right hq h
    · exact (whole_iff_zero_remainder p q).mp ⟨n, h⟩
  · intro h
    have hexact := (whole_iff_readout_exact p q).mp
      ((whole_iff_zero_remainder p q).mpr h.2)
    rw [h.1] at hexact
    exact hexact.symm

/-- A positive denominator makes the whole count unique. -/
theorem whole_count_unique (p q m n : Nat) (hq : 0 < q)
    (hm : p = q * m) (hn : p = q * n) : m = n :=
  Nat.mul_left_cancel hq (hm.symm.trans hn)

/-- Every whole coordinate has one uniquely specified whole count. -/
theorem whole_iff_unique_count (p q : Nat) (hq : 0 < q) :
    Whole p q ↔
      ∃ n : Nat, p = q * n ∧ ∀ m : Nat, p = q * m → m = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn, fun m hm => whole_count_unique p q m n hq hm hn⟩
  · intro h
    obtain ⟨n, hn, _⟩ := h
    exact ⟨n, hn⟩

/-- Multiplying numerator and denominator by a positive common factor preserves
whole-number status. This changes the encoding, not the encoded coordinate. -/
theorem rescale_preserves_whole (p q s : Nat) (hs : 0 < s) :
    Whole (s * p) (s * q) ↔ Whole p q := by
  constructor
  · intro h
    exact Nat.dvd_of_mul_dvd_mul_left hs h
  · intro h
    exact Nat.mul_dvd_mul_left s h

/-- The floor readout is also unchanged under positive common rescaling. -/
theorem rescale_preserves_quotient (p q s : Nat) (hs : 0 < s) :
    quotientReceipt (s * p) (s * q) = quotientReceipt p q :=
  Nat.mul_div_mul_left p q hs

/-- The retained numerator remainder changes by the same common scale factor. -/
theorem rescale_remainder (p q s : Nat) :
    (s * p) % (s * q) = s * (p % q) := Nat.mul_mod_mul_left s p q

/-- Encoding n equal units always supplies a whole-number coordinate. -/
theorem count_is_whole (q n : Nat) : Whole (q * n) q := ⟨n, rfl⟩

/-- At a positive denominator, the encoded count normalizes exactly. -/
theorem count_normalizes (q n : Nat) (hq : 0 < q) :
    quotientReceipt (q * n) q = n := Nat.mul_div_cancel_left n hq

/-- Concatenating equal-unit counts adds their exact encoded lengths. -/
theorem counts_add (q m n : Nat) :
    q * (m + n) = q * m + q * n := Nat.mul_add q m n

/-- Positive common calibration preserves comparison between counts. -/
theorem counts_preserve_order (q m n : Nat) (hq : 0 < q) :
    q * m ≤ q * n ↔ m ≤ n :=
  ⟨fun h => Nat.le_of_mul_le_mul_left h hq, Nat.mul_le_mul_left q⟩

/-- Adding two whole-number coordinates at a common denominator stays whole. -/
theorem whole_add (p r q : Nat) (hp : Whole p q) (hr : Whole r q) :
    Whole (p + r) q := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hr
  exact ⟨m + n, by rw [hm, hn, Nat.mul_add]⟩

/-- The exact coordinate 3/2 is at least one unit but is not a whole number. -/
theorem three_halves_counterexample :
    0 < (2 : Nat) ∧ 2 ≤ (3 : Nat) ∧ ¬ Whole 3 2 := by
  constructor
  · decide
  constructor
  · decide
  · rw [whole_iff_zero_remainder]
    decide

/-- A positive denominator and a one-unit lower bound do not imply integrality. -/
theorem lower_bound_does_not_force_whole :
    ¬ ∀ p q : Nat, 0 < q → q ≤ p → Whole p q := by
  intro h
  exact three_halves_counterexample.2.2
    (h 3 2 three_halves_counterexample.1 three_halves_counterexample.2.1)

/-- For any denominator above one, the values 1 and 1 + 1/q have the same
floor-only receipt. The numerator difference is retained by neither receipt. -/
theorem quotient_collision (q : Nat) (hq : 1 < q) :
    quotientReceipt q q = quotientReceipt (q + 1) q := by
  have hpos : 0 < q := by omega
  unfold quotientReceipt
  rw [Nat.div_self hpos, Nat.add_div_left 1 hpos, Nat.div_eq_of_lt hq]

/-- The colliding numerator encodings are distinct at their common denominator. -/
theorem quotient_collision_distinct (q : Nat) : q ≠ q + 1 := by omega

/-- No decoder of the floor receipt alone can recover every numerator at a
fixed denominator above one. No computability restriction is needed. -/
theorem no_decoder_from_quotient (q : Nat) (hq : 1 < q) :
    ¬ ∃ decode : Nat → Nat, ∀ p : Nat, decode (quotientReceipt p q) = p := by
  intro h
  obtain ⟨decode, ok⟩ := h
  have same := congrArg decode (quotient_collision q hq)
  rw [ok q, ok (q + 1)] at same
  exact quotient_collision_distinct q same

/-- Quotient and remainder together reconstruct the encoded numerator. -/
theorem complete_reconstruction (p q : Nat) :
    q * (completeReceipt p q).1 + (completeReceipt p q).2 = p :=
  Nat.div_add_mod p q

/-- The complete receipt is injective in the numerator at a fixed denominator. -/
theorem complete_receipt_injective (p r q : Nat)
    (h : completeReceipt p q = completeReceipt r q) : p = r := by
  calc
    p = q * (completeReceipt p q).1 + (completeReceipt p q).2 :=
      (complete_reconstruction p q).symm
    _ = q * (completeReceipt r q).1 + (completeReceipt r q).2 := by rw [h]
    _ = r := complete_reconstruction r q

/-- For an admitted rational encoding, the retained remainder lies below the
known denominator. This identifies the finite residual information. -/
theorem complete_remainder_bound (p q : Nat) (hq : 0 < q) :
    (completeReceipt p q).2 < q := Nat.mod_lt p hq

end Thalion.MeasurementUnits
