import Thalion.AlternatingClock
import Thalion.MeasurementUnits

/-!
# Exact measurement through the existing Thalion encounter

The sender follows the existing turn `r`, starting at `(false, false)`. A
ready second Thalion receives the sender's retained bit through the existing
`couple` map. Reading both visible ports gives a quotient and remainder for
the sender's phase. No transition, access port, or native coupling rule is
added here.

For the explicit first-cycle domain `n < 4`, declaring TWO model events to be
one symbolic unit makes the receiver read `n / 2` and the sender read `n % 2`.
Those are natural-number quotient and remainder operations; the encoded
coordinate is the rational pair `(n, 2)`. This calibration is an assumption,
not a statement that a physical Planck unit contains two accessible events or
that sub-Planck distances have been observed. Without the first-cycle promise,
the same two ports recover only `n % 4`.

The final obstruction uses positive natural calibration labels supplied
externally. Its hypothesis is that those labels do not enter the transducer
readout. The unequal labels 1 and 2 then give one observation, so the physical
label cannot factor through that observation. This is an exact information
statement, not a real-number model or an empirical calibration result.
-/

namespace Thalion.PlanckTransducer

open AlternatingClock MeasurementUnits

def bitValue (b : Bool) : Nat := if b then 1 else 0

/-- Both sender initialization and the receiver's ready state are explicit. -/
def ready : Thalion.State := (false, false)

def sender (n : Nat) : Thalion.State := iter Thalion.r n ready

/-- Read the receiver first and the preserved sender second after the encounter. -/
def coupledRead (s : Thalion.State) : Nat × Nat :=
  let pair := Thalion.couple (s, ready)
  (bitValue (Thalion.visible pair.2), bitValue (Thalion.visible pair.1))

def jointRead (n : Nat) : Nat × Nat := coupledRead (sender n)

def receiverRead (n : Nat) : Nat := (jointRead n).1

def senderRead (n : Nat) : Nat := (jointRead n).2

/-- The declared XOR encounter transfers the high phase digit to the receiver. -/
theorem coupled_read_eq_receipt (s : Thalion.State) :
    coupledRead s = completeReceipt (encode s).val 2 := by
  rcases s with ⟨v, t⟩
  cases v <;> cases t <;> rfl

/-- The initial state fixes the phase origin; subsequent turns count modulo four. -/
theorem sender_phase (n : Nat) : (encode (sender n)).val = n % 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (encode (Thalion.r (sender n))).val = (n + 1) % 4
    rw [encode_turn, ih, Nat.mod_add_mod]

/-- The two actual visible ports encode the phase quotient and remainder. -/
theorem joint_read_mod_four (n : Nat) :
    jointRead n = completeReceipt (n % 4) 2 := by
  unfold jointRead
  rw [coupled_read_eq_receipt, sender_phase]

/-- Within the stated first-cycle window, phase equals elapsed event count. -/
theorem joint_read_first_cycle (n : Nat) (hn : n < 4) :
    jointRead n = completeReceipt n 2 := by
  rw [joint_read_mod_four, Nat.mod_eq_of_lt hn]

theorem receiver_quotient_first_cycle (n : Nat) (hn : n < 4) :
    receiverRead n = n / 2 :=
  congrArg Prod.fst (joint_read_first_cycle n hn)

theorem sender_remainder_first_cycle (n : Nat) (hn : n < 4) :
    senderRead n = n % 2 :=
  congrArg Prod.snd (joint_read_first_cycle n hn)

/-- Retaining both visible ports reconstructs the exact admitted numerator. -/
theorem reconstruction_first_cycle (n : Nat) (hn : n < 4) :
    2 * receiverRead n + senderRead n = n := by
  rw [receiver_quotient_first_cycle n hn, sender_remainder_first_cycle n hn]
  exact Nat.div_add_mod n 2

/-- The receiver alone is an exact whole-unit readout exactly at zero residual. -/
theorem whole_iff_no_residual (n : Nat) (hn : n < 4) :
    Whole n 2 ↔ senderRead n = 0 := by
  rw [whole_iff_zero_remainder, sender_remainder_first_cycle n hn]

/-- A proposed whole-unit count needs both the quotient and the zero remainder. -/
theorem whole_count_iff (n k : Nat) (hn : n < 4) :
    n = 2 * k ↔ receiverRead n = k ∧ senderRead n = 0 := by
  rw [receiver_quotient_first_cycle n hn, sender_remainder_first_cycle n hn]
  exact MeasurementUnits.whole_count_iff n 2 k (by decide)

theorem joint_receipt_injective_first_cycle (m n : Nat) (hm : m < 4) (hn : n < 4)
    (same : jointRead m = jointRead n) : m = n := by
  apply complete_receipt_injective m n 2
  rw [← joint_read_first_cycle m hm, ← joint_read_first_cycle n hn]
  exact same

/-- Two and three events yield the same integer-only receiver observation. -/
theorem receiver_collision : receiverRead 2 = receiverRead 3 := rfl

/-- The residual remains visible at the sender after the existing encounter. -/
theorem sender_distinguishes : senderRead 2 ≠ senderRead 3 := by decide

theorem joint_distinguishes : jointRead 2 ≠ jointRead 3 := by decide

/-- For the declared two-event unit, the colliding inputs have different status. -/
theorem two_whole_three_not : Whole 2 2 ∧ ¬ Whole 3 2 := by
  constructor
  · exact ⟨1, rfl⟩
  · exact three_halves_counterexample.2.2

/-- Even on the first-cycle domain, the receiver-only readout has no decoder. -/
theorem no_receiver_decoder :
    ¬ ∃ decode : Nat → Nat,
      ∀ n : Nat, n < 4 → decode (receiverRead n) = n := by
  rintro ⟨decode, correct⟩
  have same := congrArg decode receiver_collision
  rw [correct 2 (by decide), correct 3 (by decide)] at same
  omega

theorem sender_period_four (n : Nat) : sender (n + 4) = sender n := by
  change Thalion.r (Thalion.r (Thalion.r (Thalion.r (sender n)))) = sender n
  exact Thalion.r_four (sender n)

theorem joint_period_four (n : Nat) : jointRead (n + 4) = jointRead n :=
  congrArg coupledRead (sender_period_four n)

/-- A full endpoint receipt still cannot count unrecorded completed cycles. -/
theorem no_unbounded_joint_decoder :
    ¬ ∃ decode : Nat × Nat → Nat, ∀ n : Nat, decode (jointRead n) = n := by
  rintro ⟨decode, correct⟩
  have same := congrArg decode (joint_period_four 0)
  rw [correct 4, correct 0] at same
  omega

/-- The same encounter readout applies to any alternating transport with the
specified initial phase and a zero retained bit. This reuses `digits_run`. -/
theorem alternating_transport_agrees {α : Type _} (F : α → α) (color : α → Bool)
    (h : Alternates F color) (start : α) (initialColor : color start = false)
    (n : Nat) :
    coupledRead (digits color (iter (advance F (carry color)) n (start, false))) =
      jointRead n := by
  rw [digits_run F color h]
  simp only [digits, initialColor]
  rfl

/-- A positive integer label in an external common unit. It is not a native state. -/
abbrev PositiveCalibration := { k : Nat // 0 < k }

/-- The one-step encounter does not inspect the external calibration label. -/
def calibrationObservation (_ : PositiveCalibration) : Nat × Nat := jointRead 1

def calibratedOneStep (scale : PositiveCalibration) : Nat := scale.val

theorem calibration_collision :
    calibrationObservation ⟨1, by decide⟩ = calibrationObservation ⟨2, by decide⟩ ∧
      calibratedOneStep ⟨1, by decide⟩ ≠ calibratedOneStep ⟨2, by decide⟩ :=
  ⟨rfl, by decide⟩

/-- Equal native observations can carry unequal unrecorded physical labels. -/
theorem calibration_not_fiberConstant :
    ¬ Distinction.FiberConstant calibrationObservation calibratedOneStep := by
  intro constant
  exact calibration_collision.2
    (constant ⟨1, by decide⟩ ⟨2, by decide⟩ calibration_collision.1)

/-- No function of this observation image recovers an omitted calibration. -/
theorem calibration_not_factors :
    ¬ Distinction.FactorsThroughImage calibrationObservation calibratedOneStep := by
  rintro ⟨lift, correct⟩
  apply calibration_not_fiberConstant
  intro left right same
  have imageSame : Distinction.observeImage calibrationObservation left =
      Distinction.observeImage calibrationObservation right := Subtype.ext same
  calc
    calibratedOneStep left = lift (Distinction.observeImage calibrationObservation left) :=
      (correct left).symm
    _ = lift (Distinction.observeImage calibrationObservation right) := congrArg lift imageSame
    _ = calibratedOneStep right := correct right

end Thalion.PlanckTransducer
