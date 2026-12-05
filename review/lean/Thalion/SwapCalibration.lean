import Thalion.SwapRecovery
import Thalion.PulseReference

/-!
# Calibration for a controlled exchange of two ports

A trial returns the physical latch flags in each of two successive runs.
The second run exchanges the routes used by the first. The arrival times,
deadline and response function of each physical port are held fixed. The
unknown initial routing chooses between the planned and reversed run order.

When the initial routing is specified, the decoder restores the planned
run order and compares the two readings at each port. When the initial
routing is unknown, reversing it and exchanging the true arrival times
preserves the entire pair of receipts. The two strict signs then differ.

A calibration record depends only on the initial routing. We allow the
decoder even to know the unordered pair of arrival times and the port
response functions. For a strict pair it can recover the sign under both
orders and both initial routings exactly when a port changes its flag and
the calibration separates the two routings. The same binary calibration
works for all informative trials with a shared initial routing. It need
not encode a delay, deadline, or timestamp.
-/
namespace Thalion.SwapCalibration

open SwapWindow (Receipt Monotone receipt window)
open PulseWindow (OrderLaws sign sign_swap_ne)
open PulseCalibration (SplitCalibration)

universe u v w
variable {T : Type u} {κ : Type v}

/-- Reverse the two run records if the initial wiring is reversed.
Within each record, the positions always name the same physical ports. -/
def schedule (reversed : Bool) (r : Receipt) : Receipt :=
  if reversed then (r.2, r.1) else r

theorem schedule_twice (reversed : Bool) (r : Receipt) :
    schedule reversed (schedule reversed r) = r := by
  cases reversed <;> rfl

def decode (reversed : Bool) (r : Receipt) : Option Ordering :=
  SwapRecovery.decode (schedule reversed r)

variable [LE T] [DecidableRel (α := T) (· ≤ ·)]

def physical (reversed : Bool) (a b : T → T) (p m D : T) : Receipt :=
  schedule reversed (receipt a b p m D)

/-- Opposite true orders and opposite initial wirings produce the same
physical two-run record for arbitrary port response functions. -/
theorem wiring_collision (reversed : Bool) (a b : T → T) (p m D : T) :
    physical (!reversed) a b m p D = physical reversed a b p m D := by
  cases reversed <;> rfl

variable [LT T] [Min T] [Max T] {a b : T → T} {p m D : T}
  [OrderLaws T] [DecidableRel (α := T) (· < ·)]

/-- The decoder has no inputs for the port response functions or arrival times. -/
theorem knownRouting (ha : Monotone a) (hb : Monotone b) (reversed : Bool)
    (h : window a b p m D) :
    decode reversed (physical reversed a b p m D) = some (sign p m) := by
  rw [decode, physical, schedule_twice]
  exact SwapRecovery.decode_correct ha hb h

/-- A known plus direction in the first routing supplies one reference,
which works at every informative trial indexed by i. -/
theorem reusable {I : Type w} (ha : Monotone a) (hb : Monotone b)
    (reversed : Bool) (p m D : I → T) :
    ∃ mark : Bool, mark = PulseReference.reference reversed ∧
      ∀ i, window a b (p i) (m i) (D i) →
        decode (!mark) (physical reversed a b (p i) (m i) (D i)) =
          some (sign (p i) (m i)) := by
  refine ⟨PulseReference.reference reversed, rfl, ?_⟩
  intro i hw
  have hr : (!(PulseReference.reference reversed)) = reversed := by cases reversed <;> rfl
  rw [hr]
  exact knownRouting ha hb reversed hw

/-- One readout must work for both assignments and either initial routing. -/
def PairRecovers (a b : T → T) (p m D : T) (cal : Bool → κ) : Prop :=
  ∃ read : κ → Receipt → Ordering, ∀ r,
    read (cal r) (physical r a b p m D) = sign p m ∧
    read (cal r) (physical r a b m p D) = sign m p

def CanRecover (a b : T → T) (p m D : T) (κ : Type v) : Prop :=
  ∃ cal : Bool → κ, PairRecovers a b p m D cal

/-- A readout working on both assignments can be used to read the initial
routing from the calibration data. This uses the physical collision alone. -/
theorem calibration_required (hne : p ≠ m) (cal : Bool → κ)
    (ok : PairRecovers a b p m D cal) : SplitCalibration cal := by
  obtain ⟨read, h⟩ := ok
  let recd := physical false a b p m D
  have left : read (cal false) recd = sign p m := (h false).1
  have right : read (cal true) recd = sign m p := (h true).2
  refine ⟨(fun k => if read k recd = sign p m then false else true), ?_⟩
  intro r
  cases r
  · exact if_pos left
  · exact if_neg (fun eq => sign_swap_ne hne (eq.symm.trans right))

theorem window_required (hne : p ≠ m) (cal : Bool → κ)
    (ok : PairRecovers a b p m D cal) : window a b p m D := by
  obtain ⟨read, h⟩ := ok
  apply Decidable.byContradiction
  intro outside
  have eq : physical false a b m p D = physical false a b p m D :=
    (SwapRecovery.reversed_eq_iff a b p m D).mpr outside
  exact sign_swap_ne hne
    ((h false).1.symm.trans ((congrArg (read (cal false)) eq.symm).trans (h false).2))

theorem recovery_of_split (ha : Monotone a) (hb : Monotone b)
    (inside : window a b p m D) (cal : Bool → κ) (hs : SplitCalibration cal) :
    PairRecovers a b p m D cal := by
  obtain ⟨orient, left⟩ := hs
  have swapped := (SwapWindow.window_swap a b p m D).mp inside
  refine ⟨fun k r => (decode (orient k) r).getD .eq, ?_⟩
  intro r
  dsimp only
  rw [left, knownRouting ha hb r inside, knownRouting ha hb r swapped]
  exact ⟨rfl, rfl⟩

theorem strictPairRecovery_iff_split (ha : Monotone a) (hb : Monotone b)
    (hne : p ≠ m) (cal : Bool → κ) :
    PairRecovers a b p m D cal ↔ window a b p m D ∧ SplitCalibration cal :=
  ⟨fun h => ⟨window_required hne cal h, calibration_required hne cal h⟩,
    fun h => recovery_of_split ha hb h.1 cal h.2⟩

theorem strictPairRecovery_iff [DecidableEq κ] (ha : Monotone a) (hb : Monotone b)
    (hne : p ≠ m) (cal : Bool → κ) :
    PairRecovers a b p m D cal ↔ window a b p m D ∧ cal false ≠ cal true :=
  ⟨fun h => ⟨window_required hne cal h,
      PulseCalibration.distinguishesOfSplit cal (calibration_required hne cal h)⟩,
    fun h => recovery_of_split ha hb h.1 cal (PulseCalibration.splitOfDistinguishes cal h.2)⟩

theorem pairRecovery_iff [DecidableEq T] [DecidableEq κ]
    (ha : Monotone a) (hb : Monotone b) (p m D : T) (cal : Bool → κ) :
    PairRecovers a b p m D cal ↔ p = m ∨ (window a b p m D ∧ cal false ≠ cal true) := by
  by_cases h : p = m
  · cases h
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨fun _ _ => sign p p, fun _ => ⟨rfl,rfl⟩⟩⟩
  · refine (strictPairRecovery_iff ha hb h cal).trans ?_
    exact ⟨Or.inr, fun h' => h'.elim (fun e => (h e).elim) id⟩

/-- The extra capacity is directional calibration. This assumes that the
two latch readings per physical port are already available to the reader. -/
theorem bitBudget (ha : Monotone a) (hb : Monotone b) (hne : p ≠ m) (k : Nat) :
    CanRecover a b p m D (Fin (2^k)) ↔ window a b p m D ∧ 1 ≤ k := by
  constructor
  · rintro ⟨cal, h⟩
    obtain ⟨hw, hc⟩ := (strictPairRecovery_iff ha hb hne cal).mp h
    refine ⟨hw, ?_⟩
    cases k with
    | zero =>
      change Bool → Fin 1 at cal
      have val (x : Fin 1) : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)
      exact False.elim (hc (Fin.ext ((val (cal false)).trans (val (cal true)).symm)))
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  · rintro ⟨hw, hk⟩
    have hu : 1 < 2^k := Nat.one_lt_two_pow (fun eq => by cases eq; cases hk)
    let x : Fin (2^k) := ⟨0, Nat.lt_trans Nat.zero_lt_one hu⟩
    let y : Fin (2^k) := ⟨1, hu⟩
    let cal := fun (r : Bool) => if r then y else x
    exact ⟨cal, (strictPairRecovery_iff ha hb hne cal).mpr
      ⟨hw, fun eq => Nat.noConfusion (congrArg Fin.val eq)⟩⟩

/-- With fixed additive delays, one distinguishable wiring bit and a
deadline in the union of the two windows are jointly necessary and sufficient. -/
theorem fixedDelayBudget (dA dB p m D k : Nat) (hne : p ≠ m) :
    CanRecover (SwapWindow.lag dA) (SwapWindow.lag dB) p m D (Fin (2^k)) ↔
      window (SwapWindow.lag dA) (SwapWindow.lag dB) p m D ∧ 1 ≤ k :=
  bitBudget (SwapWindow.lag_monotone dA) (SwapWindow.lag_monotone dB) hne k

end Thalion.SwapCalibration
