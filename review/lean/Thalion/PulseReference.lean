import Thalion.PulseCalibration

/-!
# One directional reference shared by a fixed detector

The setup records the port reached by a known plus direction. The experiment
then runs with unchanged wiring. Only the final port is read during a trial.
A known plus reference could be supplied by the wiring specification itself.
This module proves what comparison of port identities reveals and why an
unobserved change of wiring can defeat an old reference.
-/
namespace Thalion.PulseReference

open PulseCalibration

/-- True means the first physical port fired in a trial with exactly one hit.
The input plus says the active pulse has the named plus direction. -/
def port (swap plus : Bool) := (permute swap (plus, !plus)).1

def reference (swap : Bool) := port swap true

/-- A match identifies plus as first, hence a negative signed difference. -/
def comparePort (mark hit : Bool) : Ordering := if mark == hit then .lt else .gt

theorem compare_eq_decoder (swap hit : Bool) :
    comparePort (reference swap) hit = portDecode swap hit := by
  cases swap <;> cases hit <;> rfl

theorem compare_correct (swap plus : Bool) :
    comparePort (reference swap) (port swap plus) = (if plus then .lt else .gt) := by
  cases swap <;> cases plus <;> rfl

/-- Exchanging physical port labels in both records leaves the comparison unchanged. -/
theorem relabel (mark hit : Bool) : comparePort (!mark) (!hit) = comparePort mark hit := by
  cases mark <;> cases hit <;> rfl

/-- The same reference supports every trial in an arbitrary indexed family. -/
theorem reusable {I : Type u} (swap : Bool) (plus : I → Bool) :
    ∃ mark : Bool, mark = reference swap ∧
      ∀ i, comparePort mark (port swap (plus i)) = (if plus i then .lt else .gt) :=
  ⟨reference swap, rfl, fun i => compare_correct swap (plus i)⟩

/-- Without a direction reference, two trials can still be compared for agreement. -/
theorem relativeOrder (swap a b : Bool) : (port swap a = port swap b) ↔ a = b := by
  cases swap <;> cases a <;> cases b <;> decide

/-- A match with the original calibration is reliable exactly when the
current wiring agrees with the wiring used in the reference. -/
theorem stable_iff (old now plus : Bool) :
    (comparePort (reference old) (port now plus) = (if plus then .lt else .gt)) ↔ old = now := by
  cases old <;> cases now <;> cases plus <;> decide

/-- A single reference from setup supplies no information about a later,
independent permutation. The two worlds have the very same reference and hit. -/
theorem drift_obstruction (old : Bool) :
    ¬ ∃ read : Bool → Bool → Ordering,
      ∀ now plus, read (reference old) (port now plus) = (if plus then .lt else .gt) := by
  rintro ⟨read,ok⟩
  have a := ok false true
  have b := ok true false
  change read (reference old) true = Ordering.lt at a
  change read (reference old) true = Ordering.gt at b
  cases a.symm.trans b

open PulseWindow

/-- One mark, determined only by the static wiring, suffices for every
in-window experiment on the detector. The terminal input is just the
first port flag under the one-hit promise. -/
theorem reusableAt {T : Type u} [LE T] [DecidableRel (α := T) (· ≤ ·)]
    [LT T] [DecidableRel (α := T) (· < ·)] [Min T] [Max T] [OrderLaws T] (swap : Bool) :
    ∃ mark : Bool, mark = reference swap ∧ ∀ p m D : T, window p m D →
      comparePort mark (receipt swap p m D).1 = sign p m := by
  refine ⟨reference swap, rfl, fun _ _ _ w => ?_⟩
  rw [compare_eq_decoder]
  exact portDecode_correct swap w

end Thalion.PulseReference
