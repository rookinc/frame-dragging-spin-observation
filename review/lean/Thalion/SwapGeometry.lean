import Thalion.SwapWindow

/-!
# Shape of the useful deadlines for a swapped-port experiment

Work in exact nonnegative ticks. Sort the arrival times e ≤ l and the
port delays u ≤ v independently. A physical port distinguishes the
two arrivals at those deadlines falling between its two registration
times. This file describes the union of these intervals, its possible
interior gap and its width. The formulas use no timestamps in the decoder.
-/
namespace Thalion.SwapGeometry

def interval (left right D : Nat) : Prop := left ≤ D ∧ D < right

def windows (e l u v D : Nat) : Prop :=
  interval (e+u) (l+u) D ∨ interval (e+v) (l+v) D

/-- The union is the outer interval with the intervening gap deleted.
The gap is empty if the intervals overlap or touch. -/
theorem interval_minus_gap (e l u v D : Nat) (huv : u ≤ v) :
    windows e l u v D ↔ interval (e+u) (l+v) D ∧ ¬interval (l+u) (e+v) D := by
  unfold windows interval
  omega

/-- For strict arrivals the whole outer interval is useful exactly when
the spread of the delays is at most the arrival separation. -/
theorem no_gap_iff (e l u v : Nat) (hel : e < l) (huv : u ≤ v) :
    (∀ D, windows e l u v D ↔ interval (e+u) (l+v) D) ↔ v-u ≤ l-e := by
  constructor
  · intro ok
    by_cases h : v-u ≤ l-e
    · exact h
    have inside : interval (e+u) (l+v) (l+u) := by unfold interval; omega
    have wrong := (ok _).mpr inside
    unfold windows interval at wrong
    omega
  · intro h D
    unfold windows interval
    omega

theorem overlap_iff (e l u v : Nat) (hel : e < l) (huv : u ≤ v) :
    (∃ D, interval (e+u) (l+u) D ∧ interval (e+v) (l+v) D) ↔ v-u < l-e := by
  unfold interval
  constructor
  · rintro ⟨D,h,h'⟩
    omega
  · intro h
    refine ⟨e+v, ?_⟩
    omega

/-- At the earliest instant of either port's interval there is at
least one distinguishing port. -/
theorem earliest (e l u v : Nat) (hel : e < l) (huv : u ≤ v) :
    windows e l u v (e+u) ∧ ∀ D, windows e l u v D → e+u ≤ D := by
  unfold windows interval
  constructor
  · left
    omega
  · intro D h
    omega

/-- Partition the useful deadlines into disjoint intervals to compute
their total width without counting the overlap twice. -/
theorem disjoint_partition (e l u v D : Nat) (huv : u ≤ v) :
    let x := interval (e+u) (l+u) D
    let y := interval (max (l+u) (e+v)) (l+v) D
    (windows e l u v D ↔ x ∨ y) ∧ ¬(x ∧ y) := by
  dsimp [windows, interval]
  omega

theorem total_width (e l u v : Nat) (hel : e ≤ l) (huv : u ≤ v) :
    (l+u - (e+u)) + (l+v - max (l+u) (e+v)) = (l-e) + min (v-u) (l-e) := by
  omega

/-- Knowing that the delays differ gives no universal choice of a
deadline in advance when the delays themselves are unbounded. -/
theorem unbounded_delays (e l D : Nat) : ∃ u v, u < v ∧ ¬windows e l u v D := by
  refine ⟨D+1, D+2, ?_⟩
  unfold windows interval
  omega

theorem sorted_windows (a b p m D : Nat) :
    SwapWindow.window (SwapWindow.lag a) (SwapWindow.lag b) p m D ↔
      windows (min p m) (max p m) (min a b) (max a b) D := by
  rw [SwapWindow.nat_window]
  unfold windows interval
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h]
    exact ⟨Or.symm, Or.symm⟩

theorem useful_iff_outer (a b p m D : Nat) :
    SwapWindow.Useful (SwapWindow.receipt (SwapWindow.lag a) (SwapWindow.lag b) p m D) ↔
      interval (min p m + min a b) (max p m + max a b) D ∧
      ¬interval (max p m + min a b) (min p m + max a b) D := by
  rw [SwapWindow.useful_iff_window, sorted_windows]
  exact interval_minus_gap _ _ _ _ D (by omega)

end Thalion.SwapGeometry
