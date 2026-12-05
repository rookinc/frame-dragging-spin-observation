import Thalion.PulseWindow

/-!
# Comparing two runs at the same port

In both runs, plus and minus arrive at the same respective times p
and m relative to the common time origin of the run. The first run
routes plus to A and minus to B. The second routes minus to A and
plus to B. Each port has a fixed map from arrival to registration
time, shared by both directions and both runs. In each run the two
flags start clear and remain set after registration. Both terminal
reads use the same elapsed deadline D. Port identities and run order
are retained.

A port changes its flag exactly when its two candidate registration
times straddle D. For a monotone port map, a change reveals the
order of the arrivals. The two ports may have different maps. For
fixed additive delays the useful deadlines form the union of two
translated half-open intervals. All times and delay parameters belong
to the model of the runs. A terminal receipt contains only four bits.
-/

namespace Thalion.SwapWindow
open PulseWindow (OrderLaws registered sign)

universe u
abbrev Receipt := (Bool × Bool) × (Bool × Bool)

/-- At least one physical port reports different flags across the two runs. -/
def Useful (r : Receipt) : Prop := r.1.1 ≠ r.2.1 ∨ r.1.2 ≠ r.2.2

instance (r : Receipt) : Decidable (Useful r) := by unfold Useful; infer_instance

section General
variable {T : Type u} [LE T]

def Monotone (f : T → T) : Prop := ∀ {x y}, x ≤ y → f x ≤ f y

/-- The two reads in run order, each ordered by physical port A, B. -/
def receipt [DecidableRel (α := T) (· ≤ ·)] (a b : T → T) (p m D : T) : Receipt :=
  ((registered (a p) D, registered (b m) D), (registered (a m) D, registered (b p) D))

variable [LT T] [Min T] [Max T]

def window (a b : T → T) (p m D : T) : Prop :=
  PulseWindow.window (a p) (a m) D ∨ PulseWindow.window (b p) (b m) D

instance [DecidableRel (α := T) (· ≤ ·)] [DecidableRel (α := T) (· < ·)]
    (a b : T → T) (p m D : T) : Decidable (window a b p m D) := by
  unfold window PulseWindow.window
  infer_instance

variable [OrderLaws T] {a b f : T → T} {p m D : T}

theorem window_ne (w : window a b p m D) : p ≠ m := by
  intro eq
  cases w with
  | inl h => exact PulseWindow.window_ne h (congrArg a eq)
  | inr h => exact PulseWindow.window_ne h (congrArg b eq)

theorem tie_empty (a b : T → T) (p D : T) : ¬ window a b p p D :=
  fun h => window_ne h rfl

theorem window_swap (a b : T → T) (p m D : T) : window a b p m D ↔ window a b m p D := by
  unfold window
  rw [PulseWindow.window_swap (a p), PulseWindow.window_swap (b p)]

theorem nonempty_iff (a b : T → T) (p m : T) :
    (∃ D, window a b p m D) ↔ a p ≠ a m ∨ b p ≠ b m := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact Or.inl (PulseWindow.window_ne h)
    · exact Or.inr (PulseWindow.window_ne h)
  · rintro (h|h)
    · obtain ⟨D,w⟩ := (PulseWindow.nonempty_iff _ _).mpr h
      exact ⟨D,Or.inl w⟩
    · obtain ⟨D,w⟩ := (PulseWindow.nonempty_iff _ _).mpr h
      exact ⟨D,Or.inr w⟩

/-- Monotonicity reflects a strict comparison of the registered times. -/
private theorem reflects_lt (hf : Monotone f) (lt : f p < f m) : p < m :=
  (OrderLaws.strict p m).mpr (fun rev => (OrderLaws.strict _ _).mp lt (hf rev))

private theorem preserves_lt_of_ne (hf : Monotone f) (ne : f p ≠ f m) (lt : p < m) : f p < f m := by
  rcases OrderLaws.total p m with le|le
  · exact (OrderLaws.strict _ _).mpr (fun rev => ne (OrderLaws.antisymm (hf le) rev))
  · exact ((OrderLaws.strict _ _).mp lt le).elim

theorem sign_at_port [DecidableRel (α := T) (· < ·)] (hf : Monotone f) (ne : f p ≠ f m) :
    sign p m = sign (f p) (f m) := by
  have forward : p < m ↔ f p < f m := ⟨preserves_lt_of_ne hf ne, reflects_lt hf⟩
  have backward : m < p ↔ f m < f p := ⟨preserves_lt_of_ne hf ne.symm, reflects_lt hf⟩
  simp only [sign, forward, backward]

variable [DecidableRel (α := T) (· ≤ ·)]

theorem useful_iff_window (a b : T → T) (p m D : T) :
    Useful (receipt a b p m D) ↔ window a b p m D := by
  change registered (a p) D ≠ registered (a m) D ∨
    registered (b m) D ≠ registered (b p) D ↔ _
  rw [PulseWindow.one_iff_window, PulseWindow.one_iff_window, PulseWindow.window_swap (b m)]
  rfl

theorem sign_of_change [DecidableRel (α := T) (· < ·)] (hf : Monotone f)
    (h : registered (f p) D ≠ registered (f m) D) :
    sign p m = if registered (f p) D then .lt else .gt := by
  have w := (PulseWindow.one_iff_window _ _ _).mp h
  exact (sign_at_port hf (PulseWindow.window_ne w)).trans (PulseWindow.sign_in_window w)
end General

def lag (d t : Nat) := t + d

theorem lag_monotone (d : Nat) : Monotone (lag d) := fun le => Nat.add_le_add_right le d

theorem nat_window (a b p m D : Nat) :
    window (lag a) (lag b) p m D ↔
      (min p m + a ≤ D ∧ D < max p m + a) ∨ (min p m + b ≤ D ∧ D < max p m + b) := by
  simp only [window, lag, PulseWindow.window, Nat.add_min_add_right, Nat.add_max_add_right]

theorem nat_nonempty_iff (a b p m : Nat) :
    (∃ D, window (lag a) (lag b) p m D) ↔ p ≠ m := by
  rw [nonempty_iff]
  simp [lag]

/-- Forget the port identities, retaining the number of hits in each run. -/
def counts (r : Receipt) : Nat × Nat :=
  (r.1.1.toNat + r.1.2.toNat, r.2.1.toNat + r.2.2.toNat)

section Counts
variable {T : Type u} [LE T]

/-- Reverse the arrivals and exchange the two port maps between candidate
histories. Each map remains fixed to its port throughout both runs of
each history. These histories give identical counts run by run. -/
theorem counts_flip [DecidableRel (α := T) (· ≤ ·)] (a b : T → T) (p m D : T) :
    counts (receipt a b p m D) = counts (receipt b a m p D) := by
  simp [receipt, counts, Nat.add_comm]

variable [LT T] [Min T] [Max T] [OrderLaws T]

theorem window_flip (a b : T → T) (p m D : T) :
    window a b p m D ↔ window b a m p D := by
  rw [window_swap b a m p]
  exact or_comm

/-- When both assignments of the unknown delays are allowed, even a
pair of counts from an informative deadline cannot identify the strict
sign uniformly. Both worlds share the same known routing protocol and
deadline. The two swapped port assignments must be admissible for this
obstruction to apply. -/
theorem counts_obstruction [DecidableRel (α := T) (· ≤ ·)] [DecidableRel (α := T) (· < ·)]
    {a b : T → T} {p m D : T} (w : window a b p m D) :
    window b a m p D ∧
      ¬ ∃ decode : Nat × Nat → Ordering,
        decode (counts (receipt a b p m D)) = sign p m ∧
        decode (counts (receipt b a m p D)) = sign m p := by
  refine ⟨(window_flip a b p m D).mp w, ?_⟩
  rintro ⟨decode,h,h'⟩
  rw [counts_flip] at h
  exact PulseWindow.sign_swap_ne (window_ne w) (h.symm.trans h')
end Counts
end Thalion.SwapWindow
