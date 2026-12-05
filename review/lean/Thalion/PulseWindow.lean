import Std

/-!
# The deadline interval for a pair of registrations

Two pulses have finite registration times p and m at one detector,
measured in one time coordinate. Each registration sets its own flag
which persists until the terminal read. Equality with the deadline
counts. These are registrations after any channel and write delays.
The logical bound holds for any linear order satisfying the stated
laws. The executable flags and sign assume decidable comparisons.

The sign compares the plus registration time with the minus time.
A plus flag alone signifies a negative difference. A minus flag
alone signifies a positive difference. A timing model supplies the
registration times. No dynamical cause is assumed here.
-/
namespace Thalion.PulseWindow

universe u

class OrderLaws (T : Type u) [LE T] [LT T] [Min T] [Max T] : Prop where
  trans {x y z : T} : x ≤ y → y ≤ z → x ≤ z
  antisymm {x y : T} : x ≤ y → y ≤ x → x = y
  total (x y : T) : x ≤ y ∨ y ≤ x
  strict (x y : T) : x < y ↔ ¬ y ≤ x
  min_le (x y z : T) : min x y ≤ z ↔ x ≤ z ∨ y ≤ z
  lt_max (x y z : T) : z < max x y ↔ z < x ∨ z < y

instance : OrderLaws Nat where
  trans := Nat.le_trans
  antisymm := Nat.le_antisymm
  total := Nat.le_total
  strict _ _ := ⟨Nat.not_le_of_lt, Nat.lt_of_not_le⟩
  min_le x y z := by
    rcases Nat.le_total x y with le|le
    · rw [Nat.min_eq_left le]
      exact ⟨Or.inl, fun h => h.elim id (Nat.le_trans le)⟩
    · rw [Nat.min_eq_right le]
      exact ⟨Or.inr, fun h => h.elim (Nat.le_trans le) id⟩
  lt_max x y z := by
    rcases Nat.le_total x y with le|le
    · rw [Nat.max_eq_right le]
      exact ⟨Or.inr, fun h => h.elim (fun lt => Nat.lt_of_lt_of_le lt le) id⟩
    · rw [Nat.max_eq_left le]
      exact ⟨Or.inl, fun h => h.elim id (fun lt => Nat.lt_of_lt_of_le lt le)⟩

section General
variable {T : Type u} [LE T] [LT T] [Min T] [Max T]

def window (p m D : T) : Prop := min p m ≤ D ∧ D < max p m

def registered [DecidableRel (α := T) (· ≤ ·)] (t D : T) : Bool := decide (t ≤ D)

def sign [DecidableRel (α := T) (· < ·)] (p m : T) : Ordering :=
  if p < m then .lt else if m < p then .gt else .eq

variable [OrderLaws T] {p m D : T}

theorem exact_interval (p m D : T) :
    (p ≤ D ∧ ¬ m ≤ D) ∨ (m ≤ D ∧ ¬ p ≤ D) ↔ window p m D := by
  unfold window
  rw [OrderLaws.min_le, OrderLaws.lt_max, OrderLaws.strict D p, OrderLaws.strict D m]
  constructor
  · rintro (⟨hp,hm⟩|⟨hm,hp⟩)
    · exact ⟨Or.inl hp, Or.inr hm⟩
    · exact ⟨Or.inr hm, Or.inl hp⟩
  · rintro ⟨hp|hm,np|nm⟩
    · exact (np hp).elim
    · exact Or.inl ⟨hp,nm⟩
    · exact Or.inr ⟨hm,np⟩
    · exact (nm hm).elim

theorem window_ne (w : window p m D) : p ≠ m := by
  intro eq
  subst m
  rcases (exact_interval _ _ _).mpr w with ⟨hp,np⟩ | ⟨hp,np⟩ <;> exact np hp

theorem tie_empty (p D : T) : ¬ window p p D := fun w => window_ne w rfl

private theorem forward_lt (hp : p ≤ D) (hm : ¬ m ≤ D) : p < m :=
  (OrderLaws.strict _ _).mpr (fun h => hm (OrderLaws.trans h hp))

private theorem lt_asymm (h : p < m) : ¬ m < p := by
  intro h'
  rcases OrderLaws.total p m with le|le
  · exact (OrderLaws.strict _ _).mp h' le
  · exact (OrderLaws.strict _ _).mp h le

theorem one_iff_window [DecidableRel (α := T) (· ≤ ·)] (p m D : T) :
    registered p D ≠ registered m D ↔ window p m D := by
  rw [← exact_interval]
  by_cases hp : p ≤ D <;> by_cases hm : m ≤ D <;> simp [registered, hp, hm]

variable [DecidableRel (α := T) (· < ·)]

theorem sign_swap_ne (h : p ≠ m) : sign p m ≠ sign m p := by
  rcases OrderLaws.total p m with le|le
  · have lt : p < m := (OrderLaws.strict _ _).mpr (fun rev => h (OrderLaws.antisymm le rev))
    simp [sign, lt, lt_asymm lt]
  · have lt : m < p := (OrderLaws.strict _ _).mpr (fun rev => h (OrderLaws.antisymm rev le))
    simp [sign, lt, lt_asymm lt]

theorem sign_in_window [DecidableRel (α := T) (· ≤ ·)] (w : window p m D) :
    sign p m = if registered p D then .lt else .gt := by
  rcases (exact_interval _ _ _).mpr w with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · simp [registered, hp, sign, forward_lt hp hm]
  · have lt := forward_lt hm hp
    simp [registered, hp, sign, lt, lt_asymm lt]

end General
section Endpoints
variable {T : Type u} [LE T] [LT T] [Min T] [Max T] [OrderLaws T]

/-- Events can come from another registration model if its thresholds
have been proved for the deadline in question. -/
theorem event_interval {A B : Prop} {p m D : T} (a : A ↔ p ≤ D) (b : B ↔ m ≤ D) :
    (A ∧ ¬B) ∨ (B ∧ ¬A) ↔ window p m D := by
  rw [a,b,exact_interval]

theorem window_swap (p m D : T) : window p m D ↔ window m p D := by
  rw [← exact_interval, ← exact_interval, or_comm]

theorem nonempty_iff (p m : T) : (∃ D, window p m D) ↔ p ≠ m := by
  constructor
  · rintro ⟨_, w⟩
    exact window_ne w
  · intro h
    have refl (x : T) : x ≤ x := (OrderLaws.total x x).elim id id
    rcases OrderLaws.total p m with le | le
    · exact ⟨p, (exact_interval _ _ _).mp
        (Or.inl ⟨refl p, fun rev => h (OrderLaws.antisymm le rev)⟩)⟩
    · exact ⟨m, (exact_interval _ _ _).mp
        (Or.inr ⟨refl m, fun rev => h (OrderLaws.antisymm rev le)⟩)⟩

theorem first_endpoint (p m : T) : window p m (min p m) ↔ p ≠ m := by
  constructor
  · exact window_ne
  · intro ne
    obtain ⟨_, lo, hi⟩ := (nonempty_iff p m).mpr ne
    refine ⟨(OrderLaws.total _ _).elim id id, (OrderLaws.strict _ _).mpr ?_⟩
    exact fun h => (OrderLaws.strict _ _).mp hi (OrderLaws.trans h lo)

theorem last_endpoint (p m : T) : ¬ window p m (max p m) := by
  intro w
  exact lt_asymm w.2 w.2

theorem sign_tie [DecidableRel (α := T) (· < ·)] (p : T) : sign p p = .eq := by
  have no : ¬p < p := fun lt => lt_asymm lt lt
  simp [sign,no]
end Endpoints

/-- Signed tick difference. Converting before subtraction retains negative values. -/
def difference (p m : Nat) : Int := (p : Int) - (m : Int)

theorem sign_difference (p m : Nat) :
    (sign p m = .lt ↔ difference p m < 0) ∧
    (sign p m = .eq ↔ difference p m = 0) ∧
    (sign p m = .gt ↔ 0 < difference p m) := by
  have neg : difference p m < 0 ↔ p < m := by
    rw [← Int.add_lt_add_iff_right (m : Int), difference, Int.sub_add_cancel, Int.zero_add, Int.ofNat_lt]
  have pos : 0 < difference p m ↔ m < p := by
    rw [← Int.add_lt_add_iff_right (m : Int), difference, Int.sub_add_cancel, Int.zero_add, Int.ofNat_lt]
  have zero : difference p m = 0 ↔ p = m := by
    rw [difference, Int.sub_eq_zero]
    exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
  rw [neg, pos, zero]
  rcases Nat.lt_trichotomy p m with lt|eq|gt
  · simp [sign, lt, Nat.ne_of_lt lt, lt_asymm lt]
  · subst m
    simp [sign]
  · simp [sign, gt, Nat.ne_of_gt gt, lt_asymm gt]

def width (p m : Nat) : Nat := max p m - min p m

theorem width_eq_abs (p m : Nat) : width p m = (difference p m).natAbs := by
  unfold width difference
  omega

/-- The admissible deadlines are exactly the width consecutive ticks
starting at the earlier registration. -/
theorem window_ticks (p m D : Nat) :
    window p m D ↔ ∃ i : Fin (width p m), D = min p m + i.val := by
  unfold window width
  constructor
  · rintro ⟨le,lt⟩
    exact ⟨⟨D - min p m, Nat.sub_lt_sub_right le lt⟩, (Nat.add_sub_of_le le).symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_comm]
    exact Nat.add_lt_of_lt_sub i.isLt

theorem shift_window (p m D lag : Nat) :
    window (p + lag) (m + lag) (D + lag) ↔ window p m D := by
  simp [window, Nat.add_min_add_right, Nat.add_max_add_right]

theorem shift_sign (p m lag : Nat) : sign (p + lag) (m + lag) = sign p m := by
  simp [sign]

/-- Differential delays contribute additively to the measured difference. -/
theorem delay_difference (p m a b : Nat) :
    difference (p + a) (m + b) = difference p m + difference a b := by
  unfold difference
  omega

/-- The plus pulse arrives one tick earlier but takes two additional
ticks to register. At deadline 2 the minus flag alone is visible. -/
theorem latency_reversal :
    sign 1 2 = .lt ∧ sign (1 + 2) (2 + 0) = .gt ∧
    registered (1 + 2) 2 = false ∧ registered (2 + 0) 2 = true := by decide

end Thalion.PulseWindow
