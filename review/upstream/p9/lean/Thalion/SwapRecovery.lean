import Thalion.SwapWindow

/-!
# Recovering arrival order from two swapped runs

The plus pulse visits port A in the first run and port B in the second.
Arrival times repeat across runs. Each port has its own fixed monotone map
from arrival to registration time. Both reads occur at the same deadline.
In the additive model each map adds a fixed lag. The decoder takes only
the two ordered pairs of physical port flags. The first port whose flag
changed across runs distinguishes the arrival order. The comparison for
port B uses its flag from the second run to test whether plus arrived first.

The strict-order obstruction holds even with known port maps and deadline.
Outside their union of useful windows both assignments of any unequal pair
give the same receipt. An admitted tie requires a separate treatment.
-/
namespace Thalion.SwapRecovery

open PulseWindow (sign registered sign_swap_ne OrderLaws)
open SwapWindow

universe u

/-- Read physical port A across runs, then port B if A is unchanged. -/
def decode (r : Receipt) : Option Ordering :=
  if r.1.1 ≠ r.2.1 then some (if r.1.1 then .lt else .gt)
  else if r.1.2 ≠ r.2.2 then some (if r.2.2 then .lt else .gt)
  else none

theorem decode_none (r : Receipt) : decode r = none ↔ ¬Useful r := by
  by_cases h : r.1.1 = r.2.1 <;> by_cases g : r.1.2 = r.2.2 <;> simp [decode, Useful, h, g]

theorem runs_equal_iff (r : Receipt) : r.1 = r.2 ↔ ¬Useful r := by
  constructor
  · rintro eq (h|h)
    · exact h (congrArg Prod.fst eq)
    · exact h (congrArg Prod.snd eq)
  · intro h
    apply Prod.ext
    · exact Decidable.byContradiction (fun e => h (Or.inl e))
    · exact Decidable.byContradiction (fun e => h (Or.inr e))

section General
variable {T : Type u} [LE T] [DecidableRel (α := T) (· ≤ ·)]

theorem receipt_flip (a b : T → T) (p m D : T) :
    receipt a b m p D = ((receipt a b p m D).2,(receipt a b p m D).1) := rfl

variable [LT T] [Min T] [Max T] [OrderLaws T] {a b : T → T} {p m D : T}

theorem window_symm (w : window a b p m D) : window a b m p D := by
  apply (useful_iff_window _ _ _ _ _).mp
  rcases (useful_iff_window _ _ _ _ _).mpr w with h|h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem reversed_eq_iff (a b : T → T) (p m D : T) :
    receipt a b m p D = receipt a b p m D ↔ ¬window a b p m D := by
  rw [← useful_iff_window, ← runs_equal_iff]
  constructor
  · exact fun h => (congrArg Prod.fst h).symm
  · exact fun h => Prod.ext h.symm h

theorem decode_none_iff (a b : T → T) (p m D : T) :
    decode (receipt a b p m D) = none ↔ ¬window a b p m D := by
  rw [decode_none, useful_iff_window]

variable [DecidableRel (α := T) (· < ·)]

theorem decode_correct (ha : Monotone a) (hb : Monotone b) (w : window a b p m D) :
    decode (receipt a b p m D) = some (sign p m) := by
  let r := receipt a b p m D
  change decode r = _
  by_cases h : r.1.1 ≠ r.2.1
  · rw [decode, if_pos h]
    exact congrArg some (sign_of_change ha h).symm
  · have g : r.1.2 ≠ r.2.2 := ((useful_iff_window _ _ _ _ _).mpr w).resolve_left h
    rw [decode, if_neg h, if_pos g]
    exact congrArg some (sign_of_change hb g.symm).symm

theorem decode_iff_window (ha : Monotone a) (hb : Monotone b) (p m D : T) :
    decode (receipt a b p m D) = some (sign p m) ↔ window a b p m D := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro nw
    rw [(decode_none_iff _ _ _ _ _).mpr nw] at h
    cases h
  · exact decode_correct ha hb

/-- Some readout works on both assignments of this fixed arrival pair. -/
def pairRecoverable (a b : T → T) (p m D : T) : Prop :=
  ∃ read : Receipt → Ordering, read (receipt a b p m D) = sign p m ∧
    read (receipt a b m p D) = sign m p

private theorem signs_equal (h : sign p m = sign m p) : p = m := by
  by_cases both : p ≤ m ∧ m ≤ p
  · exact OrderLaws.antisymm both.1 both.2
  · have ne : p ≠ m := by
      intro he
      subst m
      have le := (OrderLaws.total p p).elim id id
      exact both ⟨le,le⟩
    exact (sign_swap_ne ne h).elim

theorem pairRecoverable_iff (ha : Monotone a) (hb : Monotone b) (p m D : T) :
    pairRecoverable a b p m D ↔ p = m ∨ window a b p m D := by
  constructor
  · rintro ⟨read,hp,hm⟩
    by_cases w : window a b p m D
    · exact Or.inr w
    · have h := (reversed_eq_iff a b p m D).mpr w
      exact Or.inl (signs_equal (hp.symm.trans ((congrArg read h.symm).trans hm)))
  · rintro (eq|w)
    · subst m
      exact ⟨fun _ => sign p p, rfl,rfl⟩
    · refine ⟨fun r => (decode r).getD .eq, ?_, ?_⟩
      · exact congrArg (fun x => x.getD .eq) (decode_correct ha hb w)
      · exact congrArg (fun x => x.getD .eq) (decode_correct ha hb (window_symm w))

theorem strictRecovery_iff (ha : Monotone a) (hb : Monotone b) (ne : p ≠ m) (D : T) :
    pairRecoverable a b p m D ↔ window a b p m D :=
  (pairRecoverable_iff ha hb p m D).trans ⟨fun h => h.resolve_left ne, Or.inr⟩

/-- On useful receipts even alternative monotone maps giving the same four
flags imply the same strict sign. Their numerical values need not be known. -/
theorem signDetermined (ha : Monotone a) (hb : Monotone b)
    (w : window a b p m D) {a' b' : T → T} (ha' : Monotone a') (hb' : Monotone b')
    {x y E : T} (eq : receipt a' b' x y E = receipt a b p m D) :
    sign x y = sign p m := by
  have w' : window a' b' x y E :=
    (useful_iff_window _ _ _ _ _).mp (eq.symm ▸ (useful_iff_window _ _ _ _ _).mpr w)
  have k := congrArg decode eq
  rw [decode_correct ha' hb' w', decode_correct ha hb w] at k
  exact Option.some.inj k

/-- Observations of a single arrival across both ports. -/
def profile (a b : T → T) (t D : T) : Bool × Bool :=
  (registered (a t) D, registered (b t) D)

/-- Exactly one time yields this profile with port maps and deadline held fixed. -/
def Isolated (a b : T → T) (t D : T) : Prop :=
  ∀ x, profile a b x D = profile a b t D → x = t

/-- The sign is constant on the fibre of the receipt at fixed port maps and deadline. -/
def Identifiable (a b : T → T) (p m D : T) : Prop :=
  ∀ x y, receipt a b x y D = receipt a b p m D → sign x y = sign p m

omit [LT T] [Min T] [Max T] [OrderLaws T] [DecidableRel (α := T) (· < ·)] in
theorem receipt_eq_iff_profiles (a b : T → T) (p m x y D : T) :
    receipt a b x y D = receipt a b p m D ↔
    profile a b x D = profile a b p D ∧ profile a b y D = profile a b m D := by
  constructor
  · intro h
    exact ⟨congrArg (fun r => (r.1.1,r.2.2)) h, congrArg (fun r => (r.2.1,r.1.2)) h⟩
  · rintro ⟨h,g⟩
    let mix := fun (j k : Bool × Bool) => ((j.1,k.2),(k.1,j.2))
    change mix (profile a b x D) (profile a b y D) = mix (profile a b p D) (profile a b m D)
    rw [h,g]

/-- A tie is identifiable precisely at an isolated time, with all times
admitted and both port maps and the deadline held fixed. -/
theorem tieIdentifiable_iff (a b : T → T) (p D : T) :
    Identifiable a b p p D ↔ Isolated a b p D := by
  constructor
  · intro known x same
    have h := known x p ((receipt_eq_iff_profiles a b p p x p D).mpr ⟨same,rfl⟩)
    have g := known p x ((receipt_eq_iff_profiles a b p p p x D).mpr ⟨rfl,same⟩)
    exact signs_equal (h.trans g.symm)
  · intro unique x y same
    obtain ⟨h,g⟩ := (receipt_eq_iff_profiles _ _ _ _ _ _ _).mp same
    rw [unique x h, unique y g]

theorem identifiable_iff (ha : Monotone a) (hb : Monotone b) (p m D : T) :
    Identifiable a b p m D ↔ window a b p m D ∨ p = m ∧ Isolated a b p D := by
  constructor
  · intro known
    by_cases w : window a b p m D
    · exact Or.inl w
    · have eq := signs_equal (known m p ((reversed_eq_iff _ _ _ _ _).mpr w)).symm
      subst m
      exact Or.inr ⟨rfl, (tieIdentifiable_iff _ _ _ _).mp known⟩
  · rintro (w|⟨eq,unique⟩)
    · exact fun _ _ h => signDetermined ha hb w ha hb h
    · subst m
      exact (tieIdentifiable_iff _ _ _ _).mpr unique

theorem strictIdentifiable_iff (ha : Monotone a) (hb : Monotone b) (ne : p ≠ m) (D : T) :
    Identifiable a b p m D ↔ window a b p m D :=
  (identifiable_iff ha hb p m D).trans ⟨fun h => h.resolve_right (fun hh => ne hh.1), Or.inl⟩

end General

/-- Unequal or equal port-specific delays are allowed. -/
theorem lagRecovery_iff (da db p m D : Nat) (ne : p ≠ m) :
    Identifiable (lag da) (lag db) p m D ↔ window (lag da) (lag db) p m D :=
  strictIdentifiable_iff (lag_monotone da) (lag_monotone db) ne D

end Thalion.SwapRecovery
