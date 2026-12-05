import Thalion.PulseWindow

/-!
# Directional calibration at a single terminal read

A fixed detector has two physical ports. Each flag says whether the pulse on
that port registered by the common deadline. The flag order is physical.
The Boolean wiring convention tells which port carries the pulse named plus.
The target is the sign of the plus arrival time minus the minus arrival time.

In the one-hit window, the first flag identifies the port that fired, and
the wiring bit identifies its direction. An apparatus with fixed known
wiring can build the convention into its read function. For an unknown wiring
that may take either value, the side information depends on the wiring alone.
A decoder must work uniformly for both choices and for both orders of arrival.
The capacity bound counts the distinguishable side-information values. The
record itself retains which port fired. There is one read at the deadline,
with no access to the arrival times or any earlier observation.
-/
namespace Thalion.PulseCalibration

universe u v
variable {κ : Type v}

abbrev Flags := Bool × Bool

def permute (swap : Bool) (f : Flags) : Flags :=
  if swap then (f.2,f.1) else f

/-- The sign is negative exactly when the plus pulse arrived first. -/
def portDecode (swap first : Bool) : Ordering :=
  if first.xor swap then .lt else .gt

/-- Equal flags carry no strict directional comparison. -/
def decode (swap : Bool) (f : Flags) : Option Ordering :=
  if f.1 = f.2 then none else some (portDecode swap f.1)

theorem permute_ne_iff (swap : Bool) (f : Flags) :
    (permute swap f).1 ≠ (permute swap f).2 ↔ f.1 ≠ f.2 := by
  cases swap
  · exact Iff.rfl
  · exact ⟨Ne.symm, Ne.symm⟩

theorem portDecode_permute (swap a b : Bool) (hne : a ≠ b) :
    portDecode swap (permute swap (a,b)).1 = if a then Ordering.lt else Ordering.gt := by
  cases a <;> cases b <;> first | exact (hne rfl).elim | cases swap <;> rfl

theorem portDecode_wiring_ne (first : Bool) :
    portDecode false first ≠ portDecode true first := by
  cases first <;> intro h <;> cases h

/-- An explicit inverse to the encoding of the wiring bit. -/
def SplitCalibration (cal : Bool → κ) : Prop :=
  ∃ orient : κ → Bool, ∀ b, orient (cal b) = b

theorem distinguishesOfSplit (cal : Bool → κ) (split : SplitCalibration cal) :
    cal false ≠ cal true := by
  obtain ⟨orient, h⟩ := split
  exact fun eq => Bool.false_ne_true ((h false).symm.trans ((congrArg orient eq).trans (h true)))

theorem splitOfDistinguishes [DecidableEq κ] (cal : Bool → κ) (hne : cal false ≠ cal true) :
    SplitCalibration cal := by
  refine ⟨(fun x => if x = cal true then true else false), ?_⟩
  intro b
  cases b
  · exact if_neg hne
  · exact if_pos rfl

open PulseWindow

section General
variable {T : Type u} [LE T] [DecidableRel (α := T) (· ≤ ·)]

def receipt (swap : Bool) (p m D : T) : Flags :=
  permute swap (registered p D, registered m D)

/-- Swapping both the direction names and the wiring preserves either physical flag. -/
theorem receipt_flip (swap : Bool) (p m D : T) :
    receipt (!swap) m p D = receipt swap p m D := by cases swap <;> rfl

variable [LT T] [Min T] [Max T] [OrderLaws T] {p m D : T}

theorem receipt_ne_iff_window (swap : Bool) (p m D : T) :
    (receipt swap p m D).1 ≠ (receipt swap p m D).2 ↔ window p m D :=
  (permute_ne_iff swap _).trans (one_iff_window p m D)

theorem window_swapped (w : window p m D) : window m p D :=
  (one_iff_window m p D).mp ((one_iff_window p m D).mpr w).symm

theorem decode_none_iff (swap : Bool) (p m D : T) :
    decode swap (receipt swap p m D) = none ↔ ¬window p m D := by
  rw [← receipt_ne_iff_window swap]
  by_cases h : (receipt swap p m D).1 = (receipt swap p m D).2 <;> simp [decode, h]

variable [DecidableRel (α := T) (· < ·)]

theorem portDecode_correct (swap : Bool) (w : window p m D) :
    portDecode swap (receipt swap p m D).1 = sign p m :=
  (portDecode_permute swap _ _ ((one_iff_window _ _ _).mpr w)).trans (sign_in_window w).symm

theorem decode_correct (swap : Bool) (w : window p m D) :
    decode swap (receipt swap p m D) = some (sign p m) := by
  rw [decode, if_neg ((receipt_ne_iff_window swap _ _ _).mpr w), portDecode_correct swap w]

theorem decode_iff_window (swap : Bool) (p m D : T) :
    decode swap (receipt swap p m D) = some (sign p m) ↔ window p m D := by
  constructor
  · intro h
    apply (receipt_ne_iff_window swap p m D).mp
    intro eq
    rw [decode, if_pos eq] at h
    cases h
  · exact decode_correct swap

/-- One fixed readout works at every deadline when the wiring is known. -/
theorem knownOrientation (swap : Bool) :
    ∃ read : Bool → Ordering, ∀ p m D : T, window p m D →
      read (receipt swap p m D).1 = sign p m :=
  ⟨portDecode swap, fun _ _ _ => portDecode_correct swap⟩

/-- The decoder at deadline D sees a calibration value and the ordered physical flags.
Correctness is required for both wirings and all pairs registering exactly once. -/
def RecoversAt (D : T) (cal : Bool → κ) : Prop :=
  ∃ read : κ → Flags → Ordering, ∀ (swap : Bool) (p m : T), window p m D →
    read (cal swap) (receipt swap p m D) = sign p m

def CanRecoverAt (D : T) (κ : Type v) : Prop := ∃ cal : Bool → κ, RecoversAt D cal

theorem recoversAt_of_split (D : T) (cal : Bool → κ) (split : SplitCalibration cal) :
    RecoversAt D cal := by
  obtain ⟨orient, h⟩ := split
  refine ⟨(fun k f => portDecode (orient k) f.1), ?_⟩
  intro swap p m w
  exact (congrArg (fun b => portDecode b (receipt swap p m D).1) (h swap)).trans
    (portDecode_correct swap w)

theorem oneBitSuffices (D : T) : RecoversAt D (id : Bool → Bool) :=
  recoversAt_of_split D _ ⟨id, fun _ => rfl⟩

/-- For any actual window, two runs collide under a simultaneous reversal of
wiring and pulse times. A decoder on those runs also decodes the wiring. -/
theorem split_of_recoversAt (w : window p m D) (cal : Bool → κ) (ok : RecoversAt D cal) :
    SplitCalibration cal := by
  obtain ⟨read, h⟩ := ok
  let flags := receipt false p m D
  have left : read (cal false) flags = sign p m := h false _ _ w
  have right : read (cal true) flags = sign m p := h true _ _ (window_swapped w)
  have opposite : sign m p ≠ sign p m := (sign_swap_ne (window_ne w)).symm
  refine ⟨(fun val => if read val flags = sign p m then false else true), ?_⟩
  intro b
  cases b
  · exact if_pos left
  · exact if_neg (fun eq => opposite (right.symm.trans eq))

/-- This formulation has no decidability requirement on the calibration data. -/
theorem recoversAt_iff_split (w : window p m D) (cal : Bool → κ) :
    RecoversAt D cal ↔ SplitCalibration cal :=
  ⟨split_of_recoversAt w cal, recoversAt_of_split D cal⟩

/-- For calibration values with decidable equality, testing against the known
codeword for swapped wiring gives an explicit decoder. -/
theorem recoversAt_iff_distinguishes_of_window [DecidableEq κ]
    (w : window p m D) (cal : Bool → κ) :
    RecoversAt D cal ↔ cal false ≠ cal true :=
  (recoversAt_iff_split w cal).trans ⟨distinguishesOfSplit cal, splitOfDistinguishes cal⟩

theorem capacity_of_window [DecidableEq κ] (w : window p m D) :
    CanRecoverAt D κ ↔ ∃ a b : κ, a ≠ b := by
  constructor
  · rintro ⟨cal, ok⟩
    exact ⟨cal false, cal true, (recoversAt_iff_distinguishes_of_window w cal).mp ok⟩
  · rintro ⟨a, b, hne⟩
    let cal := fun (swap : Bool) => if swap then b else a
    exact ⟨cal, (recoversAt_iff_distinguishes_of_window w cal).mpr hne⟩

theorem stateBudget_of_window (w : window p m D) (N : Nat) :
    CanRecoverAt D (Fin N) ↔ 2 ≤ N := by
  refine (capacity_of_window w).trans ?_
  constructor
  · rintro ⟨a, b, ne⟩
    cases N with
    | zero => exact Fin.elim0 a
    | succ n =>
      cases n with
      | zero =>
        have val (x : Fin 1) : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)
        exact False.elim (ne (Fin.ext ((val a).trans (val b).symm)))
      | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  · intro h
    exact ⟨⟨0, Nat.lt_trans Nat.zero_lt_one h⟩, ⟨1, h⟩,
      fun eq => Nat.noConfusion (congrArg Fin.val eq)⟩

theorem bitBudget_of_window (w : window p m D) (k : Nat) :
    CanRecoverAt D (Fin (2^k)) ↔ 1 ≤ k := by
  refine (stateBudget_of_window w (2^k)).trans ?_
  constructor
  · intro h
    cases k with
    | zero => exact False.elim ((by decide : ¬2 ≤ 1) h)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  · intro h
    exact Nat.one_lt_two_pow (fun eq => by cases eq; cases h)

end General

/-- Each natural deadline is crossed by some pair of times. -/
theorem natWindow (D : Nat) : window D (D+1) D :=
  (exact_interval D (D+1) D).mp (Or.inl ⟨Nat.le_refl D, Nat.not_succ_le_self D⟩)

theorem recoversAt_iff_distinguishes [DecidableEq κ] (D : Nat) (cal : Bool → κ) :
    RecoversAt D cal ↔ cal false ≠ cal true :=
  recoversAt_iff_distinguishes_of_window (natWindow D) cal

theorem stateBudget (D N : Nat) : CanRecoverAt D (Fin N) ↔ 2 ≤ N :=
  stateBudget_of_window (natWindow D) N

theorem bitBudget (D k : Nat) : CanRecoverAt D (Fin (2^k)) ↔ 1 ≤ k :=
  bitBudget_of_window (natWindow D) k

end Thalion.PulseCalibration
