import Thalion.PulseCalibration

/-!
# Which terminal records determine the sign?

The receiver knows the deadline, and we allow it even to know the unordered
pair of candidate arrival times. Each assignment of these times to the
two directions is possible. For each assignment either physical wiring is
possible. A calibration record depends only on that wiring. A port record
is a function of the two physical latch bits at the deadline. One fixed
decoder sees both records, with no intermediate read.

For distinct times, recovery requires three things. Exactly one pulse must
have registered. The port record must distinguish the two singleton latch
patterns. The calibration must distinguish the two wirings. Each condition
removes a distinct collision, and together they suffice. A tie known from
the promise has the constant equality answer. The same two latch bits, when
the unordered pair is unknown, need not certify a tie.
-/

namespace Thalion.PulseObstruction

open PulseWindow
open PulseCalibration (Flags receipt portDecode portDecode_correct)

universe u v w
variable {α : Type u} [LE α] [LT α] [Min α] [Max α] [OrderLaws α]
  [DecidableRel (α := α) (· ≤ ·)] [DecidableRel (α := α) (· < ·)] {κ : Type v} {β : Type w}

/-- Both assignments of the candidate times at a particular wiring. -/
def CorrectAt (p m D : α) (port : Flags → β) (swap : Bool) (read : β → Ordering) : Prop :=
  read (port (receipt swap p m D)) = sign p m ∧
  read (port (receipt swap m p D)) = sign m p

/-- One joint decoder works for both assignments and both wirings. -/
def PairRecovers (p m D : α) (cal : Bool → κ) (port : Flags → β) : Prop :=
  ∃ read : κ → β → Ordering, ∀ swap, CorrectAt p m D port swap (read (cal swap))

/-- The necessary distinction at the readout after exactly one pulse arrives. -/
def SeesPort (port : Flags → β) : Prop := port (true, false) ≠ port (false, true)

def count (latches : Flags) : Nat := latches.1.toNat + latches.2.toNat

omit [LT α] [Min α] [Max α] [OrderLaws α] [DecidableRel (α := α) (· < ·)] in
theorem receipt_swap (swap : Bool) (p m D : α) :
    receipt swap m p D = ((receipt swap p m D).2, (receipt swap p m D).1) := by
  cases swap <;> rfl

omit [DecidableRel (α := α) (· < ·)] in
private theorem flags_equal {p m D : α} (outside : ¬window p m D) :
    registered p D = registered m D := by
  by_cases h : registered p D = registered m D
  · exact h
  · exact False.elim (outside ((one_iff_window p m D).mp h))

omit [DecidableRel (α := α) (· < ·)] in
theorem same_receipt_iff_outside (swap : Bool) (p m D : α) :
    receipt swap p m D = receipt swap m p D ↔ ¬window p m D := by
  constructor
  · intro eq inside
    exact (PulseCalibration.receipt_ne_iff_window swap _ _ _).mpr inside
      (congrArg Prod.fst (eq.trans (receipt_swap swap p m D)))
  · intro outside
    unfold receipt
    rw [flags_equal outside]

theorem distinguished {p m D : α} (hn : p ≠ m) (port : Flags → β)
    (swap : Bool) (read : β → Ordering) (ok : CorrectAt p m D port swap read) :
    port (receipt swap p m D) ≠ port (receipt swap m p D) :=
  fun eq => sign_swap_ne hn (ok.1.symm.trans ((congrArg read eq).trans ok.2))

/-- Even at a known wiring and with the entire terminal latch record,
the two strict orders coincide outside the window. -/
theorem outside_window_impossible {p m D : α} (hn : p ≠ m) (outside : ¬window p m D)
    (port : Flags → β) (swap : Bool) (read : β → Ordering) :
    ¬ CorrectAt p m D port swap read :=
  fun ok => distinguished hn port swap read ok
    (congrArg port ((same_receipt_iff_outside swap p m D).mpr outside))

/-- A strict pair outside the window also gives the same physical latch
record as an equal-time pair. This collision concerns an unpromised tie. -/
theorem outside_tie_collision {p m D : α} (hn : p ≠ m) (outside : ¬window p m D)
    (swap : Bool) :
    receipt swap p m D = receipt swap p p D ∧ sign p m ≠ sign p p := by
  constructor
  · unfold receipt
    rw [flags_equal outside]
  · rw [sign_tie]
    by_cases h : p < m
    · rw [sign, if_pos h]
      intro impossible
      cases impossible
    by_cases k : m < p
    · rw [sign, if_neg h, if_pos k]
      intro impossible
      cases impossible
    apply False.elim
    apply sign_swap_ne hn
    unfold sign
    rw [if_neg h, if_neg k, if_neg k, if_neg h]

/-- Any port-symmetric record gives the same result at both assignments.
The decoder may already have been calibrated for the actual wiring. -/
theorem symmetric_impossible {p m D : α} (hn : p ≠ m) (port : Flags → β)
    (sym : ∀ i j : Bool, port (i, j) = port (j, i))
    (swap : Bool) (read : β → Ordering) : ¬ CorrectAt p m D port swap read := by
  intro ok
  apply distinguished hn port swap read ok
  rw [receipt_swap swap p m D]
  exact sym _ _

theorem count_impossible {p m D : α} (hn : p ≠ m) (swap : Bool) (read : Nat → Ordering) :
    ¬ CorrectAt p m D count swap read :=
  symmetric_impossible hn count (fun i j => Nat.add_comm i.toNat j.toNat) swap read

/-- A wiring change combined with an order change preserves both physical latches. -/
theorem needs_calibration {p m D : α} (hn : p ≠ m) (cal : Bool → κ) (port : Flags → β)
    (ok : PairRecovers p m D cal port) : cal false ≠ cal true := by
  obtain ⟨read, ok⟩ := ok
  intro collision
  apply sign_swap_ne hn
  calc
    sign p m = read (cal false) (port (receipt false p m D)) := (ok false).1.symm
    _ = read (cal true) (port (receipt true m p D)) :=
      congrArg (fun key => read key (port (receipt false p m D))) collision
    _ = sign m p := (ok true).2

theorem needs_window {p m D : α} (hn : p ≠ m) (port : Flags → β)
    (swap : Bool) (read : β → Ordering) (ok : CorrectAt p m D port swap read) :
    window p m D := by
  apply (one_iff_window p m D).mp
  intro h
  apply distinguished hn port swap read ok
  unfold receipt
  rw [h]

theorem needs_port {p m D : α} (hn : p ≠ m) (port : Flags → β)
    (swap : Bool) (read : β → Ordering) (ok : CorrectAt p m D port swap read) :
    SeesPort port := by
  intro same
  apply symmetric_impossible hn port _ swap read ok
  intro i j
  cases i <;> cases j
  · rfl
  · exact same.symm
  · exact same
  · rfl

/-- From a singleton, recover the first physical latch from any summary that
separates the singleton patterns. -/
theorem singletonSummary [DecidableEq β] (port : Flags → β) (sees : SeesPort port)
    (l : Flags) (ne : l.1 ≠ l.2) :
    (if port l = port (true,false) then true else false) = l.1 := by
  rcases l with ⟨i,j⟩
  cases i <;> cases j
  · exact False.elim (ne rfl)
  · exact if_neg (Ne.symm sees)
  · exact if_pos rfl
  · exact False.elim (ne rfl)

/-- A decoder for all deadlines and both orderings. It uses only the two summaries. -/
def summaryDecode [DecidableEq κ] [DecidableEq β] (cal : Bool → κ) (port : Flags → β)
    (key : κ) (l : β) : Ordering :=
  portDecode (if key = cal true then true else false)
    (if l = port (true,false) then true else false)

theorem summaryDecode_correct [DecidableEq κ] [DecidableEq β]
    (cal : Bool → κ) (port : Flags → β) (hc : cal false ≠ cal true) (hp : SeesPort port)
    (swap : Bool) {p m D : α} (inside : window p m D) :
    summaryDecode cal port (cal swap) (port (receipt swap p m D)) = sign p m := by
  have hs : (if cal swap = cal true then true else false) = swap := by
    cases swap
    · exact if_neg hc
    · exact if_pos rfl
  unfold summaryDecode
  have ne := (PulseCalibration.receipt_ne_iff_window swap _ _ _).mpr inside
  rw [hs, singletonSummary port hp _ ne]
  exact portDecode_correct swap inside

omit [Min α] [Max α] [OrderLaws α] in
/-- An equal-time promise gives the same target under either ordering. -/
theorem tie_recovers (p D : α) (cal : Bool → κ) (port : Flags → β) :
    PairRecovers p p D cal port :=
  ⟨fun _ _ => sign p p, fun _ => ⟨rfl,rfl⟩⟩

theorem strictPairRecovery_iff [DecidableEq κ] [DecidableEq β] {p m : α} (D : α)
    (hn : p ≠ m) (cal : Bool → κ) (port : Flags → β) :
    PairRecovers p m D cal port ↔ window p m D ∧ cal false ≠ cal true ∧ SeesPort port := by
  constructor
  · intro h
    have hc := needs_calibration hn cal port h
    obtain ⟨read, ok⟩ := h
    exact ⟨needs_window hn port false _ (ok false), hc, needs_port hn port false _ (ok false)⟩
  · rintro ⟨hw, hc, hp⟩
    have hw' := PulseCalibration.window_swapped hw
    exact ⟨summaryDecode cal port, fun swap =>
      ⟨summaryDecode_correct cal port hc hp swap hw, summaryDecode_correct cal port hc hp swap hw'⟩⟩

theorem pairRecovery_iff [DecidableEq α] [DecidableEq κ] [DecidableEq β]
    (p m D : α) (cal : Bool → κ) (port : Flags → β) :
    PairRecovers p m D cal port ↔
      p = m ∨ (window p m D ∧ cal false ≠ cal true ∧ SeesPort port) := by
  by_cases h : p = m
  · cases h
    exact ⟨fun _ => Or.inl rfl, fun _ => tie_recovers p D cal port⟩
  · refine (strictPairRecovery_iff D h cal port).trans ?_
    exact ⟨Or.inr, fun cases' => cases'.elim (fun heq => (h heq).elim) id⟩

theorem fullReceipt_iff [DecidableEq κ] {p m : α} (D : α) (hn : p ≠ m) (cal : Bool → κ) :
    PairRecovers p m D cal id ↔ window p m D ∧ cal false ≠ cal true := by
  refine (strictPairRecovery_iff D hn cal id).trans ?_
  have hs : SeesPort id := fun h => Bool.false_ne_true (congrArg Prod.snd h)
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,hs⟩⟩

end Thalion.PulseObstruction
