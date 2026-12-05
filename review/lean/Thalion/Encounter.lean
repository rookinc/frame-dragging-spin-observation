import Thalion.Distinction

/-!
# A finite encounter witness

The source is Bool × Bool, with one visible and one retained coordinate.  Local
words preserve visible indistinguishability.  The declared joint XOR encounter
has additional access to the sender's retained bit and is an involution.
This is the finite toy model, not a formalization of native coupling matrices.
-/

namespace Thalion

open Distinction

abbrev State := Bool × Bool

def visible (state : State) : Bool := state.1
def retained (state : State) : Bool := state.2

def r (state : State) : State :=
  (!state.1, Bool.xor state.2 state.1)

def j (state : State) : State :=
  (state.1, Bool.xor state.2 state.1)

def a (state : State) : State :=
  (state.1, !state.2)

theorem r_four (state : State) : r (r (r (r state))) = state := by
  cases state with
  | mk v t => cases v <;> cases t <;> rfl

theorem j_twice (state : State) : j (j state) = state := by
  cases state with
  | mk v t => cases v <;> cases t <;> rfl

theorem a_eq_r_square (state : State) : a state = r (r state) := by
  cases state with
  | mk v t => cases v <;> cases t <;> rfl

theorem dihedral_relation (state : State) :
    j (r (j state)) = r (r (r state)) := by
  cases state with
  | mk v t => cases v <;> cases t <;> rfl

theorem r_visible (state : State) : visible (r state) = !(visible state) := rfl
theorem j_visible (state : State) : visible (j state) = visible state := rfl
theorem a_invisible (state : State) : visible (a state) = visible state := rfl

theorem invisible_distinction :
    ∃ left right : State,
      left ≠ right ∧ Indistinguishable visible left right := by
  refine ⟨(false, false), (false, true), ?_, rfl⟩
  intro same
  have differentBits : false = true := congrArg Prod.snd same
  cases differentBits

inductive LocalInput where
  | turn
  | reflect
  deriving DecidableEq, Repr

def localStep (input : LocalInput) (state : State) : State :=
  match input with
  | .turn => r state
  | .reflect => j state

def runHistory (state : State) (history : List LocalInput) : State :=
  match history with
  | [] => state
  | input :: rest => runHistory (localStep input state) rest

theorem local_step_blind (input : LocalInput) (left right : State)
    (same : Indistinguishable visible left right) :
    Indistinguishable visible (localStep input left) (localStep input right) := by
  cases input with
  | turn => exact congrArg Bool.not same
  | reflect => exact same

/-- Common local words cannot expose the retained distinction through visible. -/
theorem local_word_blind (history : List LocalInput) (left right : State)
    (same : Indistinguishable visible left right) :
    Indistinguishable visible (runHistory left history) (runHistory right history) := by
  induction history generalizing left right with
  | nil => exact same
  | cons input rest ih =>
    exact ih _ _ (local_step_blind input left right same)

/-- The sender is retained; its retained bit toggles the receiver's visible bit. -/
def couple (pair : State × State) : State × State :=
  (pair.1, (Bool.xor pair.2.1 pair.1.2, pair.2.2))

theorem couple_preserves_sender (pair : State × State) :
    (couple pair).1 = pair.1 := rfl

theorem couple_involutive (pair : State × State) : couple (couple pair) = pair := by
  cases pair with
  | mk sender receiver =>
    cases sender with
    | mk va ta =>
      cases receiver with
      | mk vb tb => cases ta <;> cases vb <;> rfl

theorem ready_receiver_reads_retained (sender : State) (receiverRetained : Bool) :
    visible (couple (sender, (false, receiverRetained))).2 = retained sender := by
  cases sender with
  | mk v t => cases t <;> rfl

theorem ready_receiver_distinguishes :
    visible (couple ((false, false), (false, false))).2 ≠
      visible (couple ((false, true), (false, false))).2 := by
  decide

end Thalion
