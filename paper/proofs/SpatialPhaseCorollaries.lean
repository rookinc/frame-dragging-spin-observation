import Thalion.FrameSpinNative

/-!
Additional paper corollaries, typechecked against the main extension. Since
T inverse is T cubed, any signed word in this generator is represented by a
nonnegative step count.
-/
namespace Thalion.SpatialPhaseCorollaries
open G9000Clock (Pair T deck exchange_four exchange_sq)
open FrameSpinObservation (quarter)
open FrameSpinObservation.Spatial (phase spatial_intertwines deck_phase_changes)
open AlternatingClock (iter iter_map)

/-- Relative weights coming from this chart depend only on the lifted
endpoints. The equality is for one common prepared starting point. -/
theorem common_lifted_endpoints (p : Pair) (m n : Nat)
    (same : iter T m p = iter T n p) :
    iter quarter m (phase p) = iter quarter n (phase p) :=
  (iter_map T quarter phase spatial_intertwines m p).symm.trans
    ((congrArg phase same).trans (iter_map T quarter phase spatial_intertwines n p))

theorem lifted_loop (p : Pair) (n : Nat) (returns : iter T n p = p) :
    iter quarter n (phase p) = phase p :=
  common_lifted_endpoints p n 0 returns

/-- Two steps return to the same quotient observation but give a different
lifted phase, for every deck-invariant observation admitted here. -/
theorem projected_two_steps {O : Type _} (obs : Pair → O) (inv : ∀ p, obs (deck p) = obs p)
    (p : Pair) : obs (iter T 2 p) = obs p ∧ phase (iter T 2 p) ≠ phase p := by
  change obs (T (T p)) = obs p ∧ phase (T (T p)) ≠ phase p
  rw [exchange_sq]
  exact ⟨inv p, deck_phase_changes p⟩

/-- This supplement consults only numeric row labels for p and its deck mate.
It does not calculate a phase or search for a model matching a desired answer. -/
def firstOfMate (p : Pair) : Bool :=
  decide (FrameSpinObservation.Spatial.rank p < FrameSpinObservation.Spatial.rank (deck p))

theorem rank_bit_flips (p : Pair) : firstOfMate (deck p) = !(firstOfMate p) := by
  unfold firstOfMate
  rw [G9000Clock.deck_sq]
  have unequal : FrameSpinObservation.Spatial.rank p ≠ FrameSpinObservation.Spatial.rank (deck p) :=
    fun h => G9000Clock.deck_ne p (FrameSpinObservation.Spatial.rank_injective p (deck p) h).symm
  by_cases lt : FrameSpinObservation.Spatial.rank p < FrameSpinObservation.Spatial.rank (deck p)
  · have gt : ¬ FrameSpinObservation.Spatial.rank (deck p) < FrameSpinObservation.Spatial.rank p := by omega
    simp [lt,gt]
  · have gt : FrameSpinObservation.Spatial.rank (deck p) < FrameSpinObservation.Spatial.rank p := by omega
    simp [lt,gt]

/-- A bit computable from pair labels alone is sufficient for the target. -/
theorem row_bit_suffices {O : Type _} (obs : Pair → O)
    (bound : ∀ p q, obs p = obs q → p = q ∨ deck p = q) :
    Distinction.FactorsThroughImage (fun p => (obs p, firstOfMate p)) phase := by
  apply (Distinction.fiberConstant_iff_factorsThroughImage _ _).mp
  intro p q eq
  rcases bound p q (congrArg Prod.fst eq) with same | mate
  · rw [same]
  · subst q
    have h : firstOfMate p = firstOfMate (deck p) := congrArg (fun z : O × Bool => z.2) eq
    rw [rank_bit_flips] at h
    have diff (b : Bool) : b ≠ !b := by cases b <;> decide
    exact False.elim (diff _ h)

#print axioms common_lifted_endpoints
#print axioms lifted_loop
#print axioms projected_two_steps
#print axioms rank_bit_flips
#print axioms row_bit_suffices
end Thalion.SpatialPhaseCorollaries
