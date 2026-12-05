import Thalion.FrameSpinObservation

/-!
A static phase coordinate for the pinned native spatial exchange T. Native
integer vertex labels choose one origin in each four-cycle. The coordinate
requires access to the spatial pair in this reference. The deck quotient
cannot read it.
-/
namespace Thalion.FrameSpinObservation
namespace Spatial
open G9000Clock (Pair T deck exchange_sq exchange_four deck_ne)

/-- Row-major index of the pinned spatial pair enumeration. -/
def rank (p : Pair) : Nat := 60*p.1.val+p.2.val

theorem rank_injective (p q : Pair) (eq : rank p = rank q) : p = q := by
  have h := p.2.isLt
  have k := q.2.isLt
  unfold rank at eq
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Encode displacement forward from the least indexed site in the orbit. -/
def select (a b c d : Nat) : Thalion.State :=
  if a < b ∧ a < c ∧ a < d then (false,false)
  else if b < c ∧ b < d ∧ b < a then (true,true)
  else if c < d ∧ c < a ∧ c < b then (false,true)
  else (true,false)

theorem select_step (a b c d : Nat)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    select b c d a = Thalion.r (select a b c d) := by
  by_cases h₀ : a < b ∧ a < c ∧ a < d
  · have h₁ : ¬ (b < c ∧ b < d ∧ b < a) := by omega
    have h₂ : ¬ (c < d ∧ c < a ∧ c < b) := by omega
    have h₃ : ¬ (d < a ∧ d < b ∧ d < c) := by omega
    simp only [select, if_pos h₀, if_neg h₁, if_neg h₂, if_neg h₃]
    rfl
  by_cases h₁ : b < c ∧ b < d ∧ b < a
  · simp only [select, if_neg h₀, if_pos h₁]
    rfl
  by_cases h₂ : c < d ∧ c < a ∧ c < b
  · simp only [select, if_neg h₀, if_neg h₁, if_pos h₂]
    rfl
  have h₃ : d < a ∧ d < b ∧ d < c := by omega
  simp only [select, if_neg h₀, if_neg h₁, if_neg h₂, if_pos h₃]
  rfl

theorem no_one_step (p : Pair) : p ≠ T p := by
  intro h
  exact deck_ne p ((exchange_sq p).symm.trans ((congrArg T h.symm).trans h.symm))

theorem no_two_steps (p : Pair) : p ≠ T (T p) := fun h => deck_ne p ((exchange_sq p).symm.trans h.symm)
theorem no_three_steps (p : Pair) : p ≠ T (T (T p)) := fun h =>
  no_one_step p ((congrArg T h).trans (exchange_four p)).symm

def phaseState (p : Pair) := select (rank p) (rank (T p)) (rank (T (T p))) (rank (T (T (T p))))
def phase (p : Pair) := phi (phaseState p)

theorem spatial_turn (p : Pair) : phaseState (T p) = Thalion.r (phaseState p) := by
  unfold phaseState
  rw [exchange_four]
  have inj {a b : Pair} (h : a ≠ b) : rank a ≠ rank b := fun e => h (rank_injective a b e)
  exact select_step _ _ _ _ (inj (no_one_step p)) (inj (no_two_steps p)) (inj (no_three_steps p))
    (inj (no_one_step (T p))) (inj (no_two_steps (T p))) (inj (no_one_step (T (T p))))

theorem spatial_intertwines (p : Pair) : phase (T p) = quarter (phase p) :=
  (congrArg phi (spatial_turn p)).trans (turn_intertwines _)

theorem deck_phase (p : Pair) : phase (deck p) = quarter (quarter (phase p)) := by
  rw [← exchange_sq, spatial_intertwines, spatial_intertwines]

theorem deck_phase_changes (p : Pair) : phase (deck p) ≠ phase p := by
  rw [deck_phase]
  unfold phase
  rcases phaseState p with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem no_deck_invariant_read {O : Type _} (obs : Pair → O)
    (blind : ∀ p, obs (deck p) = obs p) (p : Pair) :
    ¬ Distinction.FactorsThroughImage obs phase := by
  intro dec
  exact deck_phase_changes p
    ((Distinction.fiberConstant_iff_factorsThroughImage _ _).mpr dec (deck p) p (blind p))

/-- The second phase digit changes sign under the concrete deck mate. -/
theorem deck_bit (p : Pair) : (phaseState (deck p)).2 = !(phaseState p).2 := by
  rw [← exchange_sq, spatial_turn, spatial_turn, ← Thalion.a_eq_r_square]
  rfl

/-- If no observation fiber is larger than a deck pair, one supplied bit
resolves all remaining ambiguities. Acquiring this bit is an explicit access
assumption. With deck invariance, the preceding theorem rules out zero bits. -/
theorem one_bit_for_deck_pairs {O : Type _} (obs : Pair → O)
    (bound : ∀ p q, obs p = obs q → p = q ∨ deck p = q) :
    Distinction.FactorsThroughImage (fun p => (obs p, (phaseState p).2)) phase := by
  apply (Distinction.fiberConstant_iff_factorsThroughImage _ _).mp
  intro p q h
  rcases bound p q (congrArg Prod.fst h) with same | mate
  · rw [same]
  · subst q
    have eq : (phaseState p).2 = (phaseState (deck p)).2 := congrArg (fun z : O × Bool => z.2) h
    rw [deck_bit] at eq
    have diff (b : Bool) : b ≠ !b := by cases b <;> decide
    exact False.elim (diff _ eq)

end Spatial
end Thalion.FrameSpinObservation
