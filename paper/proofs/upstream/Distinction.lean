import Std

/-!
# Observation and factorization

An observer identifies precisely the states with equal readouts.  A function
descends to the actual observation image exactly when it is constant on those
fibers.  Using the image avoids imposing values at observations that never occur,
including when the source type is empty.
-/

universe u v w z

namespace Thalion.Distinction

def Indistinguishable {X : Type u} {O : Type v}
    (observe : X → O) (x y : X) : Prop :=
  observe x = observe y

theorem indistinguishable_refl {X : Type u} {O : Type v}
    (observe : X → O) (x : X) : Indistinguishable observe x x :=
  rfl

theorem indistinguishable_symm {X : Type u} {O : Type v}
    {observe : X → O} {x y : X}
    (h : Indistinguishable observe x y) : Indistinguishable observe y x :=
  h.symm

theorem indistinguishable_trans {X : Type u} {O : Type v}
    {observe : X → O} {x y q : X}
    (hxy : Indistinguishable observe x y)
    (hyq : Indistinguishable observe y q) : Indistinguishable observe x q :=
  hxy.trans hyq

/-- Only observations that actually arise from a source state. -/
def ObservationImage {X : Type u} {O : Type v} (observe : X → O) :=
  { value : O // ∃ x, observe x = value }

def observeImage {X : Type u} {O : Type v}
    (observe : X → O) (x : X) : ObservationImage observe :=
  ⟨observe x, ⟨x, rfl⟩⟩

def FiberConstant {X : Type u} {O : Type v} {Y : Type w}
    (observe : X → O) (f : X → Y) : Prop :=
  ∀ x y, observe x = observe y → f x = f y

def FactorsThroughImage {X : Type u} {O : Type v} {Y : Type w}
    (observe : X → O) (f : X → Y) : Prop :=
  ∃ lift : ObservationImage observe → Y,
    ∀ x, lift (observeImage observe x) = f x

/-- Choice selects image witnesses; no inhabitance hypothesis on X or Y is used. -/
theorem fiberConstant_iff_factorsThroughImage
    {X : Type u} {O : Type v} {Y : Type w}
    (observe : X → O) (f : X → Y) :
    FiberConstant observe f ↔ FactorsThroughImage observe f := by
  constructor
  · intro constant
    classical
    refine ⟨fun value => f (Classical.choose value.property), ?_⟩
    intro x
    exact constant _ _ (Classical.choose_spec (observeImage observe x).property)
  · intro factors
    cases factors with
    | intro lift correct =>
      intro x y same
      have imageSame : observeImage observe x = observeImage observe y :=
        Subtype.ext same
      calc
        f x = lift (observeImage observe x) := (correct x).symm
        _ = lift (observeImage observe y) := congrArg lift imageSame
        _ = f y := correct y

/-- Adding a readout intersects the two original indistinguishability relations. -/
theorem joint_observation_iff {X : Type u} {O : Type v} {D : Type z}
    (observe : X → O) (extra : X → D) (x y : X) :
    Indistinguishable (fun q => (observe q, extra q)) x y ↔
      Indistinguishable observe x y ∧ Indistinguishable extra x y := by
  constructor
  · intro same
    exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
  · intro both
    exact Prod.ext both.1 both.2

end Thalion.Distinction
