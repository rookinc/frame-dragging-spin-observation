import Thalion.G9000Clock
import Thalion.Distinction

/-!
# Transport and records

A path is a composite of reversible admitted edges. A fiber is just a type;
no space-time, connection, quantum instrument or sampling independence is
implicit. The exact signed coordinate comparison at the end is for the
registered four-state machine and one decorated G9000 walk.
-/
namespace Thalion.FrameSpinObservation
universe u v w
open Distinction

structure Reversible (A : Type u) (B : Type v) where
  f : A → B
  b : B → A
  bf : ∀ a, b (f a) = a
  fb : ∀ b', f (b b') = b'

namespace Reversible
def opposite {A B : Type _} (t : Reversible A B) : Reversible B A :=
  ⟨t.b, t.f, t.fb, t.bf⟩
def idStep (A : Type _) : Reversible A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def thenStep {A B C : Type _} (t : Reversible A B) (s : Reversible B C) :
    Reversible A C where
  f a := s.f (t.f a)
  b c := t.b (s.b c)
  bf a := (congrArg t.b (s.bf (t.f a))).trans (t.bf a)
  fb c := (congrArg s.f (t.fb (s.b c))).trans (s.fb c)
end Reversible

/-- Formal paths using only the admitted generators, inverses and composition. -/
inductive Path {V : Type u} (Edge : V → V → Type v) : V → V → Type (max u v) where
  | stay (x) : Path Edge x x
  | step {x y} (e : Edge x y) : Path Edge x y
  | back {x y} (e : Edge x y) : Path Edge y x
  | join {x y z} : Path Edge x y → Path Edge y z → Path Edge x z
namespace Path
variable {V : Type u} {E : V → V → Type v} {x y : V}
def reverse : {x y : V} → Path E x y → Path E y x
  | _, _, .stay v => .stay v
  | _, _, .step e => .back e
  | _, _, .back e => .step e
  | _, _, .join p q => .join q.reverse p.reverse

def transport (F : V → Type w) (T : ∀ {a b}, E a b → Reversible (F a) (F b)) :
    {x y : V} → Path E x y → Reversible (F x) (F y)
  | _, _, .stay a => Reversible.idStep (F a)
  | _, _, .step e => T e
  | _, _, .back e => (T e).opposite
  | _, _, .join p q => (p.transport F T).thenStep (q.transport F T)

theorem reverse_transport (F : V → Type w) (T : ∀ {a b}, E a b → Reversible (F a) (F b))
    (p : Path E x y) : (p.reverse.transport F T).f = (p.transport F T).b := by
  induction p with
  | stay => rfl
  | step => rfl
  | back => rfl
  | join p q ihp ihq =>
    funext s
    exact (congrFun ihp _).trans (congrArg (p.transport F T).b (congrFun ihq s))
end Path

theorem reversal_iff {A : Type _} (h : Reversible A A) (s : A) :
    h.f s ≠ h.b s ↔ h.f (h.f s) ≠ s := by
  constructor
  · intro different same
    apply different
    exact (h.bf (h.f s)).symm.trans (congrArg h.b same)
  · intro different same
    exact different ((congrArg h.f same).trans (h.fb s))

theorem involution_readout {A O : Type _} (h : Reversible A A) (obs : A → O)
    (sq : ∀ s, h.f (h.f s) = s) (s : A) : obs (h.f s) = obs (h.b s) := by
  exact congrArg obs ((h.bf (h.f s)).symm.trans (congrArg h.b (sq s)))

/-- An intertwiner sends involutive source states into the fixed points of the
target square. Thus a fixed-point-free square excludes even a noninjective map
on any nonempty source. -/
theorem square_constraint {A B : Type _} (t : A → A) (r' : B → B) (phi : A → B)
    (eqv : ∀ a, phi (t a) = r' (phi a)) (s : A) (sq : t (t s) = s) :
    r' (r' (phi s)) = phi s := by
  rw [← eqv, ← eqv, sq]

/-- A candidate base-fiber map, transported along chosen reference paths,
intertwines an edge iff it intertwines its closed comparison at the root.
The two path identifications are specified separately for source and target. -/
theorem reference_edge_iff {A X Y B U V : Type _}
    (px : Reversible A X) (py : Reversible A Y)
    (qx : Reversible B U) (qy : Reversible B V)
    (t : X → Y) (r' : U → V) (k : A → B) :
    (∀ x, qy.f (k (py.b (t x))) = r' (qx.f (k (px.b x)))) ↔
    (∀ a, k (py.b (t (px.f a))) = qy.b (r' (qx.f (k a)))) := by
  constructor
  · intro h a
    have z := congrArg qy.b (h (px.f a))
    rwa [qy.bf, px.bf] at z
  · intro h x
    have z := congrArg qy.f (h (px.b x))
    rwa [px.fb, qy.fb] at z

/-- Each answer in the fiber over o has at least one admitted preimage. -/
def AnswersAt {X O Z : Type _} (obs : X → O) (m : X → Z) (o : O) :=
  {z : Z // ∃ x, obs x = o ∧ m x = z}

/-- Exactly the reference alphabets admitting a global supplement. The
per-fiber embeddings may be chosen freely. No physical encoder is asserted. -/
theorem supplemental_iff_embeddings {X O Z K : Type _} (obs : X → O) (m : X → Z) :
    (∃ enc : X → K, FactorsThroughImage (fun x => (obs x, enc x)) m) ↔
    (∀ o, ∃ code : AnswersAt obs m o → K, ∀ a b, code a = code b → a = b) := by
  classical
  constructor
  · rintro ⟨enc, ok⟩ o
    let rep := fun a : AnswersAt obs m o => Classical.choose a.property
    have repOK (a : AnswersAt obs m o) : obs (rep a) = o ∧ m (rep a) = a.val :=
      Classical.choose_spec a.property
    refine ⟨fun a => enc (rep a), ?_⟩
    intro a b same
    apply Subtype.ext
    have fiber := (fiberConstant_iff_factorsThroughImage _ _).mpr ok
    exact (repOK a).2.symm.trans ((fiber _ _
      (Prod.ext ((repOK a).1.trans (repOK b).1.symm) same)).trans (repOK b).2)
  · intro h
    let code := fun o => Classical.choose (h o)
    let witness := fun x => (⟨m x, x, rfl, rfl⟩ : AnswersAt obs m (obs x))
    refine ⟨fun x => code (obs x) (witness x), (fiberConstant_iff_factorsThroughImage _ _).mp ?_⟩
    intro x y both
    have p : obs x = obs y := congrArg Prod.fst both
    have q : code (obs x) (witness x) = code (obs y) (witness y) := congrArg Prod.snd both
    let y' : AnswersAt obs m (obs x) := ⟨m y, y, p.symm, rfl⟩
    have castCode (o₁ o₂ : O) (e : o₁ = o₂) (a : AnswersAt obs m o₁)
        (b : AnswersAt obs m o₂) (eq : a.val = b.val) : code o₁ a = code o₂ b := by
      subst o₂
      exact congrArg _ (Subtype.ext eq)
    exact congrArg Subtype.val ((Classical.choose_spec (h (obs x))) (witness x) y'
      (q.trans (castCode _ _ p y' (witness y) rfl).symm))

/-- Positive weights give the possible complete transcripts. Probabilities may
be rational with common denominator, or only support may have been supplied. -/
def Supported {X O : Type _} (weight : X → O → Nat) :=
  {p : X × O // 0 < weight p.1 p.2}

theorem transcript_recovery_iff {X O Z : Type _} (w : X → O → Nat) (m : X → Z) :
    FactorsThroughImage (fun p : Supported w => p.val.2) (fun p => m p.val.1) ↔
    ∀ x y o, 0 < w x o → 0 < w y o → m x = m y := by
  rw [← fiberConstant_iff_factorsThroughImage]
  constructor
  · intro h x y o hx hy
    exact h ⟨(x,o),hx⟩ ⟨(y,o),hy⟩ rfl
  · intro h a b same
    apply h a.val.1 b.val.1 a.val.2 a.property
    change a.val.2 = b.val.2 at same
    rw [same]
    exact b.property

theorem equal_law_obstruction {X O Z : Type _} (w : X → O → Nat) (m : X → Z)
    (x y : X) (equal : ∀ o, w x o = w y o) (sample : ∃ o, 0 < w x o)
    (diff : m x ≠ m y) : ¬ FactorsThroughImage
    (fun p : Supported w => p.val.2) (fun p => m p.val.1) := by
  intro dec
  obtain ⟨o, alive⟩ := sample
  have hy : 0 < w y o := (equal o) ▸ alive
  exact diff ((transcript_recovery_iff w m).mp dec x y o alive hy)

/-- The list enumerates a finite transcript space. Equal integer mass functions
have equal event masses for every test. A common positive normalizer then
gives equal probabilities. This also permits a list of full joint histories. -/
def eventMass {O : Type _} (w : O → Nat) (test : O → Bool) : List O → Nat
  | [] => 0
  | o :: rest => (if test o then w o else 0) + eventMass w test rest

theorem equal_event_mass {O : Type _} (w v : O → Nat) (eqv : ∀ o, w o = v o)
    (test : O → Bool) (outcomes : List O) : eventMass w test outcomes = eventMass v test outcomes :=
  congrArg (fun p => eventMass p test outcomes) (funext eqv)

/-- Four Gaussian integer units, with the fixed convention 1,i,-1,-i. -/
def phi : Thalion.State → Int × Int
  | (false,false) => (1,0)
  | (true,false) => (0,1)
  | (false,true) => (-1,0)
  | (true,true) => (0,-1)

def quarter (z : Int × Int) : Int × Int := (-z.2,z.1)
def bar (z : Int × Int) : Int × Int := (z.1,-z.2)

theorem turn_intertwines (s : Thalion.State) : phi (Thalion.r s) = quarter (phi s) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem reflection_intertwines (s : Thalion.State) : phi (Thalion.j s) = bar (phi s) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- Reversing one turn is distinguishable on the complete state but the
one-bit visible readout erases it. Three turns implement the inverse. -/
theorem registered_reversal (s : Thalion.State) :
    Thalion.r s ≠ Thalion.r (Thalion.r (Thalion.r s)) ∧
    Thalion.visible (Thalion.r s) = Thalion.visible (Thalion.r (Thalion.r (Thalion.r s))) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- Every equivariant map from an involutive generator to quarter-turn rotation
of the integer plane has zero image. No linearity or injection is assumed. -/
theorem involution_to_quarter_zero {A : Type _} (t : A → A) (p : A → Int × Int)
    (sq : ∀ s, t (t s) = s) (compat : ∀ s, p (t s) = quarter (p s)) (s : A) :
    p s = (0,0) := by
  have fixed := square_constraint t quarter p compat s (sq s)
  rcases hv : p s with ⟨x,y⟩
  rw [hv] at fixed
  have hx : -x = x := congrArg Prod.fst fixed
  have hy : -y = y := congrArg Prod.snd fixed
  have zx : x = 0 := by omega
  have zy : y = 0 := by omega
  rw [zx,zy]

def decoratedPhi (x : G9000Clock.State × Bool) :=
  phi (AlternatingClock.digits G9000Clock.color x)

theorem g9000_intertwines (x : G9000Clock.State × Bool) :
    decoratedPhi (AlternatingClock.advance G9000Clock.F
      (AlternatingClock.carry G9000Clock.color) x) = quarter (decoratedPhi x) :=
  (congrArg phi (AlternatingClock.digits_step _ _ G9000Clock.color_alternates x)).trans
    (turn_intertwines _)

/-- Squared integer norm of r+z. This is a detector model added to the code. -/
def intensity (ref z : Int × Int) :=
  (ref.1+z.1)*(ref.1+z.1) + (ref.2+z.2)*(ref.2+z.2)

theorem quarter_invariant (ref z : Int × Int) :
    intensity (quarter ref) (quarter z) = intensity ref z := by
  rcases ref with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  simp [intensity, quarter, ← Int.neg_add, Int.add_comm]

/-- Gaussian integer instance of the real-part polarization identity. -/
theorem signed_reference_identity (a b c d : Int) :
    intensity (a,b) (c,d) - intensity (a,b) (-c,-d) = 4*(a*c+b*d) := by
  simp only [intensity, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_comm c a, Int.mul_comm d b]
  omega

theorem real_reference_collision :
    intensity (1,0) (phi (true,false)) = intensity (1,0) (phi (true,true)) ∧
    phi (true,false) ≠ phi (true,true) := by decide

theorem axial_reference_noninjective (r : Thalion.State) :
    ∃ s t, s ≠ t ∧ intensity (phi r) (phi s) = intensity (phi r) (phi t) := by
  rcases r with ⟨x,y⟩
  cases x <;> cases y
  · exact ⟨(true,false),(true,true),by decide,rfl⟩
  · exact ⟨(true,false),(true,true),by decide,rfl⟩
  · exact ⟨(false,false),(false,true),by decide,rfl⟩
  · exact ⟨(false,false),(false,true),by decide,rfl⟩

theorem two_axial_references (s t : Thalion.State)
    (re : intensity (1,0) (phi s) = intensity (1,0) (phi t))
    (im : intensity (0,1) (phi s) = intensity (0,1) (phi t)) : s = t := by
  rcases s with ⟨a,b⟩; rcases t with ⟨c,d⟩
  revert re im
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem off_axis_reference (s t : Thalion.State)
    (known : intensity (1,2) (phi s) = intensity (1,2) (phi t)) : s = t := by
  rcases s with ⟨a,b⟩; rcases t with ⟨c,d⟩
  revert known
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Thalion.FrameSpinObservation
