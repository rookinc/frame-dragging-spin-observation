import Thalion.G9000Geometry
import Thalion.AlternatingClock

/-!
The general alternating clock specializes to the native five-frame transport.
The finite label certificate is checked on all spatial pairs in G9000Geometry.
One register bit is the mutable storage charged per run. The classifier is
fixed apparatus. Only the current class color and the bit enter the update
and terminal read. The minimality bound permits arbitrary state-dependent
detectors invariant under simultaneous deck relabeling.
-/
namespace Thalion.G9000Clock

open AlternatingClock

theorem color_alternates : Alternates F color := by
  intro s
  change classColor (orbit (T s.2)) = !(classColor (orbit s.2))
  rw [orbit_exchange, classColor_partner]

theorem iter_spatial (n : Nat) (s : State) : (iter F n s).2 = iter T n s.2 :=
  iter_map _ _ Prod.snd (fun _ => rfl) n s

theorem iter_frame (n : Nat) (s : State) :
    (iter F n s).1.val = (s.1.val + n) % 5 := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt s.1.isLt).symm
  | succ n ih =>
    change ((iter F n s).1.val + 1) % 5 = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem spatial_mod_four (n : Nat) (p : Pair) : iter T n p = iter T (n % 4) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (iter T n p) = _
    rw [ih, ← Nat.mod_add_mod n 4 1]
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h <;> rw [h]
    · rfl
    · rfl
    · rfl
    · exact exchange_four p

theorem exchange_ne (p : Pair) : T p ≠ p := by
  intro he
  exact partner_ne (orbit p) ((orbit_exchange p).symm.trans (congrArg orbit he))

theorem spatial_return_iff (n : Nat) (p : Pair) : iter T n p = p ↔ n % 4 = 0 := by
  rw [spatial_mod_four]
  constructor
  · intro he
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h
    · exact h
    · rw [h] at he
      exact (exchange_ne p he).elim
    · rw [h] at he
      exact (deck_ne p ((exchange_sq p).symm.trans he)).elim
    · rw [h] at he
      exact (exchange_ne p ((congrArg T he).symm.trans (exchange_four p))).elim
  · intro h
    rw [h]
    rfl

/-- Each native orbit has exact period twenty. -/
theorem native_return_iff (n : Nat) (s : State) : iter F n s = s ↔ n % 20 = 0 := by
  have fm := iter_frame n s
  have sp := (spatial_return_iff n s.2)
  rw [← iter_spatial n s] at sp
  have lt := s.1.isLt
  constructor
  · intro e
    rw [e] at fm sp
    have h := sp.mp rfl
    omega
  · intro h
    apply Prod.ext
    · apply Fin.ext
      omega
    · apply sp.mpr
      omega

theorem halfReturn : HalfReturn F B := by
  intro s
  apply Prod.ext
  · apply Fin.ext
    change (iter F 10 s).1.val = s.1.val
    rw [iter_frame]
    have lt := s.1.isLt
    omega
  · change (iter F 10 s).2 = deck s.2
    rw [iter_spatial, spatial_mod_four]
    exact exchange_sq _

theorem oneBitNecessaryAndSufficient : OneBitOptimal F B color :=
  AlternatingClock.oneBitNecessaryAndSufficient F B color color_alternates halfReturn

theorem bitBudget (k : Nat) : CanRecoverWith F B (Fin (2^k)) ↔ 1 ≤ k :=
  oneBitNecessaryAndSufficient.bitBudget (0, 0, 0) k

theorem recoversEveryStart (s : State) :
    terminal F (carry color) (decode color) false 5 s = false ∧
    terminal F (carry color) (decode color) false 15 s = true :=
  oneBitNecessaryAndSufficient.recovers s

theorem bareCollision {M : Type _} (d : State → M) (hd : DeckInvariant B d) (s : State) :
    d (iter F 15 s) = d (iter F 5 s) :=
  bare_collision F B halfReturn d hd s

theorem registerFlips (s : State) (b : Bool) :
    iter (advance F (carry color)) 10 (s,b) = (B s, !b) :=
  halfReturnFlips F B color color_alternates halfReturn s b

/-- An arbitrary convention assigning opposite colors to partners. -/
def PartnerColoring (col : Fin 18 → Bool) : Prop :=
  ∀ i, col (partner i) = !(col i)

def liftColor (col : Fin 18 → Bool) (s : State) : Bool := col (orbit s.2)

theorem optimalAnyOrientation (col : Fin 18 → Bool) (h : PartnerColoring col) :
    OneBitOptimal F B (liftColor col) := by
  apply AlternatingClock.oneBitNecessaryAndSufficient F B _ _ halfReturn
  intro s
  change col (orbit (T s.2)) = !(col (orbit s.2))
  rw [orbit_exchange]
  exact h _

/-- Flipping an arbitrary subset of the nine orbit pairs changes the color convention. -/
def switched (mask : Fin 18 → Bool) (i : Fin 18) : Bool := (classColor i).xor (mask i)

theorem switched_valid (mask : Fin 18 → Bool) (h : ∀ i, mask (partner i) = mask i) :
    PartnerColoring (switched mask) := by
  intro i
  unfold switched
  rw [classColor_partner, h]
  cases classColor i <;> cases mask i <;> rfl

/-- All valid color conventions yield the same decoded answer at the promised stops. -/
theorem orientationIndependent (col : Fin 18 → Bool) (h : PartnerColoring col)
    (s : State) (n : Nat) (promise : n = 5 ∨ n = 15) :
    terminal F (carry (liftColor col)) (decode (liftColor col)) false n s =
      terminal F (carry color) (decode color) false n s := by
  have a := (optimalAnyOrientation col h).recovers s
  have b := recoversEveryStart s
  rcases promise with rfl | rfl
  · exact a.1.trans b.1.symm
  · exact a.2.trans b.2.symm

end Thalion.G9000Clock
