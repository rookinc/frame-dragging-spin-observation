import Thalion.Encounter

/-!
# A four-state clock from an alternating observable

The retained bit begins at zero and XORs the departure color at every step.
The projection to (current color, retained bit) intertwines this transport with
the existing Thalion turn `r`. Encoding these digits gives phase addition
modulo four for any initial retained bit and any duration.

When ten steps implement the deck action B, both the update and readout are
deck-invariant. The deck acts trivially on the carried memory. Under the
promise of five or fifteen steps, a single terminal read suffices from every
start. For any detector invariant for each fixed memory value, the two stops
must have different memory values if the detector distinguishes them. The
capacity bound concerns per-run retained states. The color function is an
explicit component of the apparatus with access to the departure geometry.
-/
namespace Thalion.AlternatingClock

universe u v
variable {α : Type u} {M : Type v}

/-- Forward evolution by a prescribed number of steps. -/
def iter (F : α → α) : Nat → α → α
  | 0, s => s
  | n+1, s => F (iter F n s)

def Alternates (F : α → α) (color : α → Bool) : Prop :=
  ∀ s, color (F s) = !(color s)

def HalfReturn (F B : α → α) : Prop := ∀ s, iter F 10 s = B s

def DeckInvariant (B : α → α) (obs : α → M) : Prop :=
  ∀ s, obs (B s) = obs s

def RegisterInvariant {β : Type _} (B : α → α) (obs : α → M → β) : Prop :=
  ∀ s m, obs (B s) m = obs s m

/-- An update can inspect the departure state and its own register. -/
def advance (F : α → α) (update : α → M → M) (x : α × M) : α × M :=
  (F x.1, update x.1 x.2)

def carry (color : α → Bool) (s : α) (bit : Bool) : Bool :=
  Bool.xor bit (color s)

/-- A terminal read of the register and the current color. True denotes fifteen. -/
def decode (color : α → Bool) (s : α) (bit : Bool) : Bool :=
  !(Bool.xor bit (color s))

def digits (color : α → Bool) (x : α × Bool) : Thalion.State := (color x.1, x.2)

def encode : Thalion.State → Fin 4
  | (false, false) => 0
  | (true,  false) => 1
  | (false, true)  => 2
  | (true,  true)  => 3

def phase (color : α → Bool) (x : α × Bool) : Fin 4 := encode (digits color x)

theorem iter_map (F : α → α) (G : M → M) (p : α → M)
    (h : ∀ s, p (F s) = G (p s)) (n : Nat) (s : α) :
    p (iter F n s) = iter G n (p s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg G ih)

theorem advance_fst (F : α → α) (update : α → M → M) (n : Nat) (x : α × M) :
    (iter (advance F update) n x).1 = iter F n x.1 :=
  iter_map _ _ Prod.fst (fun _ => rfl) n x

/-- The old Thalion turn is the induced dynamics on the two digits. -/
theorem digits_step (F : α → α) (color : α → Bool) (h : Alternates F color) (x : α × Bool) :
    digits color (advance F (carry color) x) = Thalion.r (digits color x) :=
  congrArg (fun p => (p, carry color x.1 x.2)) (h x.1)

theorem digits_run (F : α → α) (color : α → Bool) (h : Alternates F color)
    (n : Nat) (x : α × Bool) :
    digits color (iter (advance F (carry color)) n x) = iter Thalion.r n (digits color x) :=
  iter_map _ _ _ (digits_step F color h) n x

theorem encode_turn (q : Thalion.State) : (encode (Thalion.r q)).val = ((encode q).val + 1) % 4 := by
  rcases q with ⟨p, b⟩
  cases p <;> cases b <;> rfl

theorem phase_step (F : α → α) (color : α → Bool) (h : Alternates F color) (x : α × Bool) :
    (phase color (advance F (carry color) x)).val = ((phase color x).val + 1) % 4 :=
  (congrArg (fun q => (encode q).val) (digits_step F color h x)).trans (encode_turn _)

theorem fourStateClock (F : α → α) (color : α → Bool) (h : Alternates F color)
    (n : Nat) (x : α × Bool) :
    (phase color (iter (advance F (carry color)) n x)).val = ((phase color x).val + n) % 4 := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt (phase color x).isLt).symm
  | succ n ih =>
    change (phase color (advance F (carry color) (iter (advance F (carry color)) n x))).val = _
    rw [phase_step F color h, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem phaseReturnIff (F : α → α) (color : α → Bool) (h : Alternates F color)
    (n : Nat) (x : α × Bool) :
    phase color (iter (advance F (carry color)) n x) = phase color x ↔ n % 4 = 0 := by
  have law := fourStateClock F color h n x
  have lt := (phase color x).isLt
  constructor
  · intro eq
    rw [eq] at law
    omega
  · intro rem
    apply Fin.ext
    omega

theorem halfReturn_color (F B : α → α) (color : α → Bool) (h : Alternates F color)
    (hr : HalfReturn F B) : DeckInvariant B color := by
  intro s
  rw [← hr s, iter_map F Bool.not color h]
  cases color s <;> rfl

theorem halfReturnFlips (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B) (s : α) (b : Bool) :
    iter (advance F (carry color)) 10 (s, b) = (B s, !b) := by
  apply Prod.ext
  · exact (advance_fst F (carry color) 10 (s, b)).trans (hr s)
  · have eq := congrArg Prod.snd (digits_run F color h 10 (s, b))
    change _ = (iter Thalion.r 10 (color s, b)).2 at eq
    refine eq.trans ?_
    cases color s <;> cases b <;> rfl

/-- A deck relabeling leaves the carried bit itself unchanged. -/
def relabel (B : α → α) (x : α × M) : α × M := (B x.1, x.2)

theorem carry_invariant (B : α → α) (color : α → Bool) (hc : DeckInvariant B color) :
    RegisterInvariant B (carry color) := fun s b => congrArg (Bool.xor b) (hc s)

theorem decode_invariant (B : α → α) (color : α → Bool) (hc : DeckInvariant B color) :
    RegisterInvariant B (decode color) :=
  fun s b => congrArg (fun p => !(Bool.xor b p)) (hc s)

theorem advance_equivariant (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B) (x : α × Bool) :
    advance F (carry color) (relabel B x) = relabel B (advance F (carry color) x) := by
  apply Prod.ext
  · change F (B x.1) = B (F x.1)
    rw [← hr x.1, ← hr (F x.1)]
    rfl
  · exact carry_invariant B color (halfReturn_color F B color h hr) x.1 x.2

def terminal (F : α → α) (update : α → M → M) (read : α → M → Bool)
    (init : M) (n : Nat) (s : α) : Bool :=
  let x := iter (advance F update) n (s, init)
  read x.1 x.2

def Recovers (F : α → α) (update : α → M → M) (read : α → M → Bool) (init : M) : Prop :=
  ∀ s, terminal F update read init 5 s = false ∧ terminal F update read init 15 s = true

theorem oneBitRecovers (F : α → α) (color : α → Bool) (h : Alternates F color) :
    Recovers F (carry color) (decode color) false := by
  intro s
  let d := fun q : Thalion.State => !(Bool.xor q.2 q.1)
  have eq (n : Nat) : terminal F (carry color) (decode color) false n s =
      d (iter Thalion.r n (color s, false)) :=
    congrArg d (digits_run F color h n (s, false))
  rw [eq 5, eq 15]
  cases color s <;> exact ⟨rfl, rfl⟩

theorem stops_related (F B : α → α) (hr : HalfReturn F B) (s : α) :
    iter F 15 s = B (iter F 5 s) := hr _

theorem bare_collision (F B : α → α) (hr : HalfReturn F B) (d : α → M)
    (hd : DeckInvariant B d) (s : α) : d (iter F 15 s) = d (iter F 5 s) :=
  (congrArg d (stops_related F B hr s)).trans (hd _)

/-- This bound is pointwise and allows arbitrary memory acquisition. -/
theorem memoryMustDiffer (F B : α → α) (hr : HalfReturn F B) (d : α → M → Bool)
    (hd : RegisterInvariant B d) (s : α) (m₅ m₁₅ : M)
    (different : d (iter F 5 s) m₅ ≠ d (iter F 15 s) m₁₅) : m₅ ≠ m₁₅ := by
  intro eq
  subst m₁₅
  exact different (bare_collision F B hr (fun y => d y m₅) (fun y => hd y m₅) s).symm

def CanRecoverWith (F B : α → α) (M : Type v) : Prop :=
  ∃ (init : M) (update : α → M → M) (read : α → M → Bool),
    RegisterInvariant B update ∧ RegisterInvariant B read ∧ Recovers F update read init

theorem twoValuesRequired (F B : α → α) (hr : HalfReturn F B) (s : α)
    (ok : CanRecoverWith F B M) : ∃ m₀ m₁ : M, m₀ ≠ m₁ := by
  rcases ok with ⟨init, update, read, _, inv, valid⟩
  let x := fun n => iter (advance F update) n (s, init)
  refine ⟨(x 5).2, (x 15).2, memoryMustDiffer F B hr read inv s _ _ ?_⟩
  have readEq (n : Nat) : read (iter F n s) (x n).2 = terminal F update read init n s :=
    congrArg (fun p => read p (x n).2) (advance_fst F update n (s, init)).symm
  rw [readEq 5, readEq 15, (valid s).1, (valid s).2]
  exact Bool.false_ne_true

/-- Lift a Boolean register into a memory type by a split embedding. -/
theorem canRecoverWith_of_register (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B)
    (pack : Bool → M) (unpack : M → Bool) (law : ∀ b, unpack (pack b) = b) :
    CanRecoverWith F B M := by
  let update := fun s m => pack (carry color s (unpack m))
  let read := fun s m => decode color s (unpack m)
  let emb := fun x : α × Bool => (x.1, pack x.2)
  have hc := halfReturn_color F B color h hr
  have step (x : α × Bool) :
      emb (advance F (carry color) x) = advance F update (emb x) := by
    exact congrArg (fun b => (F x.1, pack (carry color x.1 b))) (law x.2).symm
  refine ⟨pack false, update, read, ?_, ?_, ?_⟩
  · exact fun s m => congrArg pack (carry_invariant B color hc s (unpack m))
  · exact fun s m => decode_invariant B color hc s (unpack m)
  · intro s
    have eq (n : Nat) : terminal F update read (pack false) n s =
        terminal F (carry color) (decode color) false n s := by
      change (fun y : α × M => read y.1 y.2) (iter (advance F update) n (emb (s, false))) = _
      rw [← iter_map _ _ emb step]
      exact congrArg (decode color _) (law _)
    rw [eq 5, eq 15]
    exact oneBitRecovers F color h s

/-- A start witness excludes the empty domain, where all-start recovery is vacuous. -/
theorem memoryCapacityIff (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B) (s : α)
    (M : Type v) [DecidableEq M] :
    CanRecoverWith F B M ↔ ∃ m₀ m₁ : M, m₀ ≠ m₁ := by
  constructor
  · exact twoValuesRequired F B hr s
  · rintro ⟨m₀, m₁, ne⟩
    apply canRecoverWith_of_register F B color h hr
      (fun b => if b then m₁ else m₀) (fun m => if m = m₁ then true else false)
    intro b
    cases b with
    | false => exact if_neg ne
    | true => exact if_pos rfl

theorem bitBudgetIff (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B) (s : α) (k : Nat) :
    CanRecoverWith F B (Fin (2^k)) ↔ 1 ≤ k := by
  refine (memoryCapacityIff F B color h hr s _).trans ?_
  constructor
  · rintro ⟨a, b, ne⟩
    cases k with
    | zero =>
      change Fin 1 at a b
      have value (x : Fin 1) : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)
      exact False.elim (ne (Fin.ext ((value a).trans (value b).symm)))
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  · intro pos
    have hp : 1 < 2^k := Nat.one_lt_two_pow (fun eq => by cases eq; cases pos)
    exact ⟨⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩, ⟨1, hp⟩, fun eq =>
      Nat.noConfusion (congrArg Fin.val eq)⟩

structure OneBitOptimal (F B : α → α) (color : α → Bool) : Prop where
  updateInvariant : RegisterInvariant B (carry color)
  readInvariant : RegisterInvariant B (decode color)
  recovers : Recovers F (carry color) (decode color) false
  bareCollision : ∀ (d : α → Bool), DeckInvariant B d → ∀ s, d (iter F 15 s) = d (iter F 5 s)
  bitBudget : ∀ (_s : α) (k : Nat), CanRecoverWith F B (Fin (2^k)) ↔ 1 ≤ k

theorem oneBitNecessaryAndSufficient (F B : α → α) (color : α → Bool)
    (h : Alternates F color) (hr : HalfReturn F B) : OneBitOptimal F B color :=
  ⟨carry_invariant B color (halfReturn_color F B color h hr),
    decode_invariant B color (halfReturn_color F B color h hr), oneBitRecovers F color h,
    bare_collision F B hr, bitBudgetIff F B color h hr⟩

end Thalion.AlternatingClock
