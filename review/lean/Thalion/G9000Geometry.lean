import Thalion.G9000OrbitData

/-!
Native spatial transport on the quotient of ordered G60 vertex pairs by
simultaneous application of deck `a` (index 326). The twist `c` has index 65.
A pair stores the class of its first root and the second root in the same
representative. The canonicalization theorem below identifies the fibres
exactly. Each finite certificate assertion uses kernel reduction.
-/
namespace Thalion.G9000Clock

abbrev Pair := Fin 30 × Fin 60
abbrev State := Fin 5 × Pair

def canon (x y : Fin 60) : Pair :=
  (xClass x, if x = xRep (xClass x) then y else a y)

def T (p : Pair) : Pair := canon (c p.2) (xRep p.1)
def deck (p : Pair) : Pair := canon (c (xRep p.1)) (c p.2)
def F (s : State) : State := (s.1 + 1, T s.2)
def B (s : State) : State := (s.1, deck s.2)

def orbit (p : Pair) : Fin 18 := label p.1 p.2
def classColor (i : Fin 18) : Bool := decide (partner i < i)
def color (s : State) : Bool := classColor (orbit s.2)

theorem a_sq : ∀ x, a (a x) = x := by decide +kernel
theorem c_sq : ∀ x, c (c x) = x := by decide +kernel
theorem ca : ∀ x, c (a x) = a (c x) := by decide +kernel

theorem class_rep : ∀ i, xClass (xRep i) = i := by decide +kernel
theorem class_a : ∀ x, xClass (a x) = xClass x := by decide +kernel
theorem c_class_ne : ∀ x, xClass (c x) ≠ xClass x := by decide +kernel
theorem a_ne : ∀ x, a x ≠ x := by decide +kernel
theorem rep_class : ∀ x, (xRep (xClass x)).val = min x.val (a x).val := by decide +kernel

theorem rep_cases : ∀ x, x = xRep (xClass x) ∨ a x = xRep (xClass x) := by decide +kernel

theorem canon_rep (i : Fin 30) (y : Fin 60) : canon (xRep i) y = (i,y) := by
  simp only [canon, class_rep, ↓reduceIte]

theorem canon_a (x y : Fin 60) : canon (a x) (a y) = canon x y := by
  rcases rep_cases x with hx | hx
  · have hn : a x ≠ xRep (xClass x) := fun h => a_ne x (h.trans hx.symm)
    simp only [canon, class_a, if_pos hx, if_neg hn, a_sq]
  · have hn : x ≠ xRep (xClass x) := fun h => a_ne x (hx.trans h.symm)
    simp only [canon, class_a, if_pos hx, if_neg hn]

def roots (p : Pair) : Fin 60 × Fin 60 := (xRep p.1, p.2)

theorem canon_roots (x y : Fin 60) :
    roots (canon x y) = (x,y) ∨ roots (canon x y) = (a x,a y) := by
  rcases rep_cases x with hx | hx
  · left
    simp only [roots, canon, if_pos hx]
    exact congrArg (fun u => (u, y)) hx.symm
  · right
    have hn : x ≠ xRep (xClass x) := fun h => a_ne x (hx.trans h.symm)
    simp only [roots, canon, if_neg hn]
    exact congrArg (fun u => (u, a y)) hx.symm

theorem canon_eq_iff (x y v w : Fin 60) :
    canon x y = canon v w ↔ (x,y) = (v,w) ∨ (a x,a y) = (v,w) := by
  constructor
  · intro h
    have rs := congrArg roots h
    let both := fun q : Fin 60 × Fin 60 => (a q.1, a q.2)
    rcases canon_roots x y with h₁ | h₁ <;>
      rcases canon_roots v w with h₂ | h₂ <;> rw [h₁, h₂] at rs
    · exact Or.inl rs
    · right
      simpa only [both, a_sq] using congrArg both rs
    · exact Or.inr rs
    · left
      simpa only [both, a_sq] using congrArg both rs
  · intro h
    let norm := fun q : Fin 60 × Fin 60 => canon q.1 q.2
    rcases h with h | h
    · exact congrArg norm h
    · exact (canon_a x y).symm.trans (congrArg norm h)

theorem T_canon (x y : Fin 60) : T (canon x y) = canon (c y) x := by
  change canon (c (roots (canon x y)).2) (roots (canon x y)).1 = _
  rcases canon_roots x y with h | h
  · rw [h]
  · rw [h, ca, canon_a]

theorem deck_canon (x y : Fin 60) : deck (canon x y) = canon (c x) (c y) := by
  change canon (c (roots (canon x y)).1) (c (roots (canon x y)).2) = _
  rcases canon_roots x y with h | h
  · rw [h]
  · rw [h, ca, ca, canon_a]

theorem exchange_sq (p : Pair) : T (T p) = deck p :=
  T_canon (c p.2) (xRep p.1)

theorem deck_sq (p : Pair) : deck (deck p) = p := by
  change deck (canon (c (xRep p.1)) (c p.2)) = p
  rw [deck_canon, c_sq, c_sq, canon_rep]

theorem deck_ne (p : Pair) : deck p ≠ p := by
  intro h
  have hx : xClass (c (xRep p.1)) = p.1 := congrArg Prod.fst h
  exact c_class_ne (xRep p.1) (hx.trans (class_rep p.1).symm)

theorem exchange_four (p : Pair) : T (T (T (T p))) = p := by
  rw [exchange_sq, exchange_sq, deck_sq]

theorem orbit_representative : ∀ i, orbit (representative i) = i := by decide +kernel

theorem orbit_surjective (i : Fin 18) : ∃ p, orbit p = i :=
  ⟨representative i, orbit_representative i⟩

theorem partner_involution : ∀ i, partner (partner i) = i := by decide +kernel
theorem partner_ne : ∀ i, partner i ≠ i := by decide +kernel
theorem classColor_partner : ∀ i, classColor (partner i) = !(classColor i) := by decide +kernel

set_option maxRecDepth 30000 in
theorem orbit_exchange (p : Pair) : orbit (T p) = partner (orbit p) := by
  have H : ∀ (x : Fin 30) (y : Fin 60),
      orbit (T (x,y)) = partner (orbit (x,y)) := by decide +kernel
  exact H p.1 p.2

theorem orbit_deck (p : Pair) : orbit (deck p) = orbit p := by
  rw [← exchange_sq, orbit_exchange, orbit_exchange, partner_involution]

theorem color_deck (s : State) : color (B s) = color s :=
  congrArg classColor (orbit_deck s.2)

end Thalion.G9000Clock
