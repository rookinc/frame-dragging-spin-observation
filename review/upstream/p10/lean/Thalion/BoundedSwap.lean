import Thalion.SwapRecovery

/-!
# Bounded common drift between swapped runs

Time is in nonnegative integer ticks. x and y are the earlier arrival
in each run. The gap g is unchanged, and |x-y| ≤ eps. The physical
lags a,b are unknown, nonnegative, and fixed between runs. The initial
routing is known. Both assignments of the strict order are admitted.
G is a public positive lower bound on g (use 1 for any strict order).
-/
namespace Thalion.BoundedSwap
open SwapWindow (Receipt Useful)
open PulseWindow (registered)

def close (eps x y : Nat) := x ≤ y+eps ∧ y ≤ x+eps

/-- Plus earlier in both runs. -/
def record (D x y g a b : Nat) : Receipt :=
  ((registered (x+a) D, registered (x+g+b) D),
   (registered (y+g+a) D, registered (y+b) D))

def flip (r : Receipt) : Receipt := (r.2,r.1)

/-- Minus earlier, with x still the earlier time in run one. -/
def opposite (D x y g a b : Nat) := flip (record D y x g a b)

theorem repeatable (D x g a b : Nat) :
    record D x x g a b = SwapWindow.receipt (SwapWindow.lag a) (SwapWindow.lag b) x (x+g) D := rfl

def Fits (G eps D : Nat) (r : Receipt) :=
  ∃ x y g a b, G ≤ g ∧ close eps x y ∧ record D x y g a b = r

theorem opposite_iff (G eps D : Nat) (r : Receipt) :
    (∃ x y g a b, G ≤ g ∧ close eps x y ∧ opposite D x y g a b = r) ↔ Fits G eps D (flip r) := by
  constructor <;> rintro ⟨x,y,g,a,b,h,⟨k,l⟩,q⟩ <;>
    exact ⟨y,x,g,a,b,h,⟨l,k⟩,congrArg flip q⟩

/-- Eliminate a fixed but unknown nonnegative lag for a port. -/
def portOK (D u v : Nat) : Bool → Bool → Prop
  | false,false => True
  | true,true => u ≤ D ∧ v ≤ D
  | true,false => u ≤ D ∧ u < v
  | false,true => v ≤ D ∧ v < u

instance (D u v : Nat) (i j : Bool) : Decidable (portOK D u v i j) := by
  cases i <;> cases j <;> unfold portOK <;> infer_instance

theorem port_iff (D u v : Nat) (i j : Bool) :
    (∃ a, registered (u+a) D = i ∧ registered (v+a) D = j) ↔ portOK D u v i j := by
  constructor
  · rintro ⟨a,h,k⟩
    cases i <;> cases j <;> simp [registered,portOK] at * <;> omega
  · intro h
    cases i <;> cases j
    · refine ⟨D+1,?_⟩
      simp [registered] <;> omega
    · refine ⟨D-v,?_⟩
      simp [portOK,registered] at *; omega
    · refine ⟨D-u,?_⟩
      simp [portOK,registered] at *; omega
    · exact ⟨0, by simpa [registered,portOK] using h⟩

def ports (D x y g : Nat) (r : Receipt) :=
  portOK D x (y+g) r.1.1 r.2.1 ∧ portOK D (x+g) y r.1.2 r.2.2

theorem ports_iff (D x y g : Nat) (r : Receipt) :
    (∃ a b, record D x y g a b = r) ↔ ports D x y g r := by
  unfold ports
  rw [← port_iff, ← port_iff]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,rfl,rfl⟩,⟨b,rfl,rfl⟩⟩
  · rintro ⟨⟨a,h,k⟩,⟨b,l,n⟩⟩
    exact ⟨a,b,Prod.ext (Prod.ext h l) (Prod.ext k n)⟩

/-- Canonical witness. An adverse transition requires drift exceeding
the gap. Use the smallest such drift in ticks, otherwise use zero. -/
def X (G : Nat) (r : Receipt) := if !r.1.1 && r.2.1 then G+1 else 0
def Y (G : Nat) (r : Receipt) := if r.1.2 && !r.2.2 then G+1 else 0
def test (G eps D : Nat) (r : Receipt) :=
  close eps (X G r) (Y G r) ∧ ports D (X G r) (Y G r) G r

instance (G eps D : Nat) (r : Receipt) : Decidable (test G eps D r) := by
  unfold test close ports; infer_instance

theorem fits_iff {G eps D : Nat} (pos : 0 < G) (r : Receipt) :
    Fits G eps D r ↔ test G eps D r := by
  constructor
  · rintro ⟨x,y,g,a,b,h,k,q⟩
    have t := (ports_iff D x y g r).mp ⟨a,b,q⟩
    clear q
    rcases r with ⟨⟨i,j⟩,⟨l,n⟩⟩
    cases i <;> cases j <;> cases l <;> cases n <;>
      simp [test,ports,close,X,Y,portOK] at * <;> omega
  · rintro ⟨h,k⟩
    obtain ⟨a,b,q⟩ := (ports_iff _ _ _ _ _).mpr k
    exact ⟨_,_,G,a,b,Nat.le_refl _,h,q⟩

/-- A certificate excludes every compatible strict order of the other sign. -/
def certify (G eps D : Nat) (r : Receipt) : Option Ordering :=
  if test G eps D r then (if test G eps D (flip r) then none else some .lt)
  else if test G eps D (flip r) then some .gt else none

theorem certificate_iff {G eps D : Nat} (pos : 0 < G) (r : Receipt) :
    (certify G eps D r = some .lt ↔ Fits G eps D r ∧ ¬Fits G eps D (flip r)) ∧
    (certify G eps D r = some .gt ↔ Fits G eps D (flip r) ∧ ¬Fits G eps D r) := by
  rw [fits_iff pos r, fits_iff pos (flip r)]
  by_cases h : test G eps D r <;> by_cases k : test G eps D (flip r) <;> simp [certify,h,k]

theorem unchanged_collision {G eps D : Nat} {r : Receipt} (fit : Fits G eps D r)
    (no : ¬Useful r) : Fits G eps D (flip r) := by
  have eq := (SwapRecovery.runs_equal_iff r).mpr no
  have same : flip r = r := Prod.ext eq.symm eq
  rw [same]; exact fit

theorem margin {G eps D : Nat} (pos : 0 < G) (bound : eps ≤ G) (r : Receipt)
    (fit : Fits G eps D r) :
    (certify G eps D r = some .lt ↔ Useful r) ∧
    certify G eps D r = SwapRecovery.decode r := by
  have t := (fits_iff pos r).mp fit
  rcases r with ⟨⟨i,j⟩,⟨l,n⟩⟩
  cases i <;> cases j <;> cases l <;> cases n <;>
    simp [show ¬G < eps by omega, show ¬G+1 ≤ eps by omega,pos,test,ports,close,X,Y,portOK,certify,flip,Useful,SwapRecovery.decode] at * <;> first | omega | split <;> simp_all


theorem marginOpposite {G eps D : Nat} (pos : 0 < G) (bound : eps ≤ G) (r : Receipt)
    (fit : Fits G eps D (flip r)) :
    (certify G eps D r = some .gt ↔ Useful r) ∧
    certify G eps D r = SwapRecovery.decode r := by
  have t := (fits_iff pos (flip r)).mp fit
  rcases r with ⟨⟨i,j⟩,⟨l,n⟩⟩
  cases i <;> cases j <;> cases l <;> cases n <;>
    simp [show ¬G < eps by omega, show ¬G+1 ≤ eps by omega,pos,test,ports,close,X,Y,portOK,certify,flip,Useful,SwapRecovery.decode] at * <;> first | omega | split <;> simp_all

/-- Same deadline, same unequal delays and same signed drift in both
worlds. In the first the arrivals are (g,2g), in the second (g,0). -/
theorem sharp (g eps : Nat) (pos : 0 < g) (bad : g < eps) :
    close eps g (g+eps) ∧ close eps 0 eps ∧
    record g g (g+eps) g 0 (g+1) = ((true,false),(false,false)) ∧
    opposite g 0 eps g 0 (g+1) = ((true,false),(false,false)) := by
  simp [close,record,opposite,flip,registered]; omega

theorem margin_iff (G eps : Nat) (pos : 0 < G) :
    (∀ D r, Fits G eps D r → Useful r → ¬Fits G eps D (flip r)) ↔ eps ≤ G := by
  constructor
  · intro ok
    by_cases h : eps ≤ G
    · exact h
    have ⟨a,b,c,d⟩ := sharp G eps pos (by omega)
    let r : Receipt := ((true,false),(false,false))
    have left : Fits G eps G r := ⟨_,_,G,_,_,Nat.le_refl _,a,c⟩
    have right : Fits G eps G (flip r) := (opposite_iff _ _ _ _).mp ⟨_,_,G,_,_,Nat.le_refl _,b,d⟩
    exact (ok G r left (by decide) right).elim
  · intro h D r fit u
    exact ((certificate_iff pos r).1.mp ((margin pos h r fit).1.mpr u)).2

/-- Opposing changes remain decisive even without a gap margin. -/
theorem oppositeChanges (G eps D : Nat) (pos : 0 < G) :
    certify G eps D ((true,false),(false,true)) = some .lt ∧
    certify G eps D ((false,true),(true,false)) = some .gt := by
  simp [certify,test,ports,close,X,Y,portOK,flip,pos] <;> omega

/-- For a fixed first run, the first potential blind second-run early
time allowed by port B. Port A is assigned the early direction first. -/
def candidate (eps D x g b : Nat) :=
  if x+g+b ≤ D then x-eps else max (x-eps) (D+1-b)

theorem changed_iff (eps D x y g a b : Nat) (h : close eps x y) (safe : eps ≤ g) :
    Useful (record D x y g a b) ↔
      (x+a ≤ D ∧ D < y+g+a) ∨ (y+b ≤ D ∧ D < x+g+b) := by
  unfold close at h
  simp [Useful,record,registered]; omega

theorem robustDeadline (eps D x g a b : Nat) (safe : eps ≤ g) :
    (∀ y, close eps x y → Useful (record D x y g a b)) ↔
      let z := candidate eps D x g b
      x+eps < z ∨ (x+a ≤ D ∧ D < z+g+a) := by
  dsimp only
  constructor
  · intro h
    let z := candidate eps D x g b
    by_cases outside : x+eps < z
    · exact Or.inl outside
    have near : close eps x z := by by_cases q : x+g+b ≤ D <;> simp only [close,z,candidate,q,if_true,if_false] at * <;> omega
    have useful := (changed_iff _ _ _ _ _ _ _ near safe).mp (h z near)
    right
    by_cases q : x+g+b ≤ D <;> simp only [z,candidate,q,if_true,if_false] at useful ⊢ <;> omega
  · intro ok y near
    apply (changed_iff _ _ _ _ _ _ _ near safe).mpr
    unfold close at near
    unfold candidate at ok; split at ok <;> omega


def Tie (eps D : Nat) (r : Receipt) :=
  ∃ x y a b, close eps x y ∧ record D x y 0 a b = r

def rise (r : Receipt) := (!r.1.1 && r.2.1) || (!r.1.2 && r.2.2)
def tieTest (eps D : Nat) (r : Receipt) :=
  close eps (rise r).toNat (rise (flip r)).toNat ∧
    ports D (rise r).toNat (rise (flip r)).toNat 0 r
instance (eps D : Nat) (r : Receipt) : Decidable (tieTest eps D r) := by
  unfold tieTest close ports; infer_instance

theorem tie_iff (eps D : Nat) (r : Receipt) : Tie eps D r ↔ tieTest eps D r := by
  constructor
  · rintro ⟨x,y,a,b,k,q⟩
    have t := (ports_iff D x y 0 r).mp ⟨a,b,q⟩
    clear q
    rcases r with ⟨⟨i,j⟩,⟨l,n⟩⟩
    cases i <;> cases j <;> cases l <;> cases n <;>
      simp [tieTest,ports,close,rise,flip,portOK] at * <;> omega
  · rintro ⟨h,k⟩
    obtain ⟨a,b,q⟩ := (ports_iff _ _ _ _ _).mpr k
    exact ⟨_,_,a,b,h,q⟩

def possible (eps D : Nat) (r : Receipt) : Ordering → Prop
  | .lt => Fits 1 eps D r
  | .gt => Fits 1 eps D (flip r)
  | .eq => Tie eps D r

def admitted (eps D : Nat) (r : Receipt) : Ordering → Bool
  | .lt => decide (test 1 eps D r)
  | .gt => decide (test 1 eps D (flip r))
  | .eq => decide (tieTest eps D r)

theorem admitted_iff (eps D : Nat) (r : Receipt) (s : Ordering) :
    admitted eps D r s = true ↔ possible eps D r s := by
  cases s <;> simp [admitted,possible,tie_iff,fits_iff (by decide : 0 < 1)]

def certain (eps D : Nat) (r : Receipt) (s : Ordering) :=
  admitted eps D r s && [Ordering.lt,.eq,.gt].all (fun t => !admitted eps D r t || decide (t = s))

theorem certain_iff (eps D : Nat) (r : Receipt) (s : Ordering) :
    certain eps D r s = true ↔ possible eps D r s ∧ ∀ t, possible eps D r t → t = s := by
  simp only [certain, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ← admitted_iff]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun t ht => ?_⟩
    have mem : t ∈ [Ordering.lt,.eq,.gt] := by cases t <;> simp
    simpa [ht] using k t mem
  · rintro ⟨h,k⟩
    refine ⟨h,fun t _ => ?_⟩
    cases ht : admitted eps D r t
    · exact Or.inl rfl
    · exact Or.inr (k t ht)

/-- With ties admitted and positive jitter, a strict sign is certain
exactly on the two receipts in which the active port exchanges sides. -/
theorem unrestricted (eps D : Nat) (h : 0 < eps) (r : Receipt) :
    (certain eps D r .lt = true ↔ r = ((true,false),(false,true))) ∧
    (certain eps D r .gt = true ↔ r = ((false,true),(true,false))) := by
  rcases r with ⟨⟨i,j⟩,⟨l,n⟩⟩
  cases i <;> cases j <;> cases l <;> cases n <;>
    simp [certain,admitted,test,tieTest,ports,close,X,Y,portOK,flip,rise, List.all] <;> omega

theorem unrestrictedDeadline (eps D x y g a b : Nat) (h : 0 < eps) :
    certain eps D (record D x y g a b) .lt = true ↔
      max (x+a) (y+b) ≤ D ∧ D < min (y+g+a) (x+g+b) := by
  rw [(unrestricted eps D h _).1]
  simp [record,registered]; omega

theorem unrestrictedRobust (eps D x g a b : Nat) (h : 0 < eps) :
    (∀ y, close eps x y → certain eps D (record D x y g a b) .lt = true) ↔
      max (x+a) (x+eps+b) ≤ D ∧ D < min (x-eps+g+a) (x+g+b) := by
  constructor
  · intro ok
    have top := (unrestrictedDeadline eps D x (x+eps) g a b h).mp
      (ok (x+eps) (by unfold close; omega))
    have bot := (unrestrictedDeadline eps D x (x-eps) g a b h).mp
      (ok (x-eps) (by unfold close; omega))
    omega
  · intro ok y hy
    apply (unrestrictedDeadline _ _ _ _ _ _ _ h).mpr
    unfold close at hy
    omega
end Thalion.BoundedSwap
