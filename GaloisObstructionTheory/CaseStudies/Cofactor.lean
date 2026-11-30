module

public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Cofactors of the four-cycle

A state sets the two opposite vertices in one part of the four-cycle.
Its cofactor is the edge function on the remaining two vertices.
-/

set_option autoImplicit false

namespace GaloisObstructionTheory.CaseStudies.Cofactor

abbrev State := Bool × Bool

/-- The disjunction on one pair of opposite vertices. -/
def partOr (z : State) : Bool := z.1 || z.2

/-- Evaluate the four edges after fixing the first pair of opposite vertices. -/
def cofactor (z w : State) : Bool :=
  (z.1 && w.1) || (w.1 && z.2) || (z.2 && w.2) || (w.2 && z.1)

/-- The cofactor indexed by a bit. -/
def indexedCofactor (t : Bool) (w : State) : Bool := t && partOr w

theorem cofactor_eq_indexed (z : State) : cofactor z = indexedCofactor (partOr z) := by
  obtain ⟨a, b⟩ := z
  funext ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem eval_indexedCofactor (t : Bool) : indexedCofactor t (true, false) = t := by
  cases t <;> rfl

theorem indexedCofactor_injective : Function.Injective indexedCofactor :=
  (show Function.LeftInverse (fun f : State → Bool => f (true, false)) indexedCofactor
    from eval_indexedCofactor).injective

/-- Equality of cofactor functions is exactly equality of their disjunction bits. -/
theorem cofactor_eq_iff (z z' : State) : cofactor z = cofactor z' ↔ partOr z = partOr z' := by
  rw [cofactor_eq_indexed z, cofactor_eq_indexed z']
  exact indexedCofactor_injective.eq_iff

/-- Ordered pairs of distinct inputs with equal cofactor labels. -/
def collisions : Finset (State × State) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ partOr p.1 = partOr p.2

/-- Ordered pairs of distinct inputs with unequal cofactor labels. -/
def separated : Finset (State × State) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ partOr p.1 ≠ partOr p.2

theorem mem_collisions (z z' : State) :
    (z, z') ∈ collisions ↔ z ≠ z' ∧ cofactor z = cofactor z' := by
  simp [collisions, cofactor_eq_iff]

theorem mem_separated (z z' : State) :
    (z, z') ∈ separated ↔ z ≠ z' ∧ cofactor z ≠ cofactor z' := by
  simp [separated, cofactor_eq_iff]

theorem card_collisions : collisions.card = 6 := by decide

theorem card_separated : separated.card = 6 := by decide

end GaloisObstructionTheory.CaseStudies.Cofactor
