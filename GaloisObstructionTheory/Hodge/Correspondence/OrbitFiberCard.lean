module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fibers of an equivariant map on orbits

An equivariant map between orbits has fibers of equal cardinality.
-/

public section

set_option autoImplicit false

namespace CollisionIdeals

open MulAction

/-- The size of a fiber of the orbit map times the target orbit size is the
source orbit size. -/
theorem orbitFiberCard_mul_card_orbit (G : Type*) {S T : Type*}
    [Group G] [MulAction G S] [MulAction G T]
    (u : S → T) (hu : ∀ g : G, ∀ r : S, u (g • r) = g • u r)
    (s : S) (t : T) (ht : t ∈ orbit G (u s)) :
    Nat.card {r : orbit G s // u r.val = t} * Nat.card (orbit G (u s)) =
      Nat.card (orbit G s) := by
  let project (r : orbit G s) : orbit G (u s) :=
    ⟨u r.val, by
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp r.property
      exact mem_orbit_iff.mpr ⟨g, (hu g s).symm.trans (congrArg u hg)⟩⟩
  have transport (y : orbit G (u s)) : ∃ g : G, g • y.val = t := by
    apply mem_orbit_iff.mp
    rw [orbit_eq_iff.mpr y.property]
    exact ht
  choose move hmove using transport
  let fiberEquiv (y : orbit G (u s)) :
      {r : orbit G s // project r = y} ≃ {r : orbit G s // u r.val = t} :=
    (MulAction.toPerm (move y) : Equiv.Perm (orbit G s)).subtypeEquiv (fun r ↦ by
      change project r = y ↔ u (move y • r.val) = t
      rw [hu, ← hmove y]
      exact Subtype.ext_iff.trans (MulAction.toPerm (move y)).injective.eq_iff.symm)
  let e := (Equiv.sigmaFiberEquiv project).symm.trans (Equiv.sigmaEquivProdOfEquiv fiberEquiv)
  simpa only [Nat.card_prod, Nat.mul_comm] using (Nat.card_congr e).symm

end CollisionIdeals
