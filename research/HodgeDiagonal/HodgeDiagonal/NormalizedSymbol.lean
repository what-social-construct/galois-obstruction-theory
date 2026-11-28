import HodgeDiagonal.Evaluation
import Lib.Cohomology.Hodge.DiagonalClass

/-!
# The scalar of the normalized Hodge diagonal in dimension zero

The symbol of an empty list has determinant one and empty exterior product
one. This computes the restriction of the upstream diagonal class to a
field-valued point where its local-symbol condition holds.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k]
variable {B : CommAlg k} {X Y : CommAlg k ⥤ Type 1}

/-- On a relative Hodge class, pulling back along a map of pairs amounts to
applying the underlying map to the point at which it is evaluated. -/
theorem evaluateRelative_map {U : Subfunctor X} {V : Subfunctor Y}
    (u : Y ⟶ X) (h : V ≤ U.preimage u) (δ : HodgeH (relFreeAb U) 0) (p : Y.obj B) :
    evaluateRelative (HodgeH.map (relFreeAb.map u h) δ) p =
      evaluateRelative δ (u.app B p) := by
  rw [evaluateRelative, evaluateElement_map]
  apply congrArg (evaluateElement δ)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (relFreeAb.π_map u h) B)
    (FreeAbelianGroup.of p)).trans (congrArg ((relFreeAb.π U).app B) (freeAb.map_of u B p))

/-- The empty Grothendieck symbol has scalar one at every ordinary algebra point. -/
theorem evaluateRelative_symbolClass_zero (p : (affineSpace k 0).obj B) :
    evaluateRelative (symbolClass (k := k) (d := 0)) p = 1 := by
  let c := ordinaryTest B
  let x := (affineSpace k 0).map (ordinaryInclusion B) p
  have hpt : (relFreeAb unimodular).map (ordinaryInclusion B) (relFreeAb.mk unimodular p) =
      relFreeAb.mk unimodular x := by rfl
  unfold evaluateRelative evaluateElement symbolClass
  rw [witnessed.cocycleClass_apply, witnessed.universalClass_zero]
  change ordinaryScalar B ((Ext.addEquiv₀
    ((Ext.mk₀ (witnessed.fromRel _)).comp (Ext.mk₀ _) rfl)).app c _) = 1
  rw [Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply, hpt]
  change ordinaryScalar B ((detCochain volumeForm).app c (FreeAbelianGroup.of
    ((witnessed.noWitness _).inv.app c x))) = 1
  simp only [detCochain, volumeForm, freeAb.desc_of, ordinaryScalar]
  change ExteriorAlgebra.algebraMapInv
    (Matrix.det _ • (exteriorPower.ιMulti B 0 _ : ExteriorAlgebra B (Fin 0 → B))) = 1
  rw [emptySymbol_coefficient, map_one]

/-- The chartwise multiplicity-one symbol in relative degree zero evaluates to one. -/
theorem evaluateRelative_eq_one_of_localSymbol {U : Subfunctor X}
    (δ : HodgeH (relFreeAb U) 0) (p : X.obj B)
    {P : (R : CommAlg k) → X.obj R → Prop} {g : Fin 0 → B}
    (h : IsLocalSymbol δ p P g 1) : evaluateRelative δ p = 1 := by
  obtain ⟨D, hU, h⟩ := h
  rw [one_smul] at h
  have he := congrArg (fun ξ ↦ evaluateRelative ξ (⟨𝟙 B⟩ : (reprBy B).obj B)) h
  rw [evaluateRelative_map, evaluateRelative_map, evaluateRelative_symbolClass_zero] at he
  simpa [pointMap] using he

/-- The degree-zero local-symbol condition of the upstream diagonal theorem
gives the value one on every diagonal field point. -/
theorem evaluateRelative_diagonal_eq_one {δ : HodgeH (relFreeAb (offDiagonal X)) 0}
    (z : X.obj B) {a : EtaleChart 0 X} {O : Subfunctor (X ⊗ X)}
    (hz : (z, z) ∈ O.obj B) (hδ : IsDiagonalSymbolOn δ a O) :
    evaluateRelative δ (z, z) = 1 := by
  obtain ⟨φ, hφ⟩ := a.mem_locus_iff.mp (hδ.fst_mem_locus hz)
  exact evaluateRelative_eq_one_of_localSymbol δ (z, z) (hδ.isLocalSymbol hz hφ hφ)

end HodgeConjecture.HodgeDiagonal
