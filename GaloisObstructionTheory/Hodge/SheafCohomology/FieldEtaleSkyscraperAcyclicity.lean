module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraper
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

/-!
# Étale cohomology of the skyscraper sheaf at a geometric field point

The skyscraper functor preserves epimorphisms by the product formula on
charts. The stalk of the constant integer sheaf is the projective
rank-one abelian group, so the exact adjunction computes the positive
cohomology of the skyscraper sheaf as zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

universe u

noncomputable section

variable (K : Type u) [Field K]

local notation "Ω" => AlgebraicClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (S)
local notation "T" => Scheme.Etale.mk (𝟙 (S))
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (Ω))

local instance : HasProducts.{u} AddCommGrpCat.{u} := fun I ↦
  (AddCommGrpCat.hasLimits).has_limits_of_shape (Discrete I)

/-- The skyscraper functor on abelian groups at the geometric field point. -/
abbrev fieldEtaleAbelianSkyscraperFunctor :
    AddCommGrpCat.{u} ⥤ Sheaf (J) AddCommGrpCat.{u} :=
  (Φ).skyscraperSheafFunctor

local notation "SkyAb" => fieldEtaleAbelianSkyscraperFunctor K

private theorem skyscraperAbelian_preservesEpimorphisms :
    (SkyAb : AddCommGrpCat.{u} ⥤ _).PreservesEpimorphisms where
  preserves {M N} f hf := by
    apply (sheafToPresheaf (J) AddCommGrpCat.{u}).epi_of_epi_map
    refine (NatTrans.epi_iff_epi_app _).mpr ?_
    intro W
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    let A : (Φ).fiber.obj W.unop → AddCommGrpCat.{u} := fun _ ↦ M
    let B : (Φ).fiber.obj W.unop → AddCommGrpCat.{u} := fun _ ↦ N
    change Function.Surjective (CategoryTheory.Limits.Pi.map (f := A) (g := B) (fun _ ↦ f))
    have hf' := (AddCommGrpCat.epi_iff_surjective f).mp hf
    intro b
    choose a ha using fun w ↦ hf' (Pi.π B w b)
    refine ⟨(Concrete.productEquiv A).symm a, (Concrete.productEquiv B).injective ?_⟩
    funext w
    simp only [Concrete.productEquiv_apply_apply]
    rw [← ConcreteCategory.comp_apply, Pi.map_π, ConcreteCategory.comp_apply,
      Concrete.productEquiv_symm_apply_π]
    exact ha w

private abbrev identityFiberUnique : Unique ((Φ).fiber.obj (T)) :=
  (Φ).uniqueFiberObj (T) (etaleIdentityIsTerminal (S))

private def skyscraperGlobalSectionsObjIso (M : AddCommGrpCat.{u}) :
    ((SkyAb).obj M).obj.obj (op (T)) ≅ M := by
  let A : (Φ).fiber.obj (T) → AddCommGrpCat.{u} := fun _ ↦ M
  let w := (identityFiberUnique K).default
  change (∏ᶜ A) ≅ M
  refine
    { hom := Pi.π A w
      inv := Pi.lift (fun _ ↦ 𝟙 M)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Pi.hom_ext
    intro w'
    have : w' = w := (identityFiberUnique K).uniq w'
    subst w'
    simp
  · simp

/-- Global sections of the abelian skyscraper are its coefficients. -/
private def skyscraperGlobalSectionsIso :
    (SkyAb) ⋙ (sheafSections (J) AddCommGrpCat.{u}).obj (op (T)) ≅ 𝟭 AddCommGrpCat.{u} :=
  NatIso.ofComponents (skyscraperGlobalSectionsObjIso K) (by
    intro M N f
    let A : (Φ).fiber.obj (T) → AddCommGrpCat.{u} := fun _ ↦ M
    let B : (Φ).fiber.obj (T) → AddCommGrpCat.{u} := fun _ ↦ N
    let w := (identityFiberUnique K).default
    change CategoryTheory.Limits.Pi.map (f := A) (g := B) (fun _ ↦ f) ≫ Pi.π B w = Pi.π A w ≫ f
    exact Pi.map_π (fun _ ↦ f) w)

private def constantStalkIso :
    constantSheaf (J) AddCommGrpCat.{u} ⋙ (Φ).sheafFiber (A := AddCommGrpCat.{u}) ≅
      𝟭 AddCommGrpCat.{u} :=
  (((constantSheafAdj (J) AddCommGrpCat.{u} (etaleIdentityIsTerminal (S))).comp
    ((Φ).skyscraperSheafAdjunction (A := AddCommGrpCat.{u}))).ofNatIsoRight
      (skyscraperGlobalSectionsIso K)).leftAdjointUniq Adjunction.id

private theorem projective_liftedIntegers : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
    (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)

/-- The abelian skyscraper sheaf at the geometric field point is acyclic
for étale cohomology in all positive degrees. -/
theorem fieldEtaleAbelianSkyscraperCohomology_isZero_succ (n : ℕ) (M : AddCommGrpCat.{u}) :
    IsZero ((etaleCohomologyFunctor (S) (n + 1)).obj ((SkyAb).obj M)) := by
  let : (SkyAb : AddCommGrpCat.{u} ⥤ _).PreservesEpimorphisms :=
    skyscraperAbelian_preservesEpimorphisms K
  let : (SkyAb : AddCommGrpCat.{u} ⥤ _).Additive :=
    (SkyAb).additive_of_preserves_binary_products
  let : (SkyAb : AddCommGrpCat.{u} ⥤ _).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels (SkyAb)
  let : PreservesFiniteColimits (SkyAb : AddCommGrpCat.{u} ⥤ _) :=
    Functor.preservesFiniteColimits_of_preservesHomology (SkyAb)
  let L : Sheaf (J) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := (Φ).sheafFiber
  let : PreservesFiniteLimits L := by
    dsimp [L]
    infer_instance
  let : PreservesFiniteColimits L := by
    dsimp [L]
    infer_instance
  let : L.Additive := L.additive_of_preserves_binary_products
  let adj : L ⊣ (SkyAb) := (Φ).skyscraperSheafAdjunction
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let Z₀ := (constantSheaf (J) AddCommGrpCat.{u}).obj Z
  let P := L.obj Z₀
  let : Projective P :=
    Projective.of_iso ((constantStalkIso K).app Z).symm projective_liftedIntegers
  let e : Ext.{u} P M (n + 1) ≃+ Ext.{u} Z₀ ((SkyAb).obj M) (n + 1) := adj.extEquiv
  let : Subsingleton (Ext.{u} P M (n + 1)) := Ext.subsingleton_of_projective P M n
  have hP : IsZero (AddCommGrpCat.of (Ext.{u} P M (n + 1))) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _
  exact hP.of_iso e.symm.toAddCommGrpIso

variable (R : Type u) [CommRing R]

local instance : HasProducts.{u} (ModuleCat.{u} R) := fun I ↦
  (ModuleCat.hasLimits (R := R)).has_limits_of_shape (Discrete I)

/-- Underlying abelian sheaves commute with skyscraper sheaves by
preservation of products by the coefficient forgetful functor. -/
def fieldEtaleSkyscraperUnderlyingAbelianIso (M : ModuleCat.{u} R) :
    (sheafCompose (J) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj
      ((Φ).skyscraperSheaf M) ≅ (SkyAb).obj ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M) := by
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ _ _
  let P : (S).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
    ((sheafCompose (J) U).obj ((Φ).skyscraperSheaf M)).obj
  let Q : (S).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} := ((SkyAb).obj (U.obj M)).obj
  have e : P ≅ Q := by
    refine NatIso.ofComponents
      (fun W ↦ PreservesProduct.iso U (fun _ : (Φ).fiber.obj W.unop ↦ M)) ?_
    intro W W' g
    let A : (Φ).fiber.obj W.unop → ModuleCat.{u} R := fun _ ↦ M
    let B : (Φ).fiber.obj W'.unop → ModuleCat.{u} R := fun _ ↦ M
    let p := (Φ).fiber.map g.unop
    change U.map (Pi.map' (f := A) (g := B) p (fun _ ↦ 𝟙 M)) ≫ piComparison U B =
      piComparison U A ≫ Pi.map' (f := fun i ↦ U.obj (A i))
        (g := fun j ↦ U.obj (B j)) p (fun _ ↦ 𝟙 (U.obj M))
    apply Pi.hom_ext
    intro w
    simp only [Category.assoc, Pi.map'_comp_π, piComparison_comp_π,
      ← CategoryTheory.Functor.map_comp]
    rw [Category.comp_id, Category.comp_id, piComparison_comp_π]
  exact ObjectProperty.isoMk _ e

/-- The geometric skyscraper of a coefficient module is acyclic for
étale cohomology in all positive degrees. -/
theorem fieldEtaleSkyscraper_isZero_succ (n : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((etaleModuleCohomologyFunctor (S) R (n + 1)).obj ((Φ).skyscraperSheaf M)) :=
  (fieldEtaleAbelianSkyscraperCohomology_isZero_succ K n
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M)).of_iso
    ((etaleCohomologyFunctor (S) (n + 1)).mapIso (fieldEtaleSkyscraperUnderlyingAbelianIso K R M))

end

end HodgeConjecture
