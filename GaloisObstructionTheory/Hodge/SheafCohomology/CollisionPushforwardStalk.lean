module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleConstantSheaf
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLiftedStalk
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitStalk
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleStalkAction
public import GaloisObstructionTheory.Hodge.SheafCohomology.PushforwardStalkEvaluation
public import GaloisObstructionTheory.Hodge.SheafCohomology.SheetRepresentation
public import Mathlib.Algebra.Category.ModuleCat.Products
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitStalk

public section

/-!
# The pushforward stalk of the finite separable collision

The splitting field gives an actual disjoint chart of the affine collision.
The product formula for the stalk on this chart identifies the constant
pushforward stalk with functions on the collision's geometric lifts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CollisionIdeals MonoidAlgebra TensorProduct

universe u

noncomputable section

variable (R K L N Ω : Type u) [CommRing R] [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional K N] [Algebra.IsSeparable K N] [IsNormalClosure K L N] [IsSepClosed Ω]

local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)
instance collisionSpectrumStructure_etale : Etale p := (collisionEtaleObject K L).prop

local notation "U" => Scheme.Etale.mk (p)
local notation "JX" => Scheme.smallEtaleTopology (Spec (CommRingCat.of (CollisionAlgebra K L)))
local notation "Points" => AffineAlgebraPoint K (CollisionAlgebra K L) Ω
local notation "F₀" => Functor.obj (constantSheaf JX (ModuleCat R)) (ModuleCat.of R R)
local notation "Stalk" => Functor.obj (GrothendieckTopology.Point.sheafFiber (Φ))
  (Functor.obj (Scheme.etalePushforward (p) (ModuleCat R)) F₀)
local notation "Lifted" => fun x : Functor.obj (GrothendieckTopology.Point.fiber (Φ)) (U) ↦
  Functor.obj (GrothendieckTopology.Point.sheafFiber (GrothendieckTopology.Point.over (Φ) x))
    (Functor.obj (Equivalence.functor (Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat R))) F₀)

instance collisionSpectrumFiber_finite : Finite ((Φ).fiber.obj (U)) := by
  change Finite ((Φ).fiber.obj (collisionEtaleObject K L))
  infer_instance

/-- The finite pushforward stalk comparison for the affine collision,
with each lifted stalk computed on the corresponding pointed slice. -/
def collisionPushforwardStalkIso (F : Sheaf JX (ModuleCat.{u} R)) :
    (Φ).sheafFiber.obj ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F) ≅
      ∏ᶜ fun x : (Φ).fiber.obj (U) ↦ ((Φ).over x).sheafFiber.obj
        ((Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat.{u} R)).functor.obj F) := by
  letI : ∀ x : (Φ).fiber.obj (U),
      IsOpenImmersion (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 _)).left :=
    collisionEtaleSplitChartGraph_isOpenImmersion K L N Ω
  exact etalePushforwardStalkIsoOfSplit (p) (Φ) (collisionSplitChartPoint K N Ω)
    (collisionEtaleSplitChart K L N Ω) (collisionEtaleSplitChart_point K L N Ω)
    (collisionEtaleSplitChartGraph_cover K L N Ω) (collisionEtaleSplitChartGraph_disjoint K L N Ω) F

/-- The finite pushforward stalk comparison carries a sheaf morphism to
the product of its maps on the lifted stalks. -/
theorem collisionPushforwardStalkIso_naturality {F F' : Sheaf JX (ModuleCat.{u} R)}
    (a : F ⟶ F') :
    (Φ).sheafFiber.map ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).map a) ≫
        (collisionPushforwardStalkIso R K L N Ω F').hom =
      (collisionPushforwardStalkIso R K L N Ω F).hom ≫
        Limits.Pi.map (fun x : (Φ).fiber.obj (U) ↦ ((Φ).over x).sheafFiber.map
          ((Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat.{u} R)).functor.map a)) := by
  let : ∀ x : (Φ).fiber.obj (U),
      IsOpenImmersion (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 _)).left :=
    collisionEtaleSplitChartGraph_isOpenImmersion K L N Ω
  exact etalePushforwardStalkIsoOfSplit_naturality (p) (Φ) (collisionSplitChartPoint K N Ω)
    (collisionEtaleSplitChart K L N Ω) (collisionEtaleSplitChart_point K L N Ω)
    (collisionEtaleSplitChartGraph_cover K L N Ω) (collisionEtaleSplitChartGraph_disjoint K L N Ω) a

/-- The component at a lift is the canonical germ evaluation. -/
theorem collisionPushforwardStalkIso_hom_π_eq_evaluation (F : Sheaf JX (ModuleCat.{u} R))
    (x : (Φ).fiber.obj (U)) :
    (collisionPushforwardStalkIso R K L N Ω F).hom ≫ Limits.Pi.π _ x =
      localizedPushforwardStalkEvaluation (Φ) x
        ((Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat.{u} R)).functor.obj F) := by
  unfold collisionPushforwardStalkIso etalePushforwardStalkIsoOfSplit
  apply localizedPushforwardStalkProductIso_hom_π_eq_evaluation

/-- The actual constant pushforward stalk is a module of functions on
geometric lifts of the collision spectrum. -/
def collisionConstantPushforwardStalkIso :
    (Φ).sheafFiber.obj ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj
      ((constantSheaf JX (ModuleCat.{u} R)).obj (ModuleCat.of R R))) ≅
      ModuleCat.of R (Points → R) := by
  let F := (constantSheaf JX (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let e : (Φ).fiber.obj (U) ≃ Points :=
    Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)
  exact collisionPushforwardStalkIso R K L N Ω F ≪≫
    Pi.mapIso (fun x => Scheme.etaleLocalizationConstantSheafLiftedStalkIso (p) R (Φ) x
      (ModuleCat.of R R)) ≪≫
    ModuleCat.piIsoPi (fun _ : (Φ).fiber.obj (U) ↦ ModuleCat.of R R) ≪≫
    (LinearEquiv.piCongrLeft' R (fun _ ↦ R) e).toModuleIso

/-- Each point coordinate is the corresponding lifted stalk projection,
evaluated using the constant coefficient comparison. -/
theorem collisionConstantPushforwardStalkIso_apply
    (v : ↑(Stalk : ModuleCat.{u} R))
    (x : (Φ).fiber.obj (U)) :
    (collisionConstantPushforwardStalkIso R K L N Ω).hom v
        ((Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x) =
      (Scheme.etaleLocalizationConstantSheafLiftedStalkIso (p) R (Φ) x (ModuleCat.of R R)).hom
        (Limits.Pi.π (Lifted) x ((collisionPushforwardStalkIso R K L N Ω F₀).hom v)) := by
  let e : (Φ).fiber.obj (U) ≃ Points :=
    Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)
  let F := (constantSheaf JX (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let M := fun _ : (Φ).fiber.obj (U) ↦ ModuleCat.of R R
  let c := fun y : (Φ).fiber.obj (U) ↦
    Scheme.etaleLocalizationConstantSheafLiftedStalkIso (p) R (Φ) y (ModuleCat.of R R)
  let v' := (collisionPushforwardStalkIso R K L N Ω F).hom v
  change (ModuleCat.piIsoPi M).hom ((Pi.mapIso c).hom v') (e.symm (e x)) =
    (c x).hom (Limits.Pi.π (Lifted) x v')
  rw [Equiv.symm_apply_apply]
  have h := Pi.mapIso_hom_π c x
  have hp := ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype M x)
    ((Pi.mapIso c).hom v')
  exact hp.trans (ConcreteCategory.congr_hom h v')

/-- An automorphism moves a coordinate to the transported lift and fixes
the coefficient at that lift. -/
theorem collisionConstantPushforwardStalkIso_transport (σ : Ω ≃ₐ[K] Ω)
    (v : ↑(Stalk : ModuleCat.{u} R)) (x : (Φ).fiber.obj (U)) :
    (collisionConstantPushforwardStalkIso R K L N Ω).hom
        ((affineEtaleStalkAction K Ω (ModuleCat.{u} R) σ).asHom.app
          ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀) v)
        ((Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω))
          ((affineEtalePointHom K Ω σ).hom.app (U) x)) =
      (collisionConstantPushforwardStalkIso R K L N Ω).hom v
        ((Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x) := by
  let g := affineEtalePointHom K Ω σ
  let x' := g.hom.app (U) x
  let F := (Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat.{u} R)).functor.obj F₀
  let a := g.sheafFiber.app ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀)
  let c (y : (Φ).fiber.obj (U)) :=
    Scheme.etaleLocalizationConstantSheafLiftedStalkIso (p) R (Φ) y (ModuleCat.of R R)
  let t := (pointOverHom (Φ) g x).sheafFiber.app F
  have he : a ≫ localizedPushforwardStalkEvaluation (Φ) x' F =
      localizedPushforwardStalkEvaluation (Φ) x F ≫ t :=
    localizedPushforwardStalkEvaluation_point_naturality (Φ) x F g
  have hc : t ≫ (c x').hom = (c x).hom :=
    Scheme.etaleLocalizationConstantSheafLiftedStalkIso_point_naturality (p) R g x (ModuleCat.of R R)
  have h : a ≫ localizedPushforwardStalkEvaluation (Φ) x' F ≫ (c x').hom =
      localizedPushforwardStalkEvaluation (Φ) x F ≫ (c x).hom := by
    rw [← Category.assoc, he, Category.assoc, hc]
  change (collisionConstantPushforwardStalkIso R K L N Ω).hom (a v)
      ((Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x') = _
  rw [collisionConstantPushforwardStalkIso_apply R K L N Ω (a v) x',
    collisionConstantPushforwardStalkIso_apply R K L N Ω v x]
  have hπ (y : (Φ).fiber.obj (U)) := ConcreteCategory.congr_hom
    (collisionPushforwardStalkIso_hom_π_eq_evaluation R K L N Ω F₀ y)
  have hx' := hπ x' (a v)
  have hx := hπ x v
  simp only [ModuleCat.comp_apply] at hx' hx
  rw [hx', hx]
  exact ConcreteCategory.congr_hom h v

/-- The action on the actual pushforward stalk is inverse pullback on the
functions of its geometric lifts. -/
theorem collisionConstantPushforwardStalkIso_action (σ : Ω ≃ₐ[K] Ω)
    (v : ↑(Stalk : ModuleCat.{u} R)) (z : Points) :
    (collisionConstantPushforwardStalkIso R K L N Ω).hom
        ((affineEtaleStalkAction K Ω (ModuleCat.{u} R) σ).asHom.app
          ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀) v) z =
      (collisionConstantPushforwardStalkIso R K L N Ω).hom v
        (affineAlgebraPointEquiv K Ω Ω σ.symm.toAlgHom ≫ z) := by
  let e := Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)
  let y := e.symm z
  let x := (affineEtalePointHom K Ω σ.symm).hom.app (U) y
  have hy : (affineEtalePointHom K Ω σ).hom.app (U) x = y := by
    change ((affineEtalePointHom K Ω σ ≫ affineEtalePointHom K Ω σ.symm).hom.app (U)) y = y
    rw [← affineEtalePointHom_mul, show σ * σ.symm = 1 from mul_inv_cancel σ,
      affineEtalePointHom_one]
    rfl
  have hz : e y = z := e.apply_symm_apply z
  have hx : e x = affineAlgebraPointEquiv K Ω Ω σ.symm.toAlgHom ≫ z := by
    dsimp only [x]
    rw [affineEtalePointHom_app, ← hz]
    rfl
  have h := collisionConstantPushforwardStalkIso_transport R K L N Ω σ v x
  change (collisionConstantPushforwardStalkIso R K L N Ω).hom
      ((affineEtaleStalkAction K Ω (ModuleCat.{u} R) σ).asHom.app
        ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀) v)
      (e ((affineEtalePointHom K Ω σ).hom.app (U) x)) =
    (collisionConstantPushforwardStalkIso R K L N Ω).hom v (e x) at h
  rw [hy, hz, hx] at h
  exact h

open Classical in
/-- The finite pushforward carries a projector acting by identity or zero
at the source stalks to the corresponding coordinate mask. -/
theorem collisionConstantPushforwardStalkIso_map_apply (a : F₀ ⟶ F₀) (D : Set Points)
    (ha : ∀ z : Points, (Scheme.pointSmallEtale z.left).sheafFiber.map a =
      if z ∈ D then 𝟙 _ else 0)
    (v : ↑(Stalk : ModuleCat.{u} R))
    (z : Points) :
    (collisionConstantPushforwardStalkIso R K L N Ω).hom
        ((Φ).sheafFiber.map ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).map a) v) z =
      if z ∈ D then (collisionConstantPushforwardStalkIso R K L N Ω).hom v z else 0 := by
  let e : (Φ).fiber.obj (U) ≃ Points :=
    Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)
  obtain ⟨x, rfl⟩ := e.surjective z
  let loc := (Scheme.etaleLocalizationSheafEquiv (p) (ModuleCat.{u} R)).functor
  have hlift : ((Φ).over x).sheafFiber.map (loc.map a) =
      if e x ∈ D then 𝟙 _ else 0 := by
    have h := Scheme.etaleLocalizationLiftedStalkIso_naturality (p) (affineCollisionMap K Ω) x a
    rw [ha ((Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x)] at h
    change _ = if (Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x ∈ D
      then 𝟙 _ else 0
    apply (cancel_mono (Scheme.etaleLocalizationLiftedStalkIso (p) (affineCollisionMap K Ω) x F₀).hom).mp
    by_cases hx : (Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x ∈ D
    · simpa only [ite_eq_left hx, Category.comp_id, Category.id_comp] using h
    · simpa only [ite_eq_right hx, comp_zero, zero_comp] using h
  have h := collisionPushforwardStalkIso_naturality R K L N Ω a
  have hcoord := congrArg (fun m ↦ m ≫ Limits.Pi.π (Lifted) x) h
  simp only [Category.assoc, Limits.Pi.map_π] at hcoord
  have hv := ConcreteCategory.congr_hom hcoord v
  simp only [ModuleCat.comp_apply] at hv
  dsimp only [e]
  have hstart := collisionConstantPushforwardStalkIso_apply R K L N Ω
    ((Φ).sheafFiber.map ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).map a) v) x
  have hend := collisionConstantPushforwardStalkIso_apply R K L N Ω v x
  rw [hstart, hend, hv, hlift]
  by_cases hx : (Scheme.pointSmallEtaleFiberMkEquiv (p) (affineCollisionMap K Ω)) x ∈ D
  · rw [ite_eq_left (show e x ∈ D from hx), ite_eq_left hx]
    rfl
  · simp [e, hx]

/-- The module isomorphism from the permutation module of pairs of sheets
to the geometric stalk of the constant pushforward. -/
def collisionGeometricStalkBasisIso :
    ModuleCat.of R (R[(L →ₐ[K] N) × (L →ₐ[K] N)]) ≅
      (Φ).sheafFiber.obj ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj
        ((constantSheaf JX (ModuleCat.{u} R)).obj (ModuleCat.of R R))) :=
  (galoisGeometricPointBasisEquiv R K L N Ω).toModuleIso ≪≫
    (collisionConstantPushforwardStalkIso R K L N Ω).symm

/-- Taking coordinates after the basis comparison sends each basis vector
to its geometric point indicator. -/
theorem collisionGeometricStalkBasisIso_hom_coordinates :
    (collisionGeometricStalkBasisIso R K L N Ω).hom ≫
        (collisionConstantPushforwardStalkIso R K L N Ω).hom =
      (galoisGeometricPointBasisEquiv R K L N Ω).toModuleIso.hom := by
  simp [collisionGeometricStalkBasisIso]

/-- The permutation representation and the actual constant pushforward
stalk have the same action after restriction to the normal closure. -/
theorem collisionGeometricStalkBasisIso_equivariant [Normal K N] (σ : Ω ≃ₐ[K] Ω) :
    ModuleCat.ofHom ((Representation.ofMulAction R (N ≃ₐ[K] N)
        ((L →ₐ[K] N) × (L →ₐ[K] N))) (AlgEquiv.restrictNormalHom N σ)) ≫
        (collisionGeometricStalkBasisIso R K L N Ω).hom =
      (collisionGeometricStalkBasisIso R K L N Ω).hom ≫
        (affineEtaleStalkAction K Ω (ModuleCat.{u} R) σ).asHom.app
          ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀) := by
  apply (cancel_mono (collisionConstantPushforwardStalkIso R K L N Ω).hom).mp
  simp only [Category.assoc, collisionGeometricStalkBasisIso_hom_coordinates]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext z
  let v' := (collisionGeometricStalkBasisIso R K L N Ω).hom v
  have h := collisionConstantPushforwardStalkIso_action R K L N Ω σ v' z
  have hb := ConcreteCategory.congr_hom
    (collisionGeometricStalkBasisIso_hom_coordinates R K L N Ω) v
  change (collisionConstantPushforwardStalkIso R K L N Ω).hom v' =
    galoisGeometricPointBasisEquiv R K L N Ω v at hb
  change galoisGeometricPointBasisEquiv R K L N Ω
      (Representation.ofMulAction R (N ≃ₐ[K] N) ((L →ₐ[K] N) × (L →ₐ[K] N))
        (AlgEquiv.restrictNormalHom N σ) v) z =
    (collisionConstantPushforwardStalkIso R K L N Ω).hom
      ((affineEtaleStalkAction K Ω (ModuleCat.{u} R) σ).asHom.app
        ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).obj F₀) v') z
  rw [h, hb]
  exact galoisGeometricPointBasisEquiv_action R K L N Ω σ v z

end

end HodgeConjecture
