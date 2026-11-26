module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AffineCollisionSheafProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardStalk

public section

/-!
# The permutation and finite pushforward stalk projectors

Both projectors act in geometric coordinates by retaining the lifts that
factor through the relative diagonal.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory
open scoped CollisionIdeals MonoidAlgebra

universe u

noncomputable section

variable (R K L N Ω : Type u) [CommRing R] [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional K N] [Algebra.IsSeparable K N] [IsNormalClosure K L N] [IsSepClosed Ω]

local notation "C" => CollisionAlgebra K L
local notation "p" => affineCollisionMap K C
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)
local notation "F₀" => Functor.obj
  (constantSheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of C))) (ModuleCat R))
  (ModuleCat.of R R)
local notation "B" => collisionGeometricStalkBasisIso R K L N Ω
local notation "E" => collisionConstantPushforwardStalkIso R K L N Ω
local notation "P" => sheetPermutationProjector (G := N ≃ₐ[K] N) R (galoisDiagonalSheetPairs K L N)
  (galoisDiagonalSheetPairs_invariant K L N)
local notation "A" => affineCollisionEtaleSheafProjector K L F₀

/-- The basis comparison intertwines the permutation projector and the stalk
of the finite pushforward of the actual clopen sheaf projector. -/
theorem collisionGeometricStalkBasisIso_projector :
    ModuleCat.ofHom (P).hom.toLinearMap ≫ (B).hom =
      (B).hom ≫ (Φ).sheafFiber.map ((Scheme.etalePushforward (p) (ModuleCat R)).map (A)) := by
  classical
  apply (cancel_mono (E).hom).mp
  simp only [Category.assoc, collisionGeometricStalkBasisIso_hom_coordinates]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext z
  let D : Set (AffineAlgebraPoint K C Ω) :=
    {z | ∃ y : AffineAlgebraPoint K L Ω, y ≫ collisionDiagonalPointMap K L = z}
  have hz := collisionConstantPushforwardStalkIso_map_apply R K L N Ω (A) D
    (fun x => affineCollisionEtaleSheafProjector_stalk K L F₀ x) ((B).hom v) z
  have hb := ConcreteCategory.congr_hom
    (collisionGeometricStalkBasisIso_hom_coordinates R K L N Ω) v
  change (E).hom ((B).hom v) = galoisGeometricPointBasisEquiv R K L N Ω v at hb
  change galoisGeometricPointBasisEquiv R K L N Ω ((P).hom v) z =
    (E).hom ((Φ).sheafFiber.map ((Scheme.etalePushforward (p) (ModuleCat R)).map (A))
      ((B).hom v)) z
  rw [hz, hb]
  exact galoisGeometricPointBasisEquiv_projector R K L N Ω v z

end

end HodgeConjecture
