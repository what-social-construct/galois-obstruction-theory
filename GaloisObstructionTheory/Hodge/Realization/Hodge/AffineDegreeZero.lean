module

public import GaloisObstructionTheory.Hodge.Realization.Hodge.EmptySymbol
public import GaloisObstructionTheory.Hodge.Realization.Hodge.SquareZeroPoints
public import Mathlib.Algebra.Category.CommAlgCat.Basic

@[expose] public section

/-!
# Degree-zero exterior-valued classes of a formally unramified affine scheme

A class assigns an exterior coefficient to every square-zero point, naturally
in the base algebra and free tangent module. The test with base the coordinate
algebra and zero tangent module represents all these points. Evaluation at its
universal point identifies classes with regular functions. Requiring a class
to vanish on the points of a represented complement cuts out precisely the
kernel of the coordinate restriction.
-/

noncomputable section

namespace HodgeConjecture.HodgeDiagonal.AffineDegreeZero

universe u

variable (k : Type u) [CommRing k]

/-- A split square-zero test with finite free tangent module. -/
structure Test where
  base : CommAlgCat.{u} k
  rank : ℕ

namespace Test

variable {k} (P : Test k)

abbrev tangent := Fin P.rank → P.base
abbrev thickening := TrivSqZeroExt P.base P.tangent
abbrev coefficient := ExteriorAlgebra P.base P.tangent

/-- Compatible algebra maps on a test, its square-zero extension, and its
exterior coefficients. The images of square-zero tangent vectors determine
the exterior map on degree-one generators. -/
structure Map (Q : Test k) where
  baseMap : P.base →ₐ[k] Q.base
  pointMap : P.thickening →ₐ[k] Q.thickening
  formMap : P.coefficient →+* Q.coefficient
  reduction (x : P.thickening) : (pointMap x).fst = baseMap x.fst
  inclusion (b : P.base) : pointMap (TrivSqZeroExt.inl b) = TrivSqZeroExt.inl (baseMap b)
  scalar (b : P.base) : formMap (algebraMap P.base _ b) = algebraMap Q.base _ (baseMap b)
  generator (v : P.tangent) : formMap (ExteriorAlgebra.ι P.base v) =
    ExteriorAlgebra.ι Q.base (pointMap (TrivSqZeroExt.inr v)).snd

end Test

variable (C : Type u) [CommRing C] [Algebra k C]

/-- The group of natural exterior-valued assignments on square-zero points.
Addition is taken pointwise in each exterior algebra. -/
def classes : AddSubgroup ((P : Test k) → (C →ₐ[k] P.thickening) → P.coefficient) where
  carrier A := ∀ {P Q : Test k} (f : P.Map Q) (p : C →ₐ[k] P.thickening),
    A Q (f.pointMap.comp p) = f.formMap (A P p)
  zero_mem' := fun {P Q} f _ ↦ (map_zero f.formMap).symm
  add_mem' {a b} ha hb := by
    intro P Q f p
    exact (congrArg₂ (· + ·) (ha f p) (hb f p)).trans (map_add _ _ _).symm
  neg_mem' {a} ha := by
    intro P Q f p
    exact (congrArg Neg.neg (ha f p)).trans (map_neg _ _).symm

variable {k C}

/-- A coordinate function evaluates by scalar inclusion on every test. -/
def ofCoordinate (a : C) : classes k C :=
  ⟨fun P p ↦ algebraMap P.base P.coefficient (p a).fst, fun {P Q} f p ↦ by
    change algebraMap Q.base Q.coefficient (f.pointMap (p a)).fst = _
    rw [f.reduction, f.scalar]⟩

/-- The ordinary test with coordinate algebra C and zero tangent module. -/
abbrev ordinaryTest : Test k := ⟨CommAlgCat.of k C, 0⟩

/-- The universal square-zero point over the coordinate algebra. -/
def universalPoint : C →ₐ[k] (ordinaryTest (k := k) (C := C)).thickening :=
  TrivSqZeroExt.inlAlgHom k C (Fin 0 → C)

/-- Extending a base point out of the zero-rank test sends every form through
the scalar component. -/
private def fromOrdinary (P : Test k) (f : C →ₐ[k] P.base) :
    (ordinaryTest (k := k) (C := C)).Map P where
  baseMap := f
  pointMap := (TrivSqZeroExt.inlAlgHom k P.base P.tangent).comp
    (f.comp (TrivSqZeroExt.fstHom k C (Fin 0 → C)))
  formMap := (algebraMap P.base P.coefficient).comp
    (f.toRingHom.comp ExteriorAlgebra.algebraMapInv.toRingHom)
  reduction _ := rfl
  inclusion _ := rfl
  scalar _ := by
    change algebraMap _ _ (f (ExteriorAlgebra.algebraMapInv (algebraMap C _ _))) = _
    rw [ExteriorAlgebra.algebraMap_leftInverse]
  generator v := by
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    simp

/-- Evaluate at the universal point and take the scalar component. -/
def atIdentity (A : classes k C) : C :=
  ExteriorAlgebra.algebraMapInv (A.val (ordinaryTest (k := k) (C := C)) universalPoint)

variable [Algebra.FormallyUnramified k C]

/-- At every square-zero point the coefficient is the scalar image of the
corresponding regular function at its reduction. -/
theorem evaluate_eq (A : classes k C) (P : Test k) (p : C →ₐ[k] P.thickening) :
    A.val P p = algebraMap P.base P.coefficient (p (atIdentity A)).fst := by
  let e := squareZeroPointEquiv (k := k) (C := C) P.base (Fin P.rank)
  let f := fromOrdinary P (e p)
  have h : f.pointMap.comp universalPoint = p := e.left_inv p
  calc
    _ = A.val P (f.pointMap.comp universalPoint) := congrArg (A.val P) h.symm
    _ = f.formMap (A.val _ universalPoint) := A.property f universalPoint
    _ = _ := rfl

/-- Evaluation at the representing point identifies the natural assignments
with the additive group of regular functions. -/
def affineEquiv : classes k C ≃+ C where
  toFun := atIdentity
  invFun := ofCoordinate
  left_inv A := by
    apply Subtype.ext
    funext P p
    exact (evaluate_eq A P p).symm
  right_inv a := ExteriorAlgebra.algebraMap_leftInverse (Fin 0 → C) a
  map_add' A B := map_add ExteriorAlgebra.algebraMapInv _ _

variable {R : Type u} [CommRing R] [Algebra k R] (q : C →ₐ[k] R)

/-- Pullback along a morphism of affine schemes acts by precomposition on
every square-zero test point. -/
def pullback : classes k C →+ classes k R where
  toFun A := ⟨fun P p ↦ A.val P (p.comp q), fun f p ↦ A.property f (p.comp q)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Under the degree-zero identification, pullback is the coordinate
algebra map. -/
theorem affineEquiv_natural [Algebra.FormallyUnramified k R] (A : classes k C) :
    affineEquiv (pullback q A) = q (affineEquiv A) := by
  change ExteriorAlgebra.algebraMapInv
    (A.val (ordinaryTest (k := k) (C := R)) (universalPoint.comp q)) = _
  rw [evaluate_eq, ExteriorAlgebra.algebraMap_leftInverse]
  rfl

/-- Classes supported away from a represented complement are those that
vanish on every square-zero point factoring through that complement. -/
def supported : AddSubgroup (classes k C) where
  carrier A := ∀ (P : Test k) (p : R →ₐ[k] P.thickening), A.val P (p.comp q) = 0
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {a b} ha hb := by
    intro P p
    exact (congrArg₂ (· + ·) (ha P p) (hb P p)).trans (zero_add 0)
  neg_mem' {a} ha := by
    intro P p
    exact (congrArg Neg.neg (ha P p)).trans neg_zero

/-- Vanishing on all complement points is detected at its universal ordinary point. -/
theorem mem_supported_iff (A : classes k C) :
    A ∈ supported q ↔ q (affineEquiv A) = 0 := by
  constructor
  · intro h
    let P := ordinaryTest (k := k) (C := R)
    have hz := h P universalPoint
    rw [evaluate_eq] at hz
    exact (ExteriorAlgebra.algebraMap_eq_zero_iff (Fin 0 → R) _).mp hz
  · intro h P p
    rw [evaluate_eq]
    change algebraMap P.base P.coefficient (p (q (affineEquiv A))).fst = 0
    rw [h, map_zero, TrivSqZeroExt.fst_zero, map_zero]

variable {q}

/-- Relative evaluation identifies supported classes with the additive kernel
of the coordinate restriction. -/
def supportedEquiv : supported q ≃+ q.toAddMonoidHom.ker where
  toFun A := ⟨affineEquiv A.val, (mem_supported_iff q A.val).mp A.property⟩
  invFun a := ⟨affineEquiv.symm a.val, (mem_supported_iff q _).mpr (by
    rw [AddEquiv.apply_symm_apply]
    exact a.property)⟩
  left_inv A := Subtype.ext (affineEquiv.symm_apply_apply A.val)
  right_inv a := Subtype.ext (affineEquiv.apply_symm_apply a.val)
  map_add' A B := Subtype.ext (affineEquiv.map_add A.val B.val)

/-- The underlying coordinate of a supported class agrees with absolute evaluation. -/
@[simp] theorem supportedEquiv_val (A : supported q) :
    (supportedEquiv A).val = affineEquiv A.val := rfl

end HodgeConjecture.HodgeDiagonal.AffineDegreeZero
