module

public import GaloisObstructionTheory.Jacobian.General.Galois.EvaluationEquivalence

@[expose] public section

/-!
# Split coordinates for products of the collision scheme

Let `C = L ⊗[K] L`. A sheet of `Spec C` is a pair of embeddings.
Evaluation on two or three such sheets identifies the scalar extensions
of the correspondence and triple algebras with functions on their labels.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct CollisionIdeals

/-- Independent labels remain distinct on a tensor product: restricting
the product evaluation to either tensor factor recovers that label. -/
theorem productEvaluation_injective {K A B N I J : Type*}
    [Field K] [CommRing A] [CommRing B] [Field N]
    [Algebra K A] [Algebra K B] [Algebra K N]
    {f : I → A →ₐ[K] N} {h : J → B →ₐ[K] N}
    (hf : Function.Injective f) (hh : Function.Injective h) :
    Function.Injective (fun p : I × J ↦ Algebra.TensorProduct.productMap (f p.1) (h p.2)) := by
  intro p q he
  apply Prod.ext
  · apply hf
    ext a
    simpa using AlgHom.congr_fun he (a ⊗ₜ[K] (1 : B))
  · apply hh
    ext b
    simpa using AlgHom.congr_fun he ((1 : A) ⊗ₜ[K] b)

/-- Split presentations of two finite-dimensional algebras induce a split
presentation of their product of affine schemes, indexed by pairs of labels. -/
def splitTensorEvaluationEquiv {K A B N I J : Type*}
    [Field K] [CommRing A] [CommRing B] [Field N]
    [Algebra K A] [Algebra K B] [Algebra K N]
    [FiniteDimensional K A] [FiniteDimensional K B] [Finite I] [Finite J]
    (f : I → A →ₐ[K] N) (h : J → B →ₐ[K] N)
    (hf : Function.Injective f) (hh : Function.Injective h)
    (cardA : Nat.card I = Module.finrank K A)
    (cardB : Nat.card J = Module.finrank K B) :
    N ⊗[K] (A ⊗[K] B) ≃ₐ[N] ((I × J) → N) :=
  baseChangeEvaluationEquiv
    (fun p : I × J ↦ Algebra.TensorProduct.productMap (f p.1) (h p.2))
    (productEvaluation_injective hf hh) (by rw [Nat.card_prod, cardA, cardB, Module.finrank_tensorProduct])

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

local notation "Σ" => (L →ₐ[K] N)
local notation "S" => (Σ × Σ)
local notation "C" => (L ⊗[K] L)

/-- Evaluation on a geometric sheet of the collision scheme. -/
def collisionSheetEvaluation (s : S) : C →ₐ[K] N :=
  collisionPairEvaluation s.1 s.2

/-- Evaluation on a pair of collision sheets. -/
def collisionCorrespondenceEvaluation (s : S × S) : C ⊗[K] C →ₐ[K] N :=
  collisionPairEvaluation (collisionSheetEvaluation K L N s.1) (collisionSheetEvaluation K L N s.2)

/-- Evaluation on a triple of collision sheets, with the last two grouped together. -/
def collisionTripleEvaluation (t : S × S × S) : C ⊗[K] (C ⊗[K] C) →ₐ[K] N :=
  Algebra.TensorProduct.productMap (collisionSheetEvaluation K L N t.1)
    (collisionCorrespondenceEvaluation K L N t.2)

theorem collisionSheetEvaluation_equivariant (g : N ≃ₐ[K] N) (s : S) (a : C) :
    collisionSheetEvaluation K L N (g • s) a = g (collisionSheetEvaluation K L N s a) :=
  AlgHom.congr_fun (collisionPairEvaluation_postcomp g.toAlgHom s.1 s.2) a

theorem collisionCorrespondenceEvaluation_equivariant (g : N ≃ₐ[K] N) (s : S × S) (a : C ⊗[K] C) :
    collisionCorrespondenceEvaluation K L N (g • s) a =
      g (collisionCorrespondenceEvaluation K L N s a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
    change collisionSheetEvaluation K L N (g • s.1) x * collisionSheetEvaluation K L N (g • s.2) y =
      g (collisionSheetEvaluation K L N s.1 x * collisionSheetEvaluation K L N s.2 y)
    rw [collisionSheetEvaluation_equivariant, collisionSheetEvaluation_equivariant, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem collisionTripleEvaluation_equivariant (g : N ≃ₐ[K] N) (t : S × S × S)
    (a : C ⊗[K] (C ⊗[K] C)) :
    collisionTripleEvaluation K L N (g • t) a = g (collisionTripleEvaluation K L N t a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
    change collisionSheetEvaluation K L N (g • t.1) x *
      collisionCorrespondenceEvaluation K L N (g • t.2) y =
        g (collisionSheetEvaluation K L N t.1 x * collisionCorrespondenceEvaluation K L N t.2 y)
    rw [collisionSheetEvaluation_equivariant, collisionCorrespondenceEvaluation_equivariant, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem collisionSheetEvaluation_injective : Function.Injective (collisionSheetEvaluation K L N) :=
  productEvaluation_injective (f := id) (h := id) Function.injective_id Function.injective_id

theorem collisionCorrespondenceEvaluation_injective :
    Function.Injective (collisionCorrespondenceEvaluation K L N) :=
  productEvaluation_injective (collisionSheetEvaluation_injective K L N)
    (collisionSheetEvaluation_injective K L N)

variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [Normal K N]

theorem natCard_collisionSheets (ι : Σ) : Nat.card S = Module.finrank K C := by
  simp only [Nat.card_prod, Module.finrank_tensorProduct,
    AlgHom.natCard_of_splits K L N (minpoly_splits_of_normal_target K L N ι)]

theorem natCard_collisionCorrespondenceSheets (ι : Σ) :
    Nat.card (S × S) = Module.finrank K (C ⊗[K] C) := by
  simp only [Nat.card_prod, Module.finrank_tensorProduct,
    AlgHom.natCard_of_splits K L N (minpoly_splits_of_normal_target K L N ι)]

/-- Split coordinates for the correspondence scheme, evaluated at a pair of sheets. -/
def splitCollisionCorrespondenceEquiv (ι : Σ) : N ⊗[K] (C ⊗[K] C) ≃ₐ[N] ((S × S) → N) :=
  splitTensorEvaluationEquiv (collisionSheetEvaluation K L N) (collisionSheetEvaluation K L N)
    (collisionSheetEvaluation_injective K L N) (collisionSheetEvaluation_injective K L N)
    (natCard_collisionSheets K L N ι) (natCard_collisionSheets K L N ι)

@[simp] theorem splitCollisionCorrespondenceEquiv_tmul (ι : Σ) (n : N) (a : C ⊗[K] C) (s : S × S) :
    splitCollisionCorrespondenceEquiv K L N ι (n ⊗ₜ[K] a) s =
      n * collisionCorrespondenceEvaluation K L N s a := rfl

/-- Split coordinates on the triple product used in the composition of correspondences. -/
def splitCollisionTripleEquiv (ι : Σ) :=
  splitTensorEvaluationEquiv (collisionSheetEvaluation K L N) (collisionCorrespondenceEvaluation K L N)
    (collisionSheetEvaluation_injective K L N) (collisionCorrespondenceEvaluation_injective K L N)
    (natCard_collisionSheets K L N ι) (natCard_collisionCorrespondenceSheets K L N ι)

@[simp] theorem splitCollisionTripleEquiv_tmul (ι : Σ) (n : N) (a : C ⊗[K] (C ⊗[K] C))
    (t : S × S × S) :
    splitCollisionTripleEquiv K L N ι (n ⊗ₜ[K] a) t = n * collisionTripleEvaluation K L N t a := rfl

end

end CollisionIdeals
