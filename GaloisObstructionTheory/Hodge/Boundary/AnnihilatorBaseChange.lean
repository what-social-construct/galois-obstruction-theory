module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# Annihilators under flat base change

For a finitely generated ideal, the annihilator is the kernel of simultaneous
multiplication by its generators. Flat base change preserves that kernel.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace HodgeConjecture

open TensorProduct

/-- Extending a finitely generated ideal to a flat algebra commutes with
taking its annihilator. -/
theorem map_annihilator_eq_of_flat
    {C S : Type*} [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S]
    (J : Ideal C) (hJ : J.FG) :
    J.annihilator.map (algebraMap C S) = (J.map (algebraMap C S)).annihilator := by
  classical
  obtain ⟨generators, rfl⟩ := hJ
  let multiply : C →ₗ[C] (↥generators → C) :=
    LinearMap.pi fun g => LinearMap.toSpanSingleton C C (g : C)
  have hker : multiply.ker = (Ideal.span (generators : Set C)).annihilator := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_annihilator_span]
    exact ⟨fun h g => congrFun h g, fun h => funext h⟩
  let extend := Algebra.TensorProduct.includeRight (R := C) (A := S) (B := C)
  let cancel := Algebra.TensorProduct.rid C S S
  let distribute := TensorProduct.piScalarRight C S S ↥generators
  let multiplyS := AlgebraTensorModule.lTensor S S multiply
  have hkerS : multiplyS.ker =
      ((Ideal.span (generators : Set C)).annihilator.map extend.toRingHom).restrictScalars S := by
    rw [show multiplyS = AlgebraTensorModule.lTensor S S multiply from rfl,
      Module.Flat.ker_lTensor_eq, hker]
    exact AlgebraTensorModule.range_lTensor_idealMap (R := C) S S
      (Ideal.span (generators : Set C)).annihilator
  have hmul (z : S ⊗[C] C) (g : ↥generators) :
      distribute (multiplyS z) g = cancel z * algebraMap C S (g : C) := by
    induction z with
    | tmul s c =>
        simp [distribute, multiplyS, multiply, cancel, Algebra.smul_def,
          mul_comm, mul_left_comm]
    | add x y hx hy => simp [hx, hy, add_mul]
  have hcomp : cancel.toRingHom.comp extend.toRingHom = algebraMap C S := by
    ext x
    simp [cancel, extend, Algebra.smul_def]
  conv_lhs => rw [← hcomp, ← Ideal.map_map]
  ext y
  obtain ⟨z, rfl⟩ := cancel.surjective y
  change cancel.toRingHom z ∈ Ideal.map cancel.toRingHom
    ((Ideal.span (generators : Set C)).annihilator.map extend.toRingHom) ↔ _
  rw [← Ideal.mem_comap (f := cancel.toRingHom),
    Ideal.comap_map_of_bijective cancel.toRingHom cancel.bijective]
  change z ∈ ((Ideal.span (generators : Set C)).annihilator.map extend.toRingHom).restrictScalars S
    ↔ cancel z ∈ (Ideal.map (algebraMap C S) (Ideal.span (generators : Set C))).annihilator
  rw [← hkerS, LinearMap.mem_ker, Ideal.map_span, Submodule.mem_annihilator_span]
  constructor
  · intro hz g
    obtain ⟨c, hc, hcg⟩ := g.property
    change cancel z * (g : S) = 0
    rw [← hcg, ← hmul z ⟨c, hc⟩, hz, map_zero]
    rfl
  · intro hz
    apply distribute.injective
    ext g
    change distribute (multiplyS z) g = distribute 0 g
    rw [hmul, map_zero]
    exact hz ⟨algebraMap C S (g : C), Set.mem_image_of_mem _ g.property⟩

end HodgeConjecture
