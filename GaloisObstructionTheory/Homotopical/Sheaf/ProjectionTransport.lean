module

public import GaloisObstructionTheory.Homotopical.Sheaf.Equivalence

@[expose] public section

/-!
# Transport of complementary harmonic projections

The harmonic projection theorem is from `lean/Sheaf/Rotation.lean` in
homotopical-encrypt, commit `02eb5a22396207860e3f9d1dd8ef1adb2bba23c9`.
The upstream MIT notice accompanies this module in `Homotopical/LICENSE`.
-/

set_option autoImplicit false

noncomputable section

namespace HomotopicalEncryption.Sheaf.CellularSheaf.IsometricCochainEquiv

variable {Vertex Edge Face : Type*}
  [Fintype Vertex] [Fintype Edge] [Fintype Face]
  {X : OrientedTwoComplex Vertex Edge Face} {F G : CellularSheaf X}

/-- Harmonic projection commutes with the actual transported presentation. -/
theorem harmonicOneProjection_naturality
    (e : IsometricCochainEquiv F G) (b : F.C1) :
    G.harmonicOneProjection (e.degreeOne b) =
      e.degreeOne (F.harmonicOneProjection b) := by
  change G.harmonicOneSubspace.starProjection (e.degreeOne b) =
    e.degreeOne (F.harmonicOneSubspace.starProjection b)
  rw [← e.map_harmonicOneSubspace]
  simpa using Submodule.starProjection_map_apply e.degreeOne
    F.harmonicOneSubspace (e.degreeOne b)

/-- The same cochain isometry transports projection onto the orthogonal complement. -/
theorem kernelNormalizedDegreeOneLaplacian_naturality
    (e : IsometricCochainEquiv F G) (b : F.C1) :
    G.kernelNormalizedDegreeOneLaplacian (e.degreeOne b) =
      e.degreeOne (F.kernelNormalizedDegreeOneLaplacian b) := by
  rw [kernelNormalizedDegreeOneLaplacian_apply, kernelNormalizedDegreeOneLaplacian_apply,
    map_sub, e.harmonicOneProjection_naturality]

end HomotopicalEncryption.Sheaf.CellularSheaf.IsometricCochainEquiv
