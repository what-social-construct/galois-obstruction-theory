module

public import GaloisObstructionTheory.Hodge.Boundary.DifferentBaseChange
public import GaloisObstructionTheory.Hodge.Boundary.NoetherDifferentRamification
public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtensionLocalization
public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtensionSupport
public import GaloisObstructionTheory.Hodge.Boundary.ProjectorRamification
public import GaloisObstructionTheory.Hodge.Boundary.Examples.CharacteristicTwoField
public import GaloisObstructionTheory.Hodge.Boundary.Examples.CharacteristicTwoGeneric
public import GaloisObstructionTheory.Hodge.Boundary.Examples.GroebnerRankThreeSpecialization
public import GaloisObstructionTheory.Hodge.Boundary.Examples.SquareCoverTensor
public import GaloisObstructionTheory.Hodge.Collision.Agreement
public import GaloisObstructionTheory.Hodge.Collision.BaseChange
public import GaloisObstructionTheory.Hodge.Collision.CollisionComplexFibers
public import GaloisObstructionTheory.Hodge.Collision.DiagonalRigidity
public import GaloisObstructionTheory.Hodge.Collision.FiniteSeparableDecomposition
public import GaloisObstructionTheory.Hodge.Collision.IdempotentComparison
public import GaloisObstructionTheory.Hodge.Collision.MarkedRecovery
public import GaloisObstructionTheory.Hodge.Collision.ProjectorReadout
public import GaloisObstructionTheory.Hodge.Collision.ResidueComplexReassembly
public import GaloisObstructionTheory.Hodge.Collision.ResidualPointCriterion
public import GaloisObstructionTheory.Hodge.Correspondence.OrbitPoints
public import GaloisObstructionTheory.Hodge.Correspondence.SplitCyclePushforward
public import GaloisObstructionTheory.Hodge.LinearAlgebra.MarkedAugmentedAlgebraDecomposition
public import GaloisObstructionTheory.Hodge.LinearAlgebra.PolarizedDegreeComparison
public import GaloisObstructionTheory.Hodge.Realization.Betti.Examples.SplitGaloisMarkedComparison
public import GaloisObstructionTheory.Hodge.Realization.Betti.Examples.SplitSingularComparison
public import GaloisObstructionTheory.Hodge.Realization.Betti.RelativeCochains
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowComposition
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowDiagonal
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowProjector
public import GaloisObstructionTheory.Hodge.Realization.Chow.CollisionCorrespondenceDetection
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinOrdinaryChow
public import GaloisObstructionTheory.Hodge.Realization.Chow.BoundedModuleFibers
public import GaloisObstructionTheory.Hodge.Realization.Chow.BoundedProjectiveReassembly
public import GaloisObstructionTheory.Hodge.Realization.Chow.ClopenProjectiveComplex
public import GaloisObstructionTheory.Hodge.Realization.Chow.CollisionChernCharacter
public import GaloisObstructionTheory.Hodge.Realization.Chow.ReassemblyEulerCoordinates
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueFamilyRankEquiv
public import GaloisObstructionTheory.Hodge.Realization.Chow.CycleEquivalenceComparison
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrbitBasis
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrbitPullback
public import GaloisObstructionTheory.Hodge.Realization.Chow.FiniteEtaleChow
public import GaloisObstructionTheory.Hodge.Realization.Chow.FiniteEtaleComposition
public import GaloisObstructionTheory.Hodge.Realization.Chow.GaloisProjector
public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitChernCharacter
public import GaloisObstructionTheory.Hodge.Realization.Hodge.CollisionDegreeZero
public import GaloisObstructionTheory.Hodge.SheafCohomology.CechComplex
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousH0
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleH0
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionStalkProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSheafComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleStalkAction
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousExactness
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleInjectiveAcyclicity

/-!
# Collision, inertia, and geometric realizations

The foundations derive contact and the Noether different from the diagonal
ideal and compare them with the obstruction to extending the generic
projector. The Galois sheet results and Chow projector interfaces record
the hypotheses for boundary extension. Affine evaluation identifies the
collision algebra with the product of its scheme residue fields. Reindexing
the closed points by double cosets and identifying their fields recovers
the fixed-field product as an algebra over the left tensor factor. Every
module over the collision algebra decomposes naturally into residue-field
fibers, with each idempotent acting by restriction to its component.
For cochain complexes, these isomorphisms commute with the differentials
and with cochain maps. Both idempotents act by the corresponding coordinate
projections. Bounded complexes of finite modules give bounded representatives
over the residue fields with the same bound on degrees.
In the reverse direction, tensoring a product of residue-field complexes
with the residue field at a point recovers the specified complex there.
For a bounded family with finite-dimensional terms, this product is a
bounded complex of finitely generated projective modules. Integral Euler ranks
identify the family quotient with the integer functions on the closed points.
Extension of scalars to a clopen followed by restriction selects exactly its ranks.
The finite split example constructs
the Chow and Betti realizations of the same marked residual ideal and proves
the comparison of projector actions on rational singular cohomology in degree zero.
Given equivariant split evaluation, the scalar-extension projection sends
a split point to its Galois orbit. Orbit sums of split point correspondences
give the indicator basis of the invariant matrices. The étale fiber length
formula identifies each orbit sum with the pullback class of its base point
cycle. Pullback followed by the split Chow matrix map gives a linear
equivalence from rational base cycles to invariant matrices.
In compatible equivariant split presentations, finite pushforward
commutes with scalar-extension pullback on rational cycles.
The triple-product comparison carries rational cycle composition to
split Chow composition in these presentations.
The zero-dimensional quotient identifies rational Chow classes on the
base with these cycles and realizes them by the same invariant matrices.
The comparison preserves the product on Chow classes in compatible
pair and triple presentations. The invariant matrix algebra is the
centralizer of the permutation action. The full relative diagonal class
maps to the identity matrix. The partial diagonals of the two clopen
components map to the projectors onto equal and unequal pairs, respectively.
Ordinary rational zero-cycles on the split scheme give the same matrices.
In point coordinates, split pullback is precomposition and pushforward
sums over the fibers of the label map. The degree-zero Chern character sends
a bounded family to its Euler-rank cycle. On the original collision scheme
the complexes are over the residue fields of its closed points. The map
descends through quasi-isomorphism and cone relations and intertwines each
of the two clopen projectors with ordinary Chow pullback and pushforward.
The comparison of two linear class maps identifies the kernel of the
quotient map from homological to numerical classes. A positive definite
quadratic form also detects equality of endomorphisms once its geometric
construction and its degree identity are supplied.

For a continuous map of pairs, pullback on relative singular cohomology
commutes with forgetting supports to absolute rational cohomology.

For the affine collision, the constant finite pushforward stalk realizes the
sheet permutation module and its diagonal projector. The exact finite
pushforward compares source and base étale cohomology in every degree.
The discrete pushforward stalk also gives continuous absolute Galois cochains
and their induced diagonal projector on cohomology.
Short exact sequences of sheaves give short exact underlying continuous
cochain complexes and natural connecting maps.
The stalk of the skyscraper sheaf at the field's geometric point is the
continuous coinduction of its coefficient module from the trivial group.
The continuous homogeneous complex of this representation contracts in
positive degrees, giving vanishing for the stalks of injective étale sheaves.
The geometric skyscraper also has vanishing positive étale cohomology by
the exact point adjunction. In both theories the connecting map gives a
cokernel description when the next cohomology group of the middle term vanishes.
Over the field, taking the germ at the geometric point identifies global
sections with invariant stalk vectors. This gives the natural degree-zero
comparison with continuous cohomology. Dimension shifting through the
skyscraper unit extends it naturally to all degrees on underlying abelian
groups. The composite with the finite pushforward comparison intertwines
the collision diagonal projectors. In degree zero and for the constant
sheaf the description is the fixed part of the permutation module.
-/
