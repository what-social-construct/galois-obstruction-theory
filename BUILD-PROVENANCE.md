# Source revisions

The initial extraction uses local copies from the listed commits. The destination replaces the source module prefix and retains the original declaration names. Entry modules collect the copied theorems and subsequent proofs under the new package. Lake depends on Mathlib and its pinned dependencies.

| Source | Commit | Source directory | Destination |
| --- | --- | --- | --- |
| [Jacobian collision geometry](https://github.com/what-social-construct/jacobian-collision-geometry/tree/eae220689848f0222e51bd2fb2171dc277e3f92f) | `eae220689848f0222e51bd2fb2171dc277e3f92f` | `CollisionIdeals/` | `GaloisObstructionTheory/Jacobian/` |
| [Hodge conjecture](https://github.com/what-social-construct/HodgeConjecture/tree/41389c557322fceccfad1fa0a2d7eb0e72b331b5) | `41389c557322fceccfad1fa0a2d7eb0e72b331b5` | `HodgeConjecture/` | `GaloisObstructionTheory/Hodge/` |
| [Homotopical encryption](https://github.com/what-social-construct/homotopical-encrypt/tree/0172f4153e25305262659c83eb15f3fcc7856fc1) | `0172f4153e25305262659c83eb15f3fcc7856fc1` | `lean/` | `GaloisObstructionTheory/Homotopical/` |

Each entry includes the required local imports from its source. The Jacobian selection starts with the general collision, residual, and generic fiber modules and retains the comparison to the actual target boundary. The Hodge selection centers on the collision different, finite split realizations, Chow projector interfaces, and the explicit Čech complex. The homotopical selection consists of the Helfer fragment and the cellular cochain machinery used by that fragment.

The Jacobian source pins Lean 4.28.0. The copies use the module declarations and public import convention from its Lean 4.35 port. The graph presentation stays public and keeps its private helpers out of the exported definition body. The copies of `FiberProduct/UniversalProperty`, `Galois/NormalClosure`, `GenericFiber/FunctionField`, and `GenericFiber/CollisionDiagonal` also incorporate the port's proof compatibility edits. [Lean 4.35 port](https://github.com/what-social-construct/jacobian-collision-geometry/tree/67872a1b3e6c6a85e6c93ac0079b023282bc1510).

The copy of `Galois/DecompositionSheets` uses the subgroup conjugation proof from the Hodge version of the same theorem to handle the Mathlib coercion in Lean 4.35. `Normalization/BaseTransversality` uses the current Mathlib coefficient and support API. `Galois/PolynomialCollisionPair` and `Keller/ConjugateInvariantObstruction` make the applications of the conjugate maps explicit. `Normalization/DivisorialHeight` and `Keller/DivisorVisibility` express prime heights using the current public `Ideal.height` API.

The Jacobian and homotopical copies carry their respective upstream MIT licenses. The copied Jacobian `FiniteNormalClosure` and Hodge `CechComplex` modules retain their upstream attribution to Axiom Stacks and the corresponding Apache 2.0 notices. [Jacobian MIT](GaloisObstructionTheory/Jacobian/LICENSE), [Jacobian Axiom Stacks](GaloisObstructionTheory/Jacobian/General/Galois/AXIOM-STACKS-LICENSE), [homotopical MIT](GaloisObstructionTheory/Homotopical/LICENSE), [Hodge Axiom Stacks](GaloisObstructionTheory/Hodge/third_party/axiom-stacks/LICENSE).

## Subsequent selections

The three Collision Ideals source files were untracked in the source checkout at HEAD `eae220689848f0222e51bd2fb2171dc277e3f92f`. These SHA-256 hashes identify the source contents before the local module and Lean 4.35 changes.

| Source path | Source SHA-256 | Local module |
| --- | --- | --- |
| `CollisionIdeals/General/Galois/CollisionFactorWitness.lean` | `d332698db4da3a949de158fe66d7dbdc93ed265083395d142bcb24e0541cce32` | [Selected evaluation](GaloisObstructionTheory/Jacobian/General/Galois/CollisionFactorWitness.lean) |
| `CollisionIdeals/General/Galois/CollisionFactorDegree.lean` | `b467ec49a74617bba864fd141aba34bc0014f3cd79ea01e0e55f686d181286c6` | [Field image and degree](GaloisObstructionTheory/Jacobian/General/Galois/CollisionFactorDegree.lean) |
| `CollisionIdeals/General/Keller/CollisionEtale.lean` | `32150b45f5343a086ced8b6b91509b703ae7b471b58d6167761eeca333ae56ae` | [Étale collision algebra](GaloisObstructionTheory/Jacobian/General/Keller/CollisionEtale.lean) |

The selected map uses general pair evaluation at $(\iota,g\iota)$ as an $L$-algebra map, with $L$ acting through $\iota$ on the target. The local comparison proves the compositum and fixed-field descriptions of its image and identifies the identity coordinate with tensor multiplication followed by the marked embedding. [Pair evaluation](GaloisObstructionTheory/Jacobian/General/FiberProduct/Evaluation.lean), [fixed-field comparison](GaloisObstructionTheory/Jacobian/General/Galois/CollisionFactorComparison.lean).

The residual selection adapts the affine quotient map, its scalar extension,
surjectivity, and the clopen kernel computation from Collision Ideals commit
`e3b8a200de998e808a61ed2b76bd36db5d0156b8`. The maps use the existing
coordinate-image algebra instances. The local flat-base-change proof
continues to give the kernel for finitely generated diagonal ideals, and
the existing product equivalence now commutes with the quotient map and
the residual projection. [Local module](GaloisObstructionTheory/Jacobian/General/GenericFiber/ResidualBaseChange.lean).

| Source path | Source SHA-256 |
| --- | --- |
| [`CollisionIdeals/General/ResidualCollision/GenericBaseChange.lean`](https://github.com/what-social-construct/jacobian-collision-geometry/blob/e3b8a200de998e808a61ed2b76bd36db5d0156b8/CollisionIdeals/General/ResidualCollision/GenericBaseChange.lean) | `8d39ab2a96a491f5e30b439fe4bd7495a420b4b4c3a7d605317b62b3aaeaec33` |
| [`CollisionIdeals/General/ResidualCollision/GenericComparison.lean`](https://github.com/what-social-construct/jacobian-collision-geometry/blob/e3b8a200de998e808a61ed2b76bd36db5d0156b8/CollisionIdeals/General/ResidualCollision/GenericComparison.lean) | `81074561f4b2709a0eff82f9fbd77daba603c26957f6d47e4d024c5c63a6bd96` |

The polynomial automorphism selection uses the initial Jacobian pin `eae220689848f0222e51bd2fb2171dc277e3f92f`. The copied declarations keep their names and proof bodies with local module headers and imports. The birational Keller result applies in every finite dimension and lives under `General/Keller` here. That module adds the local equivalence between collision vanishing and polynomial invertibility by base change of the affine diagonal and the generic dimension calculation.

| Source path | Source SHA-256 | Local module |
| --- | --- | --- |
| `CollisionIdeals/General/Automorphism/Criteria.lean` | `551e8b6a43c97dc471ce926d44217daa77ee08909116c537aface32b6f9b29a3` | [Polynomial inverse criteria](GaloisObstructionTheory/Jacobian/General/Automorphism/Criteria.lean) |
| `CollisionIdeals/Planar/Research/Vanishing/BirationalAutomorphism.lean` | `f3b52b4595add8a0078966026ac405935bcb2393960055382ae8ec33baac8cc6` | [Birational Keller criterion](GaloisObstructionTheory/Jacobian/General/Keller/BirationalAutomorphism.lean) |

The Homotopical selection adapts the matrix and coordinate formula from `lean/Laplacian/Grassmannian/Metric.lean` at `3ac164b2d1e3cdc2b75b3c2580902de403f65255`. The local proof recovers the subspace by taking the range of the represented map. This makes the extraction independent of the normalized Laplacian and chordal distance modules. [Source](https://github.com/what-social-construct/homotopical-encrypt/blob/3ac164b2d1e3cdc2b75b3c2580902de403f65255/lean/Laplacian/Grassmannian/Metric.lean), [local projector coordinates](GaloisObstructionTheory/Homotopical/Laplacian/Grassmannian/OrthogonalProjector.lean).

The singular cochain selection uses Hodge source commit `4019d03aecb8ba1aca1fc428313100065ba941a0`. The files have the same names under `HodgeConjecture/Realization/Betti/` upstream and `GaloisObstructionTheory/Hodge/Realization/Betti/` here. The naturality copy omits two constant-class convenience lemmas and their path-connectedness imports. [Source directory](https://github.com/what-social-construct/HodgeConjecture/tree/4019d03aecb8ba1aca1fc428313100065ba941a0/HodgeConjecture/Realization/Betti).

| File | Source SHA-256 | Local SHA-256 |
| --- | --- | --- |
| `SimplicialCochains.lean` | `9fee406269d3c3ef7e71dabec8eba6a86614dc196a1ead5565add0cc8c609a6e` | `9fee406269d3c3ef7e71dabec8eba6a86614dc196a1ead5565add0cc8c609a6e` |
| `SingularCochains.lean` | `269a59ccbbd1d75a3133773b6074c9761b65d66b892c2583ad4034b1779087b7` | `033f481920fe43a8eb8b35c6e3caea734adc999a778bbd08e9486bfccdd359d6` |
| `SingularDegreeZeroNaturality.lean` | `25edf70e6900156a7d5a5f24f0e4e345b3ce9ffac174943722c271394cd79052` | `ed58441bfef7575de29c66d0e29b07d07743ea104a832fc6b11ce70212215050` |

The degree-one harmonic projection comparison takes `IsometricCochainEquiv.harmonicOneProjection_naturality` from `lean/Sheaf/Rotation.lean` at homotopical-encrypt commit `02eb5a22396207860e3f9d1dd8ef1adb2bba23c9`. The source file has SHA-256 `127a4c21a82df9b03dce1a383ccd22459f33de6cf616f41343c99131e08eb3d8`. The theorem statement and proof are copied verbatim. The local module imports the existing cellular cochain isometries. Its second theorem derives transport of the orthogonal complement by subtracting the harmonic projection from the identity. [Pinned source](https://github.com/what-social-construct/homotopical-encrypt/blob/02eb5a22396207860e3f9d1dd8ef1adb2bba23c9/lean/Sheaf/Rotation.lean#L85-L94), [local comparison](GaloisObstructionTheory/Homotopical/Sheaf/ProjectionTransport.lean), [upstream MIT notice](GaloisObstructionTheory/Homotopical/LICENSE).

The existing copies of `Sheaf/Cellular`, `Sheaf/Morphism`, `Sheaf/Hodge`, `Sheaf/Equivalence`, and `Helfer/CochainModel` agree outside import paths with Homotopical Encrypt commit `e619391ec7d40c5349ebe31846e24461e0b49649`. The harmonic representative isomorphism is local work on those modules. [Source directory](https://github.com/what-social-construct/homotopical-encrypt/tree/e619391ec7d40c5349ebe31846e24461e0b49649/lean), [harmonic cohomology](GaloisObstructionTheory/Homotopical/Sheaf/HarmonicCohomology.lean).

The cycle pullback selection uses the initial Hodge pin `41389c557322fceccfad1fa0a2d7eb0e72b331b5`. The point-support module changes only its import path. The finite-fiber module adopts the actual local multiplicity and the ungraded linear map on integral supports. Finite support here follows from the pinned Mathlib theorem on finite preimages. The étale multiplicity computation and the comparison with the split Chow orbit class are local proofs. [Source directory](https://github.com/what-social-construct/HodgeConjecture/tree/41389c557322fceccfad1fa0a2d7eb0e72b331b5/HodgeConjecture/Cycles).

| Source path | Source SHA-256 | Local module |
| --- | --- | --- |
| `HodgeConjecture/Cycles/PointSupport.lean` | `4e50076bf3800f1528d967bf288b62565714b976cb82ee926d4068049dc51905` | [Point support](GaloisObstructionTheory/Hodge/Cycles/PointSupport.lean) |
| `HodgeConjecture/Cycles/FiniteFiberPullback.lean` | `02625b2baaf3da098ee20413741a6c51d377a5fb336821787a1a99821795f372` | [Finite-fiber cycle pullback](GaloisObstructionTheory/Hodge/Cycles/FiniteFiberPullback.lean) |

The finite pushforward selection uses the same Hodge pin. The local map
uses a linear combination of image supports, with the residue degree
from pinned Mathlib as its weight. The degree tower and the coefficient
proof are adapted to that map and use Mathlib's finite preimage theorem.
[Local finite pushforward](GaloisObstructionTheory/Hodge/Cycles/FinitePushforward.lean).

| Source path | Source SHA-256 |
| --- | --- |
| `HodgeConjecture/Cycles/FinitePushforward.lean` | `62615d5caf74f17f6c57a206ae70a3f2d564d201a629d32fa358355a8c0cad48` |
| `HodgeConjecture/Cycles/FinitePushforwardCoefficients.lean` | `82c02193ed7e58f0194cfaefbee7cc49f892f26d3f5757640d2362e22c79feef` |
| `HodgeConjecture/Cycles/FinitePushforwardComposition.lean` | `0bde0a67e6ada4917fa86f70974da24bc436dfd4d9faace561c08d8bb6f899d6` |

The zero-dimensional Chow quotient adapts the integral-curve index,
principal-divisor relation span, and quotient maps from
`HodgeConjecture/Realization/Chow/Examples/SplitRationalEquivalence.lean`
at the initial Hodge pin `41389c557322fceccfad1fa0a2d7eb0e72b331b5`.
The source SHA-256 is `68282c797811d8fe7959d25f954e626201afaa095e7015840ba18af1fba80d2f`.
The dimension proof uses the actual closed immersion into a discrete
scheme, so the construction also applies to the nonsplit base.
[Pinned Hodge file](https://github.com/what-social-construct/HodgeConjecture/blob/41389c557322fceccfad1fa0a2d7eb0e72b331b5/HodgeConjecture/Realization/Chow/Examples/SplitRationalEquivalence.lean),
[local quotient](GaloisObstructionTheory/Hodge/Cycles/ZeroDimensionalChow.lean).

The finite symmetry selection takes the permutation action and the
matrix commutation criterion from `lean/PvsNP/FiniteSymmetry.lean`
at P-vs-NP commit `96fa380608e2ac9af02e088f1484b2f8acd98da9`.
The source SHA-256 is `3f4fe8ffa91dbb0aca72eacd25167127835d8f89b8816896c980716c981ed712`.
The local import points to the existing orbit-matrix module, which
is byte-identical to the pinned `lean/PvsNP/GaloisOrbitMatrices.lean`.
The pinned MIT notice is identical to the notice linked below.
[Pinned source](https://github.com/what-social-construct/P-VS-NP/blob/96fa380608e2ac9af02e088f1484b2f8acd98da9/lean/PvsNP/FiniteSymmetry.lean),
[local adaptation](GaloisObstructionTheory/Hodge/LinearAlgebra/InvariantMatrixAlgebra.lean),
[MIT license](GaloisObstructionTheory/Homotopical/LICENSE).

### P-vs-NP source exports

The Galois repository owns [orbit matrices](GaloisObstructionTheory/Hodge/LinearAlgebra/OrbitMatrices.lean), the shared [permutation commutant criterion](GaloisObstructionTheory/Hodge/LinearAlgebra/InvariantMatrixAlgebra.lean) and the [quotient-annihilator/colon identity](GaloisObstructionTheory/Hodge/Collision/OffDiagonal.lean). Both checkouts use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. P-VS-NP builds from the three pinned source exports listed in its [reviewed manifest](https://github.com/what-social-construct/P-VS-NP/blob/418e4e22a5a0b1b5a7ed1d894cfd54630f662ad4/lean/galois-exports.json).

Downstream commit `d50c187959117f342fdfb0ccdeffb716a526cc49` introduced the forwarding `PvsNP.GaloisOrbitMatrices` import and the export manifest at Galois revision `4f8a63cd946ab4a99d4fffe2bd42c1043f5c7d4a`. Its verifier matched all three exports to Git objects at that revision. The orbit module is a whole-file export with SHA-256 `07349c8b74bdba9a3d305561e79d79719c5aaa1a8fa959bba096a6a0d1347619`. The other entries select the commutant and quotient-annihilator proofs. An isolated build elaborated all three exported modules, the three downstream modules `PvsNP.GaloisOrbitMatrices`, `PvsNP.FiniteSymmetry` and `PvsNP.ReadoutResidual`, and the direct consumer `PvsNP.OrientationContact`. [Pinned downstream manifest](https://github.com/what-social-construct/P-VS-NP/blob/d50c187959117f342fdfb0ccdeffb716a526cc49/lean/galois-exports.json), [export verifier](https://github.com/what-social-construct/P-VS-NP/blob/d50c187959117f342fdfb0ccdeffb716a526cc49/python/galois_exports.py).

The downstream project owns its finite-symmetry consequences and its readout normal forms over arbitrary commutative rings, including nonreduced rings. Candidates for the next shared use are `PvsNP.disclosure_eq_iff_direction_in_ker` for affine fibers, `PvsNP.BranchCertificate.one_mem_iff_branch_certificates` for a divisor and its open complement, and `finite_and_finrank_le_of_generator_mul_span` for spans stable under multiplication by algebra generators. The curve normalization, rank minors and permanent-completion conditions are application data. A future public shared package can replace the pinned exports behind the same forwarding imports. [Finite symmetry](https://github.com/what-social-construct/P-VS-NP/blob/0f4dac164889b7b82ec904d363fa61b9fc486a4f/lean/PvsNP/FiniteSymmetry.lean), [readout residuals](https://github.com/what-social-construct/P-VS-NP/blob/0f4dac164889b7b82ec904d363fa61b9fc486a4f/lean/PvsNP/ReadoutResidual.lean).

### Ordinary split Chow groups and cohomology with supports

The ordinary split Chow comparison specializes Hodge's structurally graded construction to dimension-zero supports in the main library. On a discrete finite scheme every integral support has dimension zero and the principal-divisor index is empty. The local maps reuse residue-degree pushforward and fiber-length pullback. The companion also computes the ordinary diagonal matrix using Hodge's original graded class map and finite pushforward. The source `HodgeConjecture/Realization/Chow/Examples/SplitOrdinaryChow.lean` at `5fb923f88b49ba8164bc3cf8d9a83d977c3df813` has SHA-256 `b8eeb650aabfd00fb6b9c8cff2882f645b90ccf84165737597e4bc2104bfe36f`. [Upstream proof](https://github.com/what-social-construct/HodgeConjecture/blob/5fb923f88b49ba8164bc3cf8d9a83d977c3df813/HodgeConjecture/Realization/Chow/Examples/SplitOrdinaryChow.lean), [local comparison](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitOrdinaryChow.lean), [Artin projectors](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinOrdinaryChow.lean), [structurally graded projectors](research/HodgeComparison/HodgeComparison/OrdinaryProjectors.lean).

The degree-zero Chern comparison uses the pinned Mathlib definition `HomologicalComplex.eulerChar`. A bounded cochain complex of finite-dimensional vector spaces over each split point provides the finite support and finite ranks for its alternating sum. The local comparison gives those integral weights to the reduced point cycles. The clopen operation is ordinary pullback followed by finite pushforward along the inclusion of the marked labels. The archived homotopical-encrypt routine also evaluates the degree-zero component at a supplied rank. [Pinned Euler characteristic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/EulerCharacteristic.lean#L148), [archived rank formula](https://github.com/what-social-construct/homotopical-encrypt/blob/1ed8d55b67f266414cb7b1c55858f8b5566d4013/docs/archive/python/src/primitives/k_theory.py#L295), [ordinary clopen action](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitClopenAction.lean), [Euler-rank comparison](GaloisObstructionTheory/Hodge/Realization/Chow/SplitEulerRank.lean).

The split-family Grothendieck group and its Chern character are local constructions. The Euler–Poincaré proof uses Mathlib’s module-category homology, and cone additivity uses its cochain mapping cone. The quotient takes families of bounded representatives as generators. Pointwise quasi-isomorphisms and mapping-cone triangles generate its relations. The induced additive map agrees with the Euler-rank cycle on generators and commutes with clopen restriction and extension by zero on virtual classes. [Euler–Poincaré formula](GaloisObstructionTheory/Hodge/Realization/Chow/SplitEulerHomology.lean), [cone additivity](GaloisObstructionTheory/Hodge/Realization/Chow/SplitEulerCone.lean), [Grothendieck group presentation](GaloisObstructionTheory/Hodge/Realization/Chow/SplitPerfectK0.lean), [descended Chern character](GaloisObstructionTheory/Hodge/Realization/Chow/SplitChernCharacter.lean).

The residue-field presentation generalizes the constant-field group and its projector to dependent families of fields. The Euler-rank class uses the scheme residue field at each point and ordinary rational point cycles. The clopen square reuses the repository’s finite fiber-length pullback and residue-degree pushforward. On the tensor-square spectrum, Mathlib’s Artinian spectrum instances supply finiteness and discreteness. The collision specialization uses the existing geometric inclusions and their complementary ranges. [Family presentation](GaloisObstructionTheory/Hodge/Realization/Chow/ResiduePerfectK0.lean), [point coefficients](GaloisObstructionTheory/Hodge/Realization/Chow/ResidueEulerRank.lean), [geometric push-pull](GaloisObstructionTheory/Hodge/Realization/Chow/NonsplitClopenAction.lean), [collision specialization](GaloisObstructionTheory/Hodge/Realization/Chow/CollisionChernCharacter.lean).

The comparison with the double-coset fields uses the pinned Artinian product theorem and the affine-scheme residue-field isomorphism. The collision specialization uses finite separability for reducedness, finite-dimensionality for the Artinian property, and the left tensor factor for the scalar action. It compares evaluations with the existing fixed-field projections and computes the two geometric selectors in these coordinates. [Artinian product](GaloisObstructionTheory/Hodge/Collision/ArtinianResidueProduct.lean), [quotient field comparison](GaloisObstructionTheory/Hodge/Collision/FactorResidueField.lean), [collision product](GaloisObstructionTheory/Hodge/Collision/CollisionResidueProduct.lean), [selectors](GaloisObstructionTheory/Hodge/Collision/ResidueProductProjectors.lean).

The natural isomorphism of cochain complexes uses the module-fiber decomposition degreewise. The two collision squares are equalities of cochain maps. Bounded representatives are built using Mathlib’s scalar extension of finite modules over the scheme residue fields. All three modules were developed here against the pinned Mathlib revision. [Cochain comparison](GaloisObstructionTheory/Hodge/Collision/ArtinianComplexFibers.lean), [marked projectors](GaloisObstructionTheory/Hodge/Collision/CollisionComplexFibers.lean), [bounded representatives](GaloisObstructionTheory/Hodge/Realization/Chow/BoundedModuleFibers.lean).

The reverse comparison uses the element of the coordinate ring supported at one point and tensor balancing to evaluate the fiber of the product. The counit sends a pure tensor to scalar multiplication on the chosen coordinate. Its triangle with the earlier unit gives the equivalence of the ordinary cochain categories. Both reassembly modules were proved here. [Residue module](GaloisObstructionTheory/Hodge/Collision/ResidueFiberReassembly.lean), [cochain equivalence](GaloisObstructionTheory/Hodge/Collision/ResidueComplexReassembly.lean).

The bounded projective reassembly proof was developed here. Its concluding statement supplies the strict lower and upper degree bounds and the termwise finite generation and projectivity used by AxiomMath/Stacks at revision `f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). Axiom's external proof of Tag 0FDH also takes derived identifications of the chosen representatives. The local module imports only project modules and Mathlib. All seven public declarations were checked through the package import and use only `propext`, `Classical.choice`, and `Quot.sound`. Its degreewise finite-free retraction specializes [`Module.Finite.exists_comp_eq_id_of_projective`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Finiteness/Projective.lean#L28). For a finite group cover, the [Jacobian trace-dual proof](https://github.com/what-social-construct/jacobian-collision-geometry/blob/a645d38c35132d599e2272dd4c964b2199343ae3/CollisionIdeals/Planar/Research/GaloisTrace.lean#L91) specifies the section and retraction from a frame. [Local proof](GaloisObstructionTheory/Hodge/Realization/Chow/BoundedProjectiveReassembly.lean), [pinned affine theorem](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/StacksFrontier/AlgebraicGeometry/Perfect/GrothendieckGroupAffine/Perfect.lean#L185), [upstream dependency lock](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/lake-manifest.json).

At the integral residue-family checkpoint the isolated main package built in 4,439 Lake jobs, with all 346 project modules reachable. The tagged manuscript contains the comparison in Theorem 4.1 and equation (23). Its 1,056 formulas carry MathML, including all 22 diagrams with textual descriptions.

The [affine Grothendieck group companion](research/AffineK0/lake-manifest.json) pins AxiomMath/Stacks at `f56a316ddf7a930906d88b78d6f9a2668cffd0cf`. The main library owns the integral family quotient, its Euler-rank isomorphism, and the clopen summand of a module. The companion connects those constructions to Axiom's projective and triangulated groups. Its [ring-derived comparison](research/AffineK0/AffineK0/RingDerived.lean) uses the pinned proof of Stacks Tag 0FCU. Its sheaf pull-push comparison composes the two natural isomorphisms for associated sheaves and applies them to cochain complexes. [Clopen summand and quotient tensor product](GaloisObstructionTheory/Hodge/Collision/IdempotentModuleFibers.lean), [family classification](GaloisObstructionTheory/Hodge/Realization/Chow/ResidueFamilyRankEquiv.lean), [scheme comparison](research/AffineK0/AffineK0/Comparison.lean), [verification status](SEMANTIC-PARITY.md).

### Affine scheme Grothendieck group verification

The full `lake -d research/AffineK0 build` completed 10,953 Lake jobs with the pinned AxiomMath/Stacks sources. A subsequent Lean file importing `AffineK0` audited 21 project declarations and the two upstream declarations for Tags 08EB and 0FDH. Every axiom list contained only `propext`, `Classical.choice`, and `Quot.sound`. The project audit covered the comparison on family generators, uniqueness, the diagonal and residual clopen actions, their sum, and the pull–push formula on bounded representatives. [Scheme equivalence](research/AffineK0/AffineK0/Comparison.lean), [geometric action](research/AffineK0/AffineK0/GeometricClopen.lean), [marked sheaf functors](research/AffineK0/AffineK0/MarkedSheafActions.lean), [dependency revisions](research/AffineK0/lake-manifest.json).

The relative cochain selection retains the kernel of restriction, inclusions, pullbacks of pairs, identity, composition, and naturality of the map to absolute cohomology. The source files are under `HodgeConjecture/Realization/Betti/` at `fbea2d17bda31337dfd4b2130ba4c5e6a0c590b4`. The copy uses the existing simplicial cochain module directly in place of its upstream wrappers. The singular comparison uses the subcomplex of simplices contained in a subset, for spaces in any universe. [Upstream source directory](https://github.com/what-social-construct/HodgeConjecture/tree/fbea2d17bda31337dfd4b2130ba4c5e6a0c590b4/HodgeConjecture/Realization/Betti), [local relative and singular maps](GaloisObstructionTheory/Hodge/Realization/Betti/RelativeCochains.lean).

| Source file | SHA-256 |
| --- | --- |
| `RelativeCochains.lean` | `f6e520082ba476477fdbaaabefd084dedcc38d8f0fd674a09d6a1f97533dee11` |
| `RelativeCochainsNaturality.lean` | `7b2f493c89619f7cfdc2f9f4689908b41956db36cd6d48b5b78ef004d9011904` |
| `SingularSubcomplexes.lean` | `8518f6f9b7c317f1bba2b29d425dee405f8f9e79c6291234f440a2de2444d53f` |

The quadratic branch calculation is local. It uses the existing contact quotient, the image of the diagonal annihilator, and Mathlib's monic polynomial quotient. The tensor comparison carries multiplication to evaluation on the diagonal branch. [Quadratic collision](GaloisObstructionTheory/Hodge/Boundary/Examples/SquareCover.lean), [tensor presentation](GaloisObstructionTheory/Hodge/Boundary/Examples/SquareCoverTensor.lean).

The companion under `research/HodgeComparison/` depends on the main package by relative path and on Hodge commit `28a519c11319c6fca2d9a2243ceb3571cbb5bab4`. At the time of selection, the Hodge finite-point branch included proof repairs to the affine chart, the singleton complement, and the supported Gysin calculation. The companion retains the corrected source of those three modules and the two downstream finite-point modules, with their internal imports redirected. Each filename below is relative to `HodgeConjecture/` upstream. The local copies use the same basenames under `research/HodgeComparison/HodgeComparison/Selection/`. The selected-source hashes precede import relocation. [Pinned Hodge checkpoint](https://github.com/what-social-construct/HodgeConjecture/tree/28a519c11319c6fca2d9a2243ceb3571cbb5bab4), [companion sources](research/HodgeComparison/HodgeComparison/Selection), [comparison theorems](research/HodgeComparison/HodgeComparison.lean).

| Upstream source | Checkpoint SHA-256 | Selected source SHA-256 |
| --- | --- | --- |
| `Geometry/ProjectiveLineAffineChart.lean` | `9739d9ccf20c95e51512daf01a9c81dac416dbf5a10883df9662fbd0ab7e3d20` | `3df8f69e9cc65f15c1af74452c7520d88a6ada5cf710a72eb5a0a1ed81c77443` |
| `Realization/Betti/Examples/ProjectiveLineFinitePointSupport.lean` | `362a8dfa6ad010e9255fef5d5b0f32d2743e26c614e8be6811cac7969cd88e31` | `dd7539e0f8b2e14a67a09061576f96c288d661fd60cbd6a4756401f6e7871282` |
| `Realization/Betti/ProjectiveLineFinitePointGysin.lean` | `0e4cd8dbafc75324517e4a3b142f378897e221f064c15a7474a4f996e74ed796` | `2415260625794204f316aa5f02d00d5107c6224d763155b33bef91da36219728` |
| `Realization/Chow/ProjectiveLineFinitePoint.lean` | `18a88897af65c82bb67f0c0acb0a7e24ca58471926198b447b324a485686bf02` | `18a88897af65c82bb67f0c0acb0a7e24ca58471926198b447b324a485686bf02` |
| `Realization/DeRham/ProjectiveLineFinitePointComparison.lean` | `5906f07045eb003f41e2285b64422a46f2fd26108210d425614a73b2425534eb` | `5906f07045eb003f41e2285b64422a46f2fd26108210d425614a73b2425534eb` |

### Supported Hodge class of the diagonal

The main library verifies a natural exterior-valued assignment on finite free square-zero tests, the supported kernel, and the normalized class of the collision diagonal. The affine proof uses formal unramifiedness. The collision proof detects the two clopen units on field-valued pairs. The [separate companion](research/HodgeDiagonal/lake-manifest.json) pins the upstream Hodge site and Grothendieck symbol at `72fead102f663d5c7a407964a13dc0cf9d977207`. The end-to-end check of its Ext comparison was deferred. HodgeConjecture at `1dd1b2790bd0530d1a32cab417674dc6551fa984` already supplies affine de Rham coordinates. The generic Ext exports were subsequently checked upstream. [Main collision square](GaloisObstructionTheory/Hodge/Realization/Hodge/CollisionDegreeZero.lean), [upstream diagonal theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/DiagonalClass.lean#L245), [collision specialization and build status](research/HodgeDiagonal/README.md).

The earlier main release build completed 4,461 Lake jobs with all 352 project modules reachable from the public import. The PDF from that build placed Theorem 4.2 and square (25) on page 16. Its 1,106 formulas had MathML and its 23 diagrams had textual descriptions.

### Upstream evidence reviewed on 21 December 2026

The [Hodge build record](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/BUILD_RECORD.md) identifies `83cc782df431af0b0e2ea95c817d3076ebfc7ae0` as the verified package revision. The [report](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/verification-report.json) at `72773bc9f7443e36602e85ec9643975fc927e22c` records Lean 4.35.0, GRH `72fead102f66` and Mathlib `56a005855ea1`. All 14 recorded package hashes matched the Git objects at the verified revision. The upstream report lists 11 declarations with only `propext`, `Classical.choice` and `Quot.sound`. This evidence covers the generic adapters. The [Galois companion](research/HodgeDiagonal/README.md) still has an independent collision-specific build to run.

[Collision Ideals commit `d5e6fbe8`](https://github.com/what-social-construct/jacobian-collision-geometry/commit/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd) records focused Lean 4.28 builds and an axiom audit for the cubic trace and boundary obstruction. [Proof status and declaration names](SEMANTIC-PARITY.md#three-comparison-calculations) distinguish the published results from the written geometric argument. The [planar research notes](PROOF-PLAN.md#collision-ideals) describe a separate local snapshot. This review did not import upstream code, change the Lake pins or rerun upstream Lean builds.

### Companion checks on 23 December 2026

The Galois review used cached Lean imports in the companion checkouts. All declarations checked below used only `propext`, `Classical.choice` and `Quot.sound`. The review left Galois imports and Lake pins unchanged.

**HodgeConjecture, Lean 4.35.0.** We rechecked [81 clopen declarations](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/research/ClopenChowVerification.lean), [198 residual declarations](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/research/GaloisResidual/declarations.txt) and the dependencies of eight residual proofs. All 20 imported Galois sources matched [`70f1621`](https://github.com/what-social-construct/galois-obstruction-theory/tree/70f1621df8f5f4e40dd891aaa5901a232b53ca24). [Hodge revision `4490a8b`](https://github.com/what-social-construct/HodgeConjecture/commit/4490a8b58195622dc58ac00c3a7da754983df762) documents the same Lean proofs as `34c05c627371880d8d4c9034c84aa94b39aca04a`. Hodge reports its own [5,478-job integration build](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/research/working/0071-open-cycle-class.md#L127-L140) and [4,392-job residual build](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/research/GaloisResidual/README.md#L30-L50). We did not repeat those builds. The [collision-specific Ext comparison](research/HodgeDiagonal/README.md) remains pending.

**Collision Ideals, Paper II submission.** The [Lean 4.35.0 submission check](https://github.com/what-social-construct/jacobian-collision-geometry/actions/runs/51149412425) passed for [`planarAffineResidualDecomposition`](https://github.com/what-social-construct/jacobian-collision-geometry/blob/22e8e532391382be579d113e878a3fcb87515ff9/CollisionIdeals/Palomar/PaperTwo/Residual/Solution.lean#L24-L82) at `22e8e532391382be579d113e878a3fcb87515ff9`. The target covers the marked generic presentation, minimal-prime indexing and ideal identities in Theorem 4.4. [Propositions 7.2–7.3 and Corollary 7.4](https://github.com/what-social-construct/jacobian-collision-geometry/blob/22e8e532391382be579d113e878a3fcb87515ff9/paper/paper2.tex#L883-L1004) have written proofs in the submission.

**Collision Ideals, local Lean 4.28.0 research.** At `784f293c4784d6c355f76fe8f6c841581b5db30a` we rechecked `ResidualComponentFiniteness.lean` in `CollisionIdeals/Planar/Research/Vanishing/`. We audited the 59 declarations in `DependencyAudit.lean` and added `planarCollisionIdeal_eq_diagonal_inf_iInf_factorPrimes` for a total of 60. The companion's `DEPENDENCY-AUDIT.txt` counts the 59 together with six Galois declarations. [The proof plan](PROOF-PLAN.md#collision-ideals) records the hypotheses on component finiteness and finite étale rigidity.

### Rosati criterion handoff

Galois owns the module `GaloisObstructionTheory.Hodge.LinearAlgebra.PolarizedDegreeComparison`. Its sole import is `Mathlib.LinearAlgebra.QuadraticForm.Basic`. The complete Lean source has SHA-256 `1f3e47c52d53a4b02fca819996b14a39dfe03e6fd1d7461ff53bba0383ef331b`. Downstream checks applied all three declarations with $c=2g$ and $g>0$ over both $\mathbb Q$ and $\mathbb R$. Each declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](GaloisObstructionTheory/Hodge/LinearAlgebra/PolarizedDegreeComparison.lean), [geometric hypotheses and proof status](RESEARCH-PROGRAM.md#polarized-abelian-varieties), [downstream handoff](https://github.com/what-social-construct/P-VS-NP/blob/05571eb96020927455f3eb3641d27e572a1e132c/SOURCE-LEDGER.md#handoff-to-galois-collision).

## Standalone verification

The 2026-11-30 review build includes the three scalar-extension projection
squares, the Artin comparison for the collision scheme, and the closed-point
intersection test of Theorem 5.3. To check those statements at the pinned
revision, run

```sh
lake build GaloisObstructionTheory.Hodge.Realization.Chow.CollisionCorrespondenceDetection
```

The target checks that geometric convolution, the diagonal unit, both clopen
projector formulas, and the intersection criterion have no dependency on
`sorryAx`. The [semantic parity table](SEMANTIC-PARITY.md#comparison-of-cycle-equivalence-relations)
records their hypotheses and declaration names. The affine scheme
$K_0$ companion has its own [verification record](#affine-scheme-grothendieck-group-verification).

The full incremental `lake build` completed 4,472 jobs. An audit through
the public import `GaloisObstructionTheory` checked 16
declarations, from the two tensor-product evaluations and the three projection
squares through the correspondence equivalences and the closed-point tests.
Every reported axiom was one of `propext`, `Classical.choice`, or `Quot.sound`.

The three [§4.10 case-study modules](GaloisObstructionTheory/CaseStudies) built together, and `lake env lean GaloisObstructionTheory.lean` verified their public imports. The focused build uses the following targets.

```sh
lake build GaloisObstructionTheory.CaseStudies.Cofactor GaloisObstructionTheory.CaseStudies.ModeRecovery GaloisObstructionTheory.CaseStudies.CubicTrace
```

The axiom check on cofactor equality and both counts, bounded-error decoding and its worked example, and the cubic idempotence and complement theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. The [parity table](SEMANTIC-PARITY.md#three-comparison-calculations) records the external circuit and arithmetic results and the written boundary calculation.

The workspace uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The extraction audit verified all nine package revisions in the lock file. At the cochain-comparison checkpoint the aggregate `lake build` completed 4,428 jobs with all 335 project modules reachable from `GaloisObstructionTheory`, including the root module. [Toolchain](lean-toolchain), [dependency lock](lake-manifest.json).

The residue-family equivalence and the two harmonic projection transport identities build through the public package import. The isolated checkpoint completed 4,431 Lake jobs with all 338 project modules reachable. The manuscript compiled with the reassembled-fiber square as equation (21) in §4.

The seven audited declarations for the split Euler-rank class, degree-zero normalization, and clopen Chow action depend only on `propext`, `Classical.choice`, and `Quot.sound`. A further 14 declarations for the cohomological Euler formula, cone relations, quotient, clopen projector, and Chern character square and complementary sum have the same axiom dependencies. The 16 audited declarations for the residue-field group, closed-point coefficients, geometric clopen operations, and both collision squares also use only those three axioms. The complementary sum was checked through the package import under finite separability alone.

The package-level audit of 13 declarations for affine evaluation, the residue-field product, its equality with the marked double-coset product, and the actions of the two idempotents reported the same three axioms. A further 18 declarations covering module fibers and their projector actions, the cycle-class quotient criterion, and the positive-form equality and injectivity tests use only these standard axioms.

The package-level axiom audit of 15 declarations from the ordinary Chow comparison, relative cochains, and quadratic branch calculation reported only `propext`, `Classical.choice`, and `Quot.sound`.

The separate `lake -d research/HodgeComparison build` passed with 5,034 jobs at the pinned checkpoint and selected sources above. Its public import identifies the local square-cover fiber dimension with Hodge’s scheme-fiber multiplicity and gives the Chow and supported Betti pullback formulas with that coefficient. The finite-point theorem compares the supports and absolute classes for any two distinct finite labels. All ten audited companion theorems reported exactly `propext`, `Classical.choice`, and `Quot.sound` through the public import. [Companion dependency lock](research/HodgeComparison/lake-manifest.json), [branch comparison](research/HodgeComparison/HodgeComparison.lean), [finite-point theorem](research/HodgeComparison/HodgeComparison/FinitePoint.lean).

The 16 declarations in the five modules added by the subsequent selection were checked through the package import. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`. The same import checks recovery of the existing cellular harmonic subspace from the matrix of its projector.

The package-level audit of the five polynomial automorphism declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. Manuscript §5 states the Keller criterion under the same hypotheses. [Polynomial automorphism criterion](GaloisObstructionTheory/Jacobian/General/Keller/BirationalAutomorphism.lean), [manuscript §5](manuscript/05-rigidity-and-scope/section.tex).

The proofs added for manuscript §§2–3 cover the projector-extension quotient, its localization, the characteristic-two example, and the finite flat Galois prime-tower comparison including inseparable residues. The inertia modules use the pinned Mathlib. The source ledger records the related AxiomMath and NYLL references. [Projector extension](GaloisObstructionTheory/Hodge/Boundary/ProjectorExtension.lean), [characteristic-two generic model](GaloisObstructionTheory/Hodge/Boundary/Examples/CharacteristicTwoGeneric.lean), [projector ramification](GaloisObstructionTheory/Hodge/Boundary/ProjectorRamification.lean), [source ledger](SOURCE-LEDGER.md).

The specialization proofs use Mathlib's right exactness of the tensor product,
flatness for the kernel of simultaneous multiplication, and the tensor-quotient
equivalence. The two new modules are local work for manuscript §2.
[Annihilator base change](GaloisObstructionTheory/Hodge/Boundary/AnnihilatorBaseChange.lean),
[contact base change](GaloisObstructionTheory/Hodge/Boundary/DifferentBaseChange.lean).

The rank-three Gröbner example computes the total-degree initial ideal and
uses Mathlib's tensor comparison for quotients of polynomial algebras to
identify the actual closed fiber. Injective pair evaluation proves that the
integral annihilator is fixed by exchange of the two tensor factors. A
square-zero tensor moved by exchange witnesses strict growth. The Noether
different and the canonical contact comparison commute with this
specialization. The axiom audit of these comparisons reported only
`propext`, `Classical.choice`, and `Quot.sound`.
[Initial ideal](GaloisObstructionTheory/Hodge/Boundary/Examples/GroebnerRankThreeInitial.lean),
[specialization](GaloisObstructionTheory/Hodge/Boundary/Examples/GroebnerRankThreeSpecialization.lean).

The affine residual comparison reuses the flat annihilator proof and the
polynomial generic-diagonal equivalence. The adapted quotient maps give
the two vertical arrows in the residual projection square in §5.
[Affine residual base change](GaloisObstructionTheory/Jacobian/General/GenericFiber/ResidualBaseChange.lean),
[manuscript §5](manuscript/05-rigidity-and-scope/section.tex).

The scheme square in manuscript §4 uses Mathlib's diagonal object comparison
and pullback pasting. Its residual comparison uses the preimage of the open
complement along the resulting map of collision spaces. The five declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
[Scheme base change](GaloisObstructionTheory/Hodge/Collision/BaseChange.lean).

The algebraic square in manuscript §4 reuses the collision Chinese remainder
equivalence. Finite separability supplies the hypotheses for that proof. The
new $L$-algebra equivalence is defined on the pair of the multiplication map
and the quotient by the diagonal annihilator. The equivalence and its two
projection identities depend only on `propext`, `Classical.choice`, and
`Quot.sound`.
[Finite separable decomposition](GaloisObstructionTheory/Hodge/Collision/FiniteSeparableDecomposition.lean).

General pair evaluation uses Mathlib's `Algebra.TensorProduct.productMap`.
Its pure-tensor formula, diagonal identity, and postcomposition identity
depend only on `propext` and `Quot.sound`.
[Evaluation at a pair of embeddings](GaloisObstructionTheory/Jacobian/General/FiberProduct/Evaluation.lean).

The Galois evaluation square uses linear independence of distinct algebra
maps for split evaluation and descends along the fixed coefficients of the
scalar-extended tensors. Both evaluation maps are $K$-algebra isomorphisms
for a finite separable extension embedded in a finite Galois extension.
The axiom audit of these isomorphisms, the square, and the split evaluation
and descent inputs reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Split evaluation](GaloisObstructionTheory/Jacobian/General/Galois/SplitEvaluation.lean),
[tensor invariants](GaloisObstructionTheory/Jacobian/General/Galois/TensorInvariants.lean),
[evaluation square](GaloisObstructionTheory/Jacobian/General/Galois/EvaluationEquivalence.lean).

The double-coset product combines the local equivariant evaluation with
the sheet and pair orbit identifications. Extension of embeddings to a
normal target gives transitivity on sheets. Evaluation at representatives
gives the product over the fixed fields of the stabilizers. The product
uses the $L$-algebra structure through the left tensor factor and chooses
$1$ in the identity double coset. The identity field is the marked copy of
$L$, and its projection is $\iota\circ\mu$. The package-level audit of nine
declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Orbit indexing](GaloisObstructionTheory/Jacobian/General/Galois/EmbeddingOrbits.lean),
[orbit evaluation](GaloisObstructionTheory/Jacobian/General/Galois/OrbitEvaluation.lean),
[double-coset product](GaloisObstructionTheory/Jacobian/General/Galois/CollisionDoubleCosetProduct.lean).

The Artin basis calculation reuses evaluation at orbit representatives and
the finite product description of prime spectra. Given equivariant split
evaluation, it identifies the closed points of the base and computes where
each split point lies under scalar extension. On the split Chow side the
fundamental cycle of the finite orbit span gives its orbit indicator, with
the target in the row and the source in the column. Orbit indicators form
a rational basis of the invariant matrix subspace. The package-level audit
of eight declarations reported only `propext`, `Classical.choice`, and
`Quot.sound`. [Orbit points](GaloisObstructionTheory/Hodge/Correspondence/OrbitPoints.lean),
[orbit matrices](GaloisObstructionTheory/Hodge/LinearAlgebra/OrbitMatrices.lean),
[split orbit basis](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitOrbitBasis.lean).

The pullback comparison uses the actual scalar-extension projection onto
the base affine scheme. Its fibers are étale over residue fields, so the
local rings have length one. With the equivariant split evaluation as
input, the split Chow class of the pulled-back fundamental cycle is the
orbit correspondence. The package-level audit of eight declarations
reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Fiber length](GaloisObstructionTheory/Hodge/Cycles/EtaleFiberLength.lean),
[cycle pullback](GaloisObstructionTheory/Hodge/Cycles/FiniteFiberPullback.lean),
[split Chow comparison](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitOrbitPullback.lean).

The linear comparison reindexes the basis of integral supports by the
closed-point orbit equivalence. Equality on basis vectors identifies this
linear equivalence with pullback followed by the split Chow class and
matrix coordinates. The package-level audit of the four declarations
reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Invariant matrix equivalence](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitOrbitPullback.lean).

The finite pushforward square uses the fixed-field residue charts and
the degree tower to compute the base pushforward weights. A split
fiber contributes its cardinality, since the upper residue degrees
and the vertical fiber multiplicities are one. The point-cycle
calculation extends linearly to all rational cycles. The package-level
audit of seven declarations, including the earlier Artin equivalence,
reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Residue degrees](GaloisObstructionTheory/Hodge/Correspondence/OrbitPoints.lean),
[orbit fiber cardinality](GaloisObstructionTheory/Hodge/Correspondence/OrbitFiberCard.lean),
[cycle square](GaloisObstructionTheory/Hodge/Correspondence/SplitCyclePushforward.lean).

The composition comparison combines the two finite étale pullback
squares with the coefficient product on integral supports. The ideal
sheaves of distinct closed points sum to the unit ideal, and the
product rule on point generators has the same disjointness criterion.
The point-support comparison is reused in its general form for finite
split schemes. The split coefficient product gives the Chow
intersection defined by diagonal pullback. Applying the endpoint
pushforward square identifies the composition of rational cycles with
the existing split Chow composition. The package-level audit of the
eight declarations reported only `propext`, `Classical.choice`, and
`Quot.sound`.
[Cycle operations](GaloisObstructionTheory/Hodge/Cycles/FiniteEtaleCycleOperations.lean),
[split cycle comparison](GaloisObstructionTheory/Hodge/Realization/Chow/Examples/SplitCycleOperationsComparison.lean),
[composition](GaloisObstructionTheory/Hodge/Realization/Chow/FiniteEtaleComposition.lean).

The orbit classification makes the base spectrum finite and discrete.
The class map is a linear equivalence because every integral closed
support has dimension zero and the principal-divisor index is empty.
The cycle pullback factors through the base quotient, its split Chow
matrix gives the invariant matrix equivalence, and quotient composition
takes the class of the cycle composition. The package-level audit of
eight declarations reported only `propext`, `Classical.choice`, and
`Quot.sound`.
[Base geometry](GaloisObstructionTheory/Hodge/Correspondence/OrbitPoints.lean),
[finite étale Chow comparison](GaloisObstructionTheory/Hodge/Realization/Chow/FiniteEtaleChow.lean).

The invariant submodule is a unital subalgebra under matrix
multiplication. The matrix action identifies this subalgebra with the
centralizer of the permutation operators. The three projection squares
give the Chow multiplication comparison by applying the existing
cycle-level identity to cycle class representatives. The package-level
audit of seven declarations reported only `propext`, `Classical.choice`,
and `Quot.sound`.
[Invariant matrix algebra](GaloisObstructionTheory/Hodge/LinearAlgebra/InvariantMatrixAlgebra.lean),
[Chow multiplication](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinChowComposition.lean).

Tensor multiplication presents the geometric relative diagonal. Pair
evaluation proves that its scalar extension sends a label $s$ to $(s,s)$.
Finite étale pullback preserves the coefficient-one fundamental cycle.
The pushforward square then sends its diagonal class to the split diagonal,
which corresponds to the identity matrix. The package-level audit of six
declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Fundamental zero-cycle](GaloisObstructionTheory/Hodge/Cycles/FundamentalZeroCycle.lean),
[Artin diagonal unit](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinChowDiagonal.lean).

The partial diagonal pushes the coefficient-one cycle through the
distinguished inclusion and then through the relative diagonal. The
first diagonal comparison reads its split coefficients from the smaller
identity matrix. The weighted diagonal pushforward turns those
coefficients into the equal-pair projector in the larger matrix algebra.
The package-level audit of nine declarations from the residual projection
and Artin partial diagonal comparisons reported only `propext`,
`Classical.choice`, and `Quot.sound`.
[Artin partial diagonal](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinChowProjector.lean).

The residual correspondence uses the clopen inclusion already constructed
for the étale sheaf projector. Its pushforward preserves the coefficient
one on its image, since an open immersion induces residue field
isomorphisms. The complementary images partition the fundamental cycle
on the collision scheme. Applying diagonal pushforward and the class map
identifies the residual correspondence with the full diagonal minus the
distinguished correspondence. The empty scheme has zero fundamental cycle.
The package-level audit of eight declarations covering the residual inclusion,
the cycle formulas, and the Chow comparison reported only `propext`,
`Classical.choice`, and `Quot.sound`.
[Residual inclusion](GaloisObstructionTheory/Hodge/Collision/AffineResidualInclusion.lean),
[clopen fundamental cycles](GaloisObstructionTheory/Hodge/Cycles/ClopenFundamentalCycle.lean),
[Chow comparison](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinChowProjector.lean).

The idempotent square uses the preimage of $(1,0)$ in the intrinsic product.
The annihilator condition forces its evaluations at unequal pairs to vanish,
and tensor multiplication gives the value on equal pairs. The axiom audit
reported only `propext`, `Classical.choice`, and `Quot.sound`. The complementary
indicator values were also checked in the degree-one case.
[Idempotent comparison](GaloisObstructionTheory/Hodge/Collision/IdempotentComparison.lean).

The sheaf square uses two-piece sheaf gluing over the clopen pullbacks of
each small étale test scheme. The global comparison takes the product of
the two localized pushforwards and identifies it with their biproduct.
The sectionwise comparison, biproduct isomorphism, projector idempotence,
and commutative square depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The package import also checks the square for the canonical
decomposition of a separated étale collision.
[Disjoint-cover gluing](GaloisObstructionTheory/Hodge/SheafCohomology/DisjointCover.lean),
[étale sheaf comparison](GaloisObstructionTheory/Hodge/SheafCohomology/EtaleSheafComparison.lean).

The agreement comparison uses the target diagonal and the pullback of
two graphs. The rigidity and reconstruction proofs use the clopen
decomposition and the diagonal quotient of the marked collision algebra.
[Agreement](GaloisObstructionTheory/Hodge/Collision/Agreement.lean),
[diagonal rigidity](GaloisObstructionTheory/Hodge/Collision/DiagonalRigidity.lean),
[marked recovery](GaloisObstructionTheory/Hodge/Collision/MarkedRecovery.lean).

The finite pushforward stalk comparison uses an étale chart over the
normal closure and computes its projections by evaluation on germs. For
constant coefficients the basis isomorphism intertwines the Galois action
and the diagonal projector. The LaTeX build compiles manuscript §§1–5.
The package-level axiom audit checked 11 declarations covering agreement,
rigidity, reconstruction, inertia, and the sheaf and stalk comparisons.
They depend only on `propext`, `Classical.choice`, and `Quot.sound`.
[Stalk comparison](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionPushforwardStalk.lean),
[projector square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionStalkProjector.lean),
[manuscript](manuscript/main.tex).

The degree-zero comparison uses Mathlib's natural identification with
global sections, the Galois cover's self-product graphs, and the germ
isomorphism on the one-point splitting chart. Its additive equivalence
and projector square are local proofs. Additivity also gives the clopen
projector on étale cohomology in every degree for the two restrictions
pushed back to the collision site.
The axiom audit of eight declarations from these comparisons reported
only `propext`, `Classical.choice`, and `Quot.sound`.
[Finite Galois descent](GaloisObstructionTheory/Hodge/SheafCohomology/GaloisCoverDescent.lean),
[étale cohomology](GaloisObstructionTheory/Hodge/SheafCohomology/EtaleCohomologyComparison.lean),
[degree-zero square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionEtaleH0.lean).

The all-degree finite-pushforward comparison uses the small étale slice
adjunction and Mathlib's natural Ext comparison. The collision pushforward
preserves epimorphisms by the finite product formula for its geometric
stalk. The comparison for module sheaves uses the natural isomorphism
between taking underlying abelian sheaves before or after pushforward.
The six audited declarations in this comparison depend only on
`propext`, `Classical.choice`, and `Quot.sound`.
[Étale adjunction](GaloisObstructionTheory/Hodge/SheafCohomology/EtalePullbackAdjunction.lean),
[preservation of epimorphisms](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionPushforwardPreservesEpis.lean),
[cohomology comparison](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionPushforwardCohomology.lean).

The local field comparison uses finite Galois chart representatives of
germs, injectivity on one-point charts, and descent. The discrete stalk
action is continuous because the chart fixing subgroup is open. Naturality
of evaluation at the identity on homogeneous zero-cocycles gives the
degree-zero continuous comparison and its collision projector square.
Functoriality also gives the continuous cochain and cohomology projectors
in every degree. The Chow–Betti comparison now uses the copied rational
singular cochain complex on the split complex points. The finite real
cellular comparison uses orthogonal projection in the degree-one cocycle
space. The package-level axiom audit of 14 declarations reported only
`propext`, `Classical.choice`, and `Quot.sound`. [Collision degree-zero square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionContinuousH0.lean),
[all-degree continuous projectors](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionContinuousCohomology.lean),
[split singular comparison](GaloisObstructionTheory/Hodge/Realization/Betti/Examples/SplitSingularComparison.lean),
[harmonic representatives](GaloisObstructionTheory/Homotopical/Sheaf/HarmonicCohomology.lean).

The continuous cochain exactness proofs are local work on the pinned
Mathlib complex. Evaluation at the identity and compact-open
postcomposition give exactness on underlying modules. The absolute Galois
group instances transport compactness along restriction to the separable
closure, including over imperfect fields. The long exact sequence uses
Mathlib's connecting morphism and its naturality, with the natural
identification after forgetting topology. The skyscraper retraction uses
the point adjunction and conservativity of a single geometric stalk over
the field. The package-level audit of 10 declarations reported only
`propext`, `Classical.choice`, and `Quot.sound`. [Cochain exactness](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleContinuousExactness.lean),
[compactness](GaloisObstructionTheory/Hodge/SheafCohomology/AbsoluteGaloisCompactness.lean),
[skyscraper unit](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleSkyscraper.lean).

The comparison with continuous coinduction uses the product projections of
Mathlib's skyscraper sheaf. The counit evaluates a germ at its representing
lift. Compactness supplies a finite Galois quotient for each continuous
function into a discrete target. The resulting equivariant linear
equivalence uses the compact-open topology, which is discrete in this
case. The package-level audit of six declarations reported only `propext`,
`Classical.choice`, and `Quot.sound`. The source ledger records the parallel
Axiom Stacks constructions at `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`. [Finite Galois factorization](GaloisObstructionTheory/Hodge/SheafCohomology/AbsoluteGaloisContinuousFunctions.lean),
[chart coordinates and counit](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleSkyscraperChart.lean),
[coinduction equivalence](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleSkyscraperCoinduction.lean),
[source ledger](SOURCE-LEDGER.md#realizations-and-descent).

The local continuous contraction starts from diagonal restriction in the
compact-open topology and extends it by signed coinduction. The proof uses
the recursive differentials of Mathlib's homogeneous resolution and passes
the identities through its invariants functor. On positive-degree cycles,
the identity gives a section of the boundary map to cycles. Functoriality
and the geometric skyscraper retraction transfer this vanishing to the
actual stalks of injective small étale module sheaves. The package-level
audit of four declarations reported only `propext`, `Classical.choice`, and
`Quot.sound`. [Contraction](GaloisObstructionTheory/Hodge/SheafCohomology/ContinuousCoinductionAcyclicity.lean),
[injective acyclicity](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleInjectiveAcyclicity.lean).

The field comparison packages the germ comparison as a natural isomorphism
in degree zero. The canonical unit into the skyscraper sheaf gives a
functorial short exact sequence with vanishing positive cohomology of its
middle term in both theories. Étale vanishing uses the exact point adjunction
and the projectivity of the stalk of the constant integer sheaf. The two
connecting maps present the next cohomology groups as cokernels, so the
comparison extends by induction as a natural isomorphism on underlying
abelian groups. Composing with the finite pushforward comparison yields the
collision projector square. The package-level audit of ten declarations
reported only `propext`, `Classical.choice`, and `Quot.sound`.
[Étale vanishing](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleSkyscraperAcyclicity.lean),
[field comparison](GaloisObstructionTheory/Hodge/SheafCohomology/FieldEtaleContinuousComparison.lean),
[collision projector square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionContinuousComparison.lean).
