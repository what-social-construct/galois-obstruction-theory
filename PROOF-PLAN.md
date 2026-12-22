# Proofs across repositories

Planar evidence updated 22 December 2026 following the 21 December review. The [proof spine](PROOF-SPINE.md) explains the mathematics. The [numbered results index](SEMANTIC-PARITY.md#numbered-results) connects each proof to its inputs and Lean coverage. This plan separates work ready to use from the statements that still need a proof or a comparison in Lean.

## What changed upstream

| Source | Evidence | Consequence for this paper |
| --- | --- | --- |
| HodgeConjecture | [Published verification record](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/BUILD_RECORD.md) for [the checked package](https://github.com/what-social-construct/HodgeConjecture/tree/83cc782df431af0b0e2ea95c817d3076ebfc7ae0/research/HodgeHAdapters) | All three generic degree-zero requests are complete. Galois can use them to check the collision specialization in §4.7. |
| Collision Ideals, published main | [Split trace](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/ComplexThree/Examples/CubicKellerTrace.lean#L150-L187) and [regular germ obstruction](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/ComplexThree/Examples/CubicTraceBoundary.lean#L150-L191) | The cubic pole request in §4.10 is complete. Galois still has a written argument for base change and restriction from a sheaf extension to the germ. |
| Collision Ideals, local Paper II | Local revision `3513bde34dc34bf09eda8b70208bd354ac633212` builds the planar research library and records its declaration audit. It extends the sufficient coefficient test at `f2636adf7a9758a5aa7bafa10ffc14e3f0238dcd` to an equivalence. | The published [Paper II](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/paper/paper2.tex) supplies Theorem 3.2 and Corollary 4.3. Galois gives the short finiteness argument in §5.3. |

## Where to cite the full proofs

The labels below are permanent targets in the LaTeX source. Use a published revision and the precise theorem or declaration when the remaining verification arrives. The two upstream requests have been relayed.

| Manuscript target | What is proved in the text | Evidence to attach at this target |
| --- | --- | --- |
| [§4.4](manuscript/04-realization-comparisons/section.tex), `real:chow` and `real:betti` | Restriction and inclusion give the graded clopen decomposition. On a split complex scheme the point classes give the Betti comparison. In general two supplied component maps glue uniquely. | Hodge's graded Chow equivalence, Betti splitting and gluing theorem for component maps in the same degrees. |
| [§4.7](manuscript/04-realization-comparisons/section.tex), `real:hodge` and `eq:supported-hodge-square` | The absolute projector is evaluation against the diagonal idempotent. The supported group maps to its image by inclusion. | The generic Hodge results are already cited. Add the checked Galois specialization after the atlas and residual representation build together. |
| [§4.8](manuscript/04-realization-comparisons/section.tex), `real:harmonic` and `real:spectral` | The representative comparison assumes a self-adjoint cochain projector. Spectral recovery holds exactly for disjoint spectra. | Cite the general operator proof and the quadratic examples separately from the degree-one cellular result. |
| [§5.3](manuscript/05-rigidity-and-scope/planar-finiteness.tex), `prop:planar-finiteness` | The five finiteness conditions are equivalent. The final implication to vanishing explicitly uses finite étale rigidity. | The coefficient and height-one criteria and the rigidity implication are verified at local Collision Ideals revision `3513bde`. The boundary equation and maximal finite locus have written proofs in its ledger. |
| [§5.5](manuscript/05-rigidity-and-scope/bsd-point.tex), `real:coordinate` | The coordinate difference determines both summands and their ranks for a finite separable simple extension. | Attach the Galois rank theorem. The BSD preprint remains the source for jet alignment and the local-degree argument. |

## Next proofs in Galois

1. **Apply the verified Hodge results to the collision scheme (§4.7).** Use the [degree-zero companion](research/HodgeDiagonal/README.md) to import the checked generic package. Supply the zero-dimensional atlas of the field functor and the representation of its omitted open by the residual algebra. Check that the square with $q:C\to R^\circ$ commutes, then evaluate the normalized class on equal and unequal pairs of embeddings. The end result should identify the supported group with $\ker q$, the absolute group with $C$, forgetting with inclusion, and the normalized class with $e_\Delta$. Test the trivial extension as well. A successful companion build and axiom audit of the collision declarations close this task.

2. **Package the base-field Chow decomposition (§4.4).** Start with [the two clopen projector lemmas](GaloisObstructionTheory/Hodge/Realization/Chow/NonsplitClopenAction.lean). For the two inclusions $j_i$ prove $j_i^*j_{i*}=1$ and $j_i^*j_{k*}=0$ for $i\ne k$ by closed-point coefficients. Combine these with the existing sum identity to give inverse rational-linear maps

   $$
   \mathrm{CH}_0(Y)_{\mathbb Q}\ \rightleftarrows\
   \mathrm{CH}_0(\Delta)_{\mathbb Q}\oplus\mathrm{CH}_0(Y^\circ)_{\mathbb Q}.
   $$

   Check that extension by zero followed by restriction has the stated components even when the residual is empty. This uses the actual clopen maps over the base. The [Artin comparison](GaloisObstructionTheory/Hodge/Realization/Chow/CollisionArtinComparison.lean) already handles the correspondence algebra.

3. **Formalize spectral recovery (§4.8).** For a finite-dimensional real inner product space, a self-adjoint operator and a commuting orthogonal projector, prove that the projector selects whole eigenspaces exactly when the spectra of its two restrictions are disjoint. Test both directions on the four real sheets of $\mathbb Q(\sqrt2)$ with $\mathcal L=8(I-P)$ and $\mathcal L=0$. The latter has a common eigenvalue. A separate all-degree cellular theorem would have to supply the cochain projector and its compatibility with the metric. The existing [cellular proof](GaloisObstructionTheory/Homotopical/Sheaf/HarmonicCohomology.lean) covers degree one.

4. **Formalize the coordinate difference calculation (§5.5).** Use [evaluation on pairs](GaloisObstructionTheory/Jacobian/General/Galois/EvaluationEquivalence.lean) for a finite separable simple extension $F=K(\alpha)$. Prove that the kernel of multiplication by $\alpha\otimes1-1\otimes\alpha$ is $e_\Delta C$ and the image is $(1-e_\Delta)C$. Deduce rank $d(d-1)$, including $d=1$. The two affine coordinates then use the same theorem. The jet and local-degree estimates remain cited inputs.

These four tasks can proceed independently. For each Lean result record the built import, exact hypotheses, revision and axiom audit. Keep the written proof of a conditional statement distinct from a proof of its hypotheses.

## Work best kept upstream

### HodgeConjecture

The published [split double cover](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/HodgeConjecture/Realization/Chow/SplitDoubleCover.lean#L270-L345) is a special case. In the local Hodge revision `08521297d52a671bf5d207da150795183471a8da`, `HodgeConjecture/Cycles/ClopenChow.lean` supplies `chowEquiv` and `rationalChowEquiv` for complementary opens, with the inverse given by the sum of pushforwards for clopens. The local files `Realization/Chow/Clopen.lean`, `Realization/Betti/Clopen.lean` and `Realization/ClopenCycleClass.lean` under `HodgeConjecture/` treat the two splittings and gluing.

Before citing the general result, check the published revision, build record and axioms for both inverse formulas and for `cycleClass_restrict`, `cycleClass_unique` and `cycleClass_push`. Check unequal components and the empty component. The gluing theorem takes the component cycle maps as inputs. The general question of producing cycles for prescribed Hodge classes is outside this comparison.

### Collision Ideals

For the cubic, the remaining Galois step is to turn a putative sheaf extension into the forbidden regular value on $x^2$ along the persistent section. Use the published obstruction on that value. The finite locally free completion has a separate trace base-change square.

For the planar case, the following source files belong to `CollisionIdeals/Planar/Research/Vanishing/` at the local revision above. Assume a complex planar Keller map and the marked normal-closure data when using $E^G$.

| Source | What the statement supplies | What remains |
| --- | --- | --- |
| `CollisionIntegrality.lean` | $E\cap K=B$ is equivalent to surjectivity of $B\to E^G$, integrality of both right coordinates over the left source in the affine collision ring, and finiteness of the off-diagonal algebra over that source. | Establish one of these conditions in the intended family. Generic finiteness alone does not give affine finiteness. |
| `CollisionCoordinateCharpoly.lean` | `planarSource_finite_of_genericRightCollisionCharpoly_coeff_source_regular` gives source finiteness if all nonleading coefficients of both generic right-coordinate characteristic polynomials are regular on the source. | This declaration gives one direction of the written equivalence in Proposition 5.3.1. Establish regularity for the family or exhibit a failure of regularity. |
| `InvariantCoverVanishing.lean` | `planarVanishing_of_invariantBase_surjective` deduces vanishing from invariant-base surjectivity and `AffinePlaneFiniteEtaleRigidity`. | Supply the two inputs separately. This route has no additional branch-purity premise. |

At local revision `3513bde`, two further modules passed Lean 4.28. In `AffineCollisionCriterion.lean`, `conjugateIntersection_eq_bot_iff_source_finite` connects conditions 1 and 3 of Proposition 5.3.1. In `CollisionCoefficientCriterion.lean`, `planarSource_finite_iff_genericRightCollisionCharpoly_coeff_source_regular` connects conditions 3 and 2. Its height-one test reduces regularity to membership in every height-one source local ring. These equivalences still require a proof that a given map satisfies one of the conditions.

The transcript `DEPENDENCY-AUDIT.txt` records the signatures and transitive axioms of all 49 Collision Ideals declarations and the six Galois declarations. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The denominator formula for the invariant open and the maximal finite locus is a written deduction in `PLANAR-VANISHING-AUDIT.md`. The completed [degree-one criterion](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/Planar/Research/Vanishing/FiniteSeparableComparison.lean#L188-L216) is a test for an individual map. Universal planar vanishing remains open.
