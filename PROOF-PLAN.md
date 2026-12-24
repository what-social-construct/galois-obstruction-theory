# Proofs across repositories

Companion proofs reviewed 23 December 2026. See the [verification record](BUILD-PROVENANCE.md#companion-checks-on-23-december-2026) for the revisions and checks. The [proof spine](PROOF-SPINE.md) explains the mathematics. The [numbered results index](SEMANTIC-PARITY.md#numbered-results) connects each proof to its inputs and Lean coverage. This plan separates work ready to use from the statements that still need a proof or a comparison in Lean.

## What changed upstream

| Source | Evidence | Consequence for this paper |
| --- | --- | --- |
| HodgeConjecture | [Theorem 1.9, Proposition 1.10 and Theorem 1.11](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/paper/main.tex#L641-L779) and [Theorem 2.7](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/paper/main.tex#L2118-L2149) | Sections 4.2 and 4.4 cite the residual proof and the clopen results, respectively. The [generic degree-zero adapters](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/BUILD_RECORD.md) are ready for the separate collision specialization in §4.7. |
| Collision Ideals, published main | [Split trace](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/ComplexThree/Examples/CubicKellerTrace.lean#L150-L187) and [regular germ obstruction](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/ComplexThree/Examples/CubicTraceBoundary.lean#L150-L191) | The cubic pole request in §4.10 is complete. Galois still has a written argument for base change and restriction from a sheaf extension to the germ. |
| Collision Ideals, Paper II submission | [Theorem 4.4](https://github.com/what-social-construct/jacobian-collision-geometry/blob/22e8e532391382be579d113e878a3fcb87515ff9/paper/paper2.tex#L589-L641) and [Propositions 7.2–7.3 and Corollary 7.4](https://github.com/what-social-construct/jacobian-collision-geometry/blob/22e8e532391382be579d113e878a3fcb87515ff9/paper/paper2.tex#L883-L1004) | The submission supplies the affine residual decomposition and the written proofs for §5.3. Its Lean target covers the decomposition. |
| Collision Ideals, local research | Lean 4.28.0 revision `784f293c4784d6c355f76fe8f6c841581b5db30a` | The finiteness test now reduces to the individual residual components. Proving finiteness for all planar Keller maps remains open. |

## Where to cite the full proofs

Use the LaTeX labels below to keep each source with the result it proves.

| Manuscript target | What is proved in the text | Proof source or remaining check |
| --- | --- | --- |
| [§4.2](manuscript/04-realization-comparisons/section.tex), `thm:residual-generation` | In characteristic different from two, products of two and three differences span the symmetric and alternating parts of the finite separable residual, respectively. | Hodge Theorem 2.7 and the [residual package](https://github.com/what-social-construct/HodgeConjecture/tree/4490a8b58195622dc58ac00c3a7da754983df762/research/GaloisResidual). The single-generator rank calculation in §5.5 is separate. |
| [§4.4](manuscript/04-realization-comparisons/section.tex), `real:chow` and `real:betti` | Restriction and inclusion give the graded clopen decomposition. On a split complex scheme the point classes give the Betti comparison. In general two supplied component maps glue uniquely. | Hodge Theorem 1.9 and Proposition 1.10 give the two splittings and gluing. Theorem 1.11 characterizes when an ambient map restricts to opens. |
| [§4.7](manuscript/04-realization-comparisons/section.tex), `real:hodge` and `eq:supported-hodge-square` | The absolute projector is evaluation against the diagonal idempotent. The supported group maps to its image by inclusion. | The generic Hodge results are already cited. Add the checked Galois specialization after the atlas and residual representation build together. |
| [§4.8](manuscript/04-realization-comparisons/section.tex), `real:harmonic` and `real:spectral` | The representative comparison assumes a self-adjoint cochain projector. Spectral recovery holds exactly for disjoint spectra. | Cite the general operator proof and the quadratic examples separately from the degree-one cellular result. |
| [§5.3](manuscript/05-rigidity-and-scope/planar-finiteness.tex), `prop:planar-finiteness` | The five finiteness conditions are equivalent. Theorem 4.4 of Paper II lets us test the fifth on each residual component. The final implication to vanishing explicitly uses finite étale rigidity. | Conditions 1–5 correspond to Paper II Proposition 7.2 in the order 1, 5, 4, 2, 3. Proposition 7.3 gives the maximal finite locus and Corollary 7.4 gives the vanishing criterion. |
| [§5.5](manuscript/05-rigidity-and-scope/bsd-point.tex), `real:coordinate` | The coordinate difference determines both summands and their ranks for a finite separable simple extension. | Attach the Galois rank theorem. The BSD preprint remains the source for jet alignment and the local-degree argument. |

## Next proofs in Galois

1. **Apply the verified Hodge results to the collision scheme (§4.7).** Use the [degree-zero companion](research/HodgeDiagonal/README.md) to import the checked generic package. Supply the zero-dimensional atlas of the field functor and the representation of its omitted open by the residual algebra. Check that the square with $q:C\to R^\circ$ commutes, then evaluate the normalized class on equal and unequal pairs of embeddings. The end result should identify the supported group with $\ker q$, the absolute group with $C$, forgetting with inclusion, and the normalized class with $e_\Delta$. Test the trivial extension as well. A successful companion build and axiom audit of the collision declarations close this task.

2. **Package the base-field Chow decomposition (§4.4).** Specialize Hodge Theorem 1.9 to the collision scheme and compare the resulting projectors with [the two clopen actions](GaloisObstructionTheory/Hodge/Realization/Chow/NonsplitClopenAction.lean). Identify the restrictions and the sum of pushforwards in the two implementations to obtain inverse rational-linear maps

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

The [graded Chow equivalences](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/HodgeConjecture/Cycles/ClopenChow.lean) hold over $\mathbb Z$ and $\mathbb Q$ for complementary opens in a Noetherian scheme with a dimension function. The inverse adds clopen pushforwards, including for unequal or empty components. [Betti restriction](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/HodgeConjecture/Realization/Betti/Clopen.lean) splits independently. [Gluing](https://github.com/what-social-construct/HodgeConjecture/blob/4490a8b58195622dc58ac00c3a7da754983df762/HodgeConjecture/Realization/ClopenCycleClass.lean#L24-L59) requires two supplied cycle maps in matching degrees. Constructing those maps in general remains a separate problem.

### Collision Ideals

For the cubic, the remaining Galois step is to turn a putative sheaf extension into the forbidden regular value on $x^2$ along the persistent section. Use the published obstruction on that value. The finite locally free completion has a separate trace base-change square.

For planar maps, [the submission proof](https://github.com/what-social-construct/jacobian-collision-geometry/blob/22e8e532391382be579d113e878a3fcb87515ff9/CollisionIdeals/Palomar/PaperTwo/Residual/Solution.lean#L24-L82) indexes the affine minimal primes by monic irreducible factors of the marked residual polynomial and proves both ideal intersections. The following files belong to `CollisionIdeals/Planar/Research/Vanishing/` at local revision `784f293`. Assume a complex planar Keller map and the marked normal-closure data when using $E^G$.

| Source | What the statement supplies | What remains |
| --- | --- | --- |
| `CollisionIntegrality.lean` | $E\cap K=B$ is equivalent to surjectivity of $B\to E^G$, integrality of both right coordinates over the left source in the affine collision ring, and finiteness of the off-diagonal algebra over that source. | Establish one of these conditions in the intended family. Generic finiteness alone does not give affine finiteness. |
| `AffineCollisionCriterion.lean` and `CollisionCoefficientCriterion.lean` | The fixed-algebra, source-finiteness and coefficient tests are equivalent. Regularity can be checked at height-one source primes. | Rule out poles of the coefficients at every such prime. |
| `ResidualComponentFiniteness.lean` | Finiteness over the left source is equivalent to finiteness of every residual component, indexed by minimal primes or, given a power basis, by monic irreducible factors. | Establish component finiteness. The equivalence with vanishing in `planarObstructionIdeal_eq_bot_iff_factorComponents_finite` assumes `AffinePlaneFiniteEtaleRigidity`. |
| `InvariantCoverVanishing.lean` | `planarVanishing_of_invariantBase_surjective` deduces vanishing from invariant-base surjectivity and `AffinePlaneFiniteEtaleRigidity`. | Supply the two inputs separately. This route has no additional branch-purity premise. |

The 22 December review at `3513bde34dc34bf09eda8b70208bd354ac633212` recorded 49 Collision Ideals declarations and six Galois declarations. The coefficient equivalence there strengthened the sufficient condition at `f2636adf7a9758a5aa7bafa10ffc14e3f0238dcd`.

The denominator formula for the maximal finite locus remains a written argument in Paper II. The completed [degree-one criterion](https://github.com/what-social-construct/jacobian-collision-geometry/blob/d5e6fbe8fc1aa23c8d61389cc20c9d48ebf8cdbd/CollisionIdeals/Planar/Research/Vanishing/FiniteSeparableComparison.lean#L188-L216) is a test for an individual map. Universal planar vanishing remains open.
