# Galois Obstruction Theory

**[Read the manuscript (PDF)](galois-obstruction-theory.pdf)** · [Download PDF](https://github.com/what-social-construct/galois-obstruction-theory/raw/refs/heads/main/galois-obstruction-theory.pdf) · [LaTeX source](manuscript/main.tex)

[Frobenius and Cyclotomic Zero Divisors (companion PDF)](frobenius-and-cyclotomic-zero-divisors.pdf) · [LaTeX source](research/frobenius-and-cyclotomic-zero-divisors.tex)

The arithmetic companion compares Frobenius determinants and cyclotomic zero orders. Its written parity comparison and the Lean results available in the arithmetic fork are listed in the [source ledger](SOURCE-LEDGER.md#related-perspective).

A research program in the geometry, decomposition, and rigidity of finite separable field extensions. A map $F:X\to Y$ has collision scheme $X\times_Y X$, whose pairs have equal images. For a finite separable $L/K$, the collision algebra $L\otimes_K L$ splits canonically as $L\times R^\circ$ through the multiplication map. The residual factor $R^\circ$ is the geometric complement of the diagonal. Obstructions arise when a specified decomposition, extension, or descent fails in a chosen setting.

[Research program](RESEARCH-PROGRAM.md) · [Proof spine](PROOF-SPINE.md) · [Cross-repository proof plan](PROOF-PLAN.md) · [Source ledger](SOURCE-LEDGER.md) · [Semantic parity](SEMANTIC-PARITY.md) · [Contributing](CONTRIBUTING.md)

The logic sequel uses the collision pullback to test descent through quotients and expresses the diagonal lemma as an agreement locus. [Sequel notes](research/sequel/README.md).

## Foundational manuscript

The [LaTeX draft](manuscript/main.tex) compiles §§1–5, including the general collision diagram, the projector-extension theorem, the height-one inertia comparison, the realization squares, and the diagonal rigidity criterion.

[Section 1](manuscript/01-intrinsic-decomposition/section.tex) starts with a pullback diagram. The target diagonal imposes equal images, and the relative diagonal marks equal inputs. For a finite separable extension these give the collision scheme and its distinguished clopen piece. The paper asks when the projector extends to a model, which comparisons preserve the splitting, and when the residual vanishes.

The [index of numbered results](SEMANTIC-PARITY.md#numbered-results) identifies the argument, cited inputs and Lean coverage for each realization, theorem and proposition.

[Section 4](manuscript/04-realization-comparisons/section.tex) gives the general comparison square. Table 1 links each realization to its numbered statement and its square. Each entry gives the objects and hypotheses, then the square, diagonal, residual and proof. Read across for the comparison and down for the two projectors. In §4.2, Theorem 4.1 refines the residual when $\operatorname{char}K\ne2$. Products of two differences span its symmetric part over $K$, and products of three span its alternating part. The example $L=\mathbb Q(\sqrt 2)$ follows the same four sheets from the algebra in §4.2 to the Laplacian in §4.8. Changing the differential shows why a projector can preserve harmonic representatives even when eigenvalues fail to distinguish its image.

[Section 5.3](manuscript/05-rigidity-and-scope/planar-finiteness.tex) gives five equivalent tests for affine finiteness of a complex planar Keller map. One test asks whether each affine residual component is finite over the left source. Vanishing then follows by finite étale rigidity. Establishing finiteness for every such map remains open. The [proof and citation plan](PROOF-PLAN.md#where-to-cite-the-full-proofs) records which results are proved here and where to cite the companion proofs.

[Section 5.5](manuscript/05-rigidity-and-scope/bsd-point.tex) compares two steps in the point argument of the [Birch and Swinnerton-Dyer rank preprint](https://github.com/openai/math/blob/82134501e62799757b9ca899d24403885c3dd1bf/preprints/The-rank-conjecture-of-Birch-and-Swinnerton-Dyer-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). Alignment of jets singles out one algebraic point. A separate local-degree argument forces its coordinates to be rational. The coordinate difference in Table 1 realizes the diagonal of each coordinate field. The [proof notes](PROOF-SPINE.md#jet-support-and-coordinate-fields) separate the cited inputs from the calculation in this paper.

[Section 5.6](manuscript/05-rigidity-and-scope/section.tex) returns to the integral model $\mathbb Z[\sqrt 2]$. Inverting $2$ removes diagonal contact while the generic residual survives. Table 2 distinguishes the five vanishing tests for extension, comparison, rigidity, jet support and rationality.

The major applications have their own papers. Here each cited result is stated with the hypotheses and map that connect it to the foundation. Hodge supplies the supported square-fiber theorem, P-VS-NP the witness disclosure theorem, and homotopical encrypt the cellular harmonic comparison. For Keller maps, Jacobian supplies the birational input and Galois proves the deduction from collision vanishing. The arithmetic companion treats the finite-field and cyclotomic comparisons and identifies the external analytic inputs. [Companion manuscripts and proof ownership](SOURCE-LEDGER.md#companion-manuscripts-and-proof-ownership)

The three worked comparisons in §4.10 cover a four-cycle cofactor quotient, recovery of integer amplitudes from two noisy samples, and the trace projector of a cubic cover. The [source ledger](SOURCE-LEDGER.md#three-comparison-calculations) and [proof status table](SEMANTIC-PARITY.md#three-comparison-calculations) link each calculation to its sources and Lean declarations.

| Manuscript section | Lean sources | Research milestones |
| --- | --- | --- |
| [§1. The intrinsic decomposition](manuscript/01-intrinsic-decomposition/section.tex) | [Collision geometry](GaloisObstructionTheory/Hodge/Collision), [Galois sheets](GaloisObstructionTheory/Jacobian/General/Galois) | 2 |
| [§2. Extension of the diagonal projector](manuscript/02-projector-extension/section.tex) | [Projector extension](GaloisObstructionTheory/Hodge/Boundary/ProjectorExtension.lean), [base change](GaloisObstructionTheory/Hodge/Boundary/DifferentBaseChange.lean) | 4 |
| [§3. Ramification and inertia](manuscript/03-ramification-and-inertia/section.tex) | [Normalization](GaloisObstructionTheory/Hodge/Boundary/Normalization), [projector ramification](GaloisObstructionTheory/Hodge/Boundary/ProjectorRamification.lean) | 3, 5 |
| [§4. Realization comparisons](manuscript/04-realization-comparisons/section.tex) | [Sheaves and stalks](GaloisObstructionTheory/Hodge/SheafCohomology), [Chow and Betti](GaloisObstructionTheory/Hodge/Realization), [cellular cochains](GaloisObstructionTheory/Homotopical/Sheaf) | 6–8 |
| [§5. Diagonal rigidity and marked reconstruction](manuscript/05-rigidity-and-scope/section.tex) | [Diagonal rigidity](GaloisObstructionTheory/Hodge/Collision/DiagonalRigidity.lean), [marked reconstruction](GaloisObstructionTheory/Hodge/Collision/MarkedRecovery.lean), [affine automorphism criterion](GaloisObstructionTheory/Jacobian/General/Keller/BirationalAutomorphism.lean), [affine boundary](GaloisObstructionTheory/Jacobian/General/Keller/ConjugateInvariantObstruction.lean) | 9 |

The PDF has section bookmarks, tagged tables of realizations and vanishing tests, MathML for formulas, and English descriptions of the commutative diagrams. To rebuild it with TeX Live 2026, LuaLaTeX, and Biber, run the following commands from the repository root.

```sh
python3 manuscript/check_realizations.py
latexmk -cd -lualatex -halt-on-error -outdir=../.lake/manuscript manuscript/main.tex
python3 manuscript/check_realizations.py --aux .lake/manuscript/main.aux
cp .lake/manuscript/main.pdf galois-obstruction-theory.pdf
```

To rebuild the companion and place it beside the main PDF, run

```sh
latexmk -cd -lualatex -halt-on-error -outdir=../.lake/zero-divisors research/frobenius-and-cyclotomic-zero-divisors.tex
cp .lake/zero-divisors/frobenius-and-cyclotomic-zero-divisors.pdf frobenius-and-cyclotomic-zero-divisors.pdf
```

## Lean library

```sh
lake exe cache get
lake build
```

The project pins Lean 4.35.0 and Mathlib. Import `GaloisObstructionTheory` for the full library, or use one of the following entry points. The copied declarations retain their original namespaces.

| Import | Contents |
| --- | --- |
| `GaloisObstructionTheory.Jacobian.Foundations` | Polynomial collision ideals, the diagonal kernel, residual and generic fiber decompositions, and marked Galois sheets and inertia. |
| `GaloisObstructionTheory.Jacobian.Boundary` | The fixed algebra and actual target boundary. Collision vanishing implies source regularity and boundary emptiness under the original hypotheses. |
| `GaloisObstructionTheory.Hodge.Foundations` | Abstract collision algebras, contact and the Noether different, sheet and projector extension criteria, finite split Chow and Betti comparisons, and Čech complexes for presheaves. |
| `GaloisObstructionTheory.Homotopical.Core` | Cellular cochains and their morphisms, real Hodge operators, and invariance of cohomology under quasi-isomorphism in the cochain model. |

The Jacobian construction supplies the first implementation examples. The image-algebra tensor equivalence carries the polynomial diagonal to multiplication. When the off-diagonal projector exists, it vanishes exactly when the diagonal kernel vanishes. [Polynomial diagonal](GaloisObstructionTheory/Jacobian/General/Collision/CollisionDiagonal.lean), [residual decomposition](GaloisObstructionTheory/Jacobian/General/ResidualCollision/Algebra.lean).

In the Hodge finite split example the marked residual ideal has explicit Chow and Betti realizations, and the cycle map compares them. [Finite split comparison](GaloisObstructionTheory/Hodge/Realization/Betti/Examples/SplitGaloisMarkedComparison.lean).

For a finite separable extension, the [Artin comparison](GaloisObstructionTheory/Hodge/Realization/Chow/CollisionArtinComparison.lean) computes composition and both projector matrices on geometric sheets. The [closed-point test](GaloisObstructionTheory/Hodge/Realization/Chow/CollisionCorrespondenceDetection.lean) detects equality by intersection degrees over the original field. The library also computes the diagonal contact of the quadratic cover. The companion package checks the Hodge library’s structurally graded Chow maps and the supported Gysin calculation on the complex projective line. Run `lake -d research/HodgeComparison build` from the repository root to build that comparison. [Ordinary split Chow classes](GaloisObstructionTheory/Hodge/Realization/Chow/ArtinOrdinaryChow.lean), [Hodge comparison package](research/HodgeComparison/lakefile.toml).

The projector-extension theorem identifies the splitting obstruction with diagonal contact, both on the model and after localization at a diagonal prime. For a finite flat Galois prime tower, the relative inertia index includes the inseparable residue degree and detects the local obstruction. The double-coset product identifies the generic factors as fixed fields and the identity coordinate as multiplication through the marked embedding. [Projector extension](GaloisObstructionTheory/Hodge/Boundary/ProjectorExtension.lean), [localization](GaloisObstructionTheory/Hodge/Boundary/ProjectorExtensionLocalization.lean), [relative inertia](GaloisObstructionTheory/Hodge/Boundary/RelativeInertiaResidueDegree.lean), [double-coset product](GaloisObstructionTheory/Jacobian/General/Galois/CollisionDoubleCosetProduct.lean).

The affine $K_0$ companion compares residue families with perfect complexes on the collision scheme and tracks both clopen projectors. Run `lake -d research/AffineK0 build` from the repository root. For the perfect derived group of the ring alone, run `lake -d research/AffineK0 build AffineK0.RingDerived`. The companion pins AxiomMath/Stacks at the same Lean and Mathlib revisions as the main library. [Comparison](research/AffineK0/AffineK0/Comparison.lean), [dependency lock](research/AffineK0/lake-manifest.json), [verification status](SEMANTIC-PARITY.md).

The supported Hodge comparison identifies the normalized degree-zero class with the diagonal idempotent of the finite étale collision scheme. Run `lake build GaloisObstructionTheory.Hodge.Realization.Hodge.CollisionDegreeZero` for the affine test-model proof. [Comparison square](GaloisObstructionTheory/Hodge/Realization/Hodge/CollisionDegreeZero.lean), [verified generic Hodge results and remaining collision specialization](research/HodgeDiagonal/README.md).

See [build provenance and attribution](BUILD-PROVENANCE.md).
