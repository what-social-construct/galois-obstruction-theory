# Galois Obstruction Theory
### A research program in geometry, decomposition, and rigidity

This is the working research roadmap. [Semantic parity](SEMANTIC-PARITY.md) maps its objects to the extracted Lean library, and the [proof spine](PROOF-SPINE.md) records the order of mathematical dependencies. The proposed architecture in §24 describes the destination as the theory grows.

The planned publication order places the affine witness and Hodge papers before the general Galois paper. Each companion develops its own construction and proof. The Galois paper cites those constructions, states the common criterion for comparing complementary projectors, and proves how the finite separable collision diagonal extends over models and acts in its realizations. [Affine witness comparison](https://github.com/what-social-construct/P-VS-NP/blob/4e72d51c0fcb981127d650718f235f51ec221326/manuscript/02-affine-disclosure/section.tex) · [Finite split Chow–Betti comparison](https://github.com/what-social-construct/HodgeConjecture/blob/28a519c11319c6fca2d9a2243ceb3571cbb5bab4/paper/main.tex#L3554-L3586)

## Central research objective

Develop a general geometric framework for the decomposition of finite separable field extensions, studying the behavior of their canonical constituents across geometric realizations and the obstructions governing their extension, descent, and rigidity.

The foundational hypothesis throughout is

$$
\boxed{L/K\text{ finite separable}.}
$$

The theory begins with an existing canonical decomposition rather than an abstract obstruction problem. Monodromy, ramification, inertia, sheaf geometry, characteristic classes, Chow theory, and cohomology emerge from the study of that decomposition.

### Foundational principles

- **Geometry is primary.** Realizations are induced by the originating geometry.
- **Decomposition is intrinsic.** Finite separability provides a canonical diagonal and residual complement.
- **The residual is not the obstruction.** Complementary geometry is a constituent of the space, not a defect.
- **Obstruction is geometric.** It concerns the failure of a prescribed decomposition, extension, or descent.
- **Rigidity governs determination.** It concerns the extent to which the geometry forces its admissible structures and realizations.
- **Universality is constructed, not assumed.** Different realizations should be connected through explicit mathematical comparison theorems.

---

# Part I — Foundations of Galois Geometry

## §1. Finite separable extensions

### 1.1. Foundational data

Let $L/K$ be finite separable, with normal closure $N/K$.

$$
K\subseteq L\subseteq N,
$$

$$
G=\operatorname{Gal}(N/K),
\qquad
H=\operatorname{Gal}(N/L).
$$

No additional foundational assumptions concerning dimension, characteristic, normality of $L/K$, or the structure of $G$.

### 1.2. Galois correspondence

Develop the geometry of intermediate fields, subgroups, normal subgroups, conjugacy classes, stabilizers, and quotient groups.

### 1.3. Finite étale geometry

Use the canonical equivalence between finite separable field extensions and connected finite étale schemes over a field:

$$
L/K
\longleftrightarrow
\operatorname{Spec}L\longrightarrow\operatorname{Spec}K.
$$

Étaleness is therefore foundational rather than an additional generic hypothesis.

### 1.4. Functoriality

Study restriction, base change, intermediate extensions, composition, and passage to normal closures.

**Implementation:** Extract existing modular finite-separability, normal-closure, and étaleness machinery from the Jacobian repository wherever applicable.

---

## §2. Galois sheets and monodromy

### 2.1. Intrinsic sheet geometry

Define

$$
\Sigma_{L/K}
=
\operatorname{Hom}_K(L,N)
\cong G/H.
$$

### 2.2. Faithfulness

Establish

$$
\operatorname{core}_G(H)
=
\bigcap_{g\in G}gHg^{-1}
=
1.
$$

The normal closure ensures that the complete sheet action is faithful.

### 2.3. Monodromy

Develop the action

$$
G\longrightarrow\operatorname{Sym}(\Sigma_{L/K})
$$

and its geometric realization through finite étale covers and étale fundamental groups.

### 2.4. Orbit and stabilizer geometry

Study transitivity, primitivity, block systems, stabilizers, and orbit decompositions.

For the action on $G/H$, a base is a tuple $(g_1H,\ldots,g_bH)$ with
$\bigcap_i g_iHg_i^{-1}=1$. By the fixed-field correspondence this is
equivalent to $g_1(L)\cdots g_b(L)=N$. Thus the base size counts the least
number of conjugate copies of $L$ whose compositum is the normal closure.
The ordered tuple is a point in a higher collision sheet set, and its
orbit has trivial stabilizer. This gives a finite group calculation to
compare with the higher collision factors. [GAP, §43.6](https://docs.gap-system.org/doc/ref/chap43.html).

### 2.5. Linearized monodromy

Introduce permutation representations

$$
V_\Sigma=k[\Sigma_{L/K}]
$$

over appropriate coefficient fields.

Distinguish the original sheet geometry from its linear realization.

The algebra of functions $N^{\Sigma^2}$ with its semilinear $G$-action
and marked idempotent $\mathbf 1_{\Delta_\Sigma}$ gives a first
reconstruction statement. Its primitive idempotents recover the pair
set and the $G$-action. Multiplication by the marked idempotent selects
the diagonal subset, which recovers $\Sigma$ as a $G$-set. Descent then
recovers the marked collision scheme and the finite étale cover.
Reconstruction after retaining only the permutation representation is
a separate question. [Stacks, Tag 03QR](https://stacks.math.columbia.edu/tag/03QR).

---

## §3. Canonical collision decomposition

This should remain one of the principal foundational sections.

### 3.1. Collision algebra

Define

$$
R_{L/K}=L\otimes_K L.
$$

Its geometric realization is

$$
\mathcal C_{L/K}
=
\operatorname{Spec}L
\times_{\operatorname{Spec}K}
\operatorname{Spec}L.
$$

### 3.2. Double-coset decomposition

Establish

$$
\boxed{
L\otimes_K L
\cong
\prod_{[g]\in H\backslash G/H}
N^{H\cap gHg^{-1}}.
}
$$

The factors correspond to the orbit geometry of ordered pairs of sheets.

### 3.3. Diagonal and residual

Let

$$
\mu:L\otimes_K L\longrightarrow L
$$

be multiplication, and define

$$
J_\Delta=\ker\mu.
$$

The residual algebra is

$$
R^\circ_{L/K}
=
R_{L/K}/\operatorname{Ann}(J_\Delta).
$$

Finite separability gives the canonical decomposition

$$
\boxed{
R_{L/K}\cong L\times R^\circ_{L/K}.
}
$$

Geometrically,

$$
\mathcal C_{L/K}
=
\Delta\sqcup\mathcal C^\circ_{L/K}.
$$

### 3.4. Intrinsic algebraic orthogonality

Let $e_\Delta$ and $e_\circ$ denote the corresponding idempotents.

$$
e_\Delta+e_\circ=1,
$$

$$
e_\Delta e_\circ=0,
$$

$$
e_\Delta^2=e_\Delta,
\qquad
e_\circ^2=e_\circ.
$$

Orthogonality therefore arises algebraically, independently of a metric or inner product.

### 3.5. Foundational terminology

| Object | Notation | Geometric role |
|---|---|---|
| Ambient collision geometry | $\mathcal C_{L/K}$ | Complete sheet relation |
| Diagonal | $\Delta$ | Distinguished constituent |
| Residual | $\mathcal C^\circ_{L/K}$ | Canonical complement |
| Diagonal projector | $e_\Delta$ | Distinguished projection |
| Residual projector | $e_\circ$ | Complementary projection |
| Obstruction | $\mathfrak O$ | Defect of a specified geometric property |

**The residual is the complement. Neither is inherently an obstruction.**

### 3.6. Higher collision geometry

Develop the higher tensor products

$$
R^{(n)}_{L/K}
=
L^{\otimes_K(n+1)}
$$

and their associated simplicial schemes.

Study higher sheet relations, multiple diagonals, simplicial decompositions, and the Čech nerve.

---

# Part II — Geometric Models, Ramification, and Boundary

## §4. Geometric realizations of finite separable extensions

### 4.1. Normalized models

Choose an appropriate normal integral model $Y$ of $K$.

Let $Y_L$ and $Y_N$ denote its normalizations in $L$ and $N$.

Under suitable finiteness hypotheses,

$$
Y_N\longrightarrow Y_L\longrightarrow Y.
$$

The field extension remains the originating datum throughout.

### 4.2. Geometric collision spaces

Study

$$
Y_L\times_Y Y_L
$$

and the relationship between its global geometry and its canonical generic decomposition.

### 4.3. Generic and global projectors

Investigate whether the generic idempotents

$$
e_\Delta,\qquad e_\circ
$$

extend to the geometric collision algebra.

### 4.4. Geometric specialization

Introduce smoothness, projectivity, properness, regularity, and characteristic assumptions only where required.

### 4.5. Model dependence

Distinguish intrinsic invariants of $L/K$ from invariants of a chosen geometric realization.

---

## §5. Ramification and inertia

Ramification and monodromy should constitute the central Galois-geometric machinery of the program.

### 5.1. Decomposition and inertia groups

For a valuation $w$ of $N$ lying above $v$ of $K$,

$$
I_w\trianglelefteq D_w\leq G.
$$

### 5.2. Local sheet geometry

Study the induced actions

$$
D_w\curvearrowright G/H,
\qquad
I_w\curvearrowright G/H.
$$

In particular,

$$
\operatorname{Stab}_{I_w}(gH)
=
I_w\cap gHg^{-1}.
$$

### 5.3. Ramification and degeneration

Let $A$ be a finite locally free $B$-algebra with finite étale generic fiber,
$C=A\otimes_B A$, $\mu:C\to A$ multiplication, and $J=\ker\mu$. For
$B\to B'$, write $A'$ and $C'$ for the base changes, $\mu'$ for the new
multiplication, and $J'=\ker\mu'$. Study the images of the annihilator,
the Noether different $D=\mu(\operatorname{Ann}_C J)$, and the contact
quotient $A/D$.

1. **Flat base change.** The diagonal kernel extends to $J'=JC'$ under
   arbitrary base change. For flat $B'$ and finitely generated $J$, the
   annihilator and different commute with base change. The annihilator is
   the kernel of simultaneous multiplication by a finite set of generators
   of $J$. The contact quotient then commutes with base change as well.
   [Stacks, Tag 07T8](https://stacks.math.columbia.edu/tag/07T8),
   [Tag 0BVM](https://stacks.math.columbia.edu/tag/0BVM).
2. **Closed fibers.** For any base change the extended annihilator is
   contained in $\operatorname{Ann}_{C'} J'$. Thus $D A'\subseteq D'$ and
   $(A/D)\otimes_B B'\twoheadrightarrow A'/D'$. Record equality of ideals
   separately from equality of supports. For finite-type algebras the support
   of the different is the non-unramified locus. Base change for Kähler
   differentials and Nakayama's lemma identify its inverse image with the
   new support. Rank-two monogenic families give exact comparisons via
   the derivative formula. The characteristic-two example in manuscript §2
   supplies the first such calculation.
   [Stacks, Tag 0BVU](https://stacks.math.columbia.edu/tag/0BVU),
   [Tag 0BWI](https://stacks.math.columbia.edu/tag/0BWI).
3. **A Gröbner degeneration.** Use weight $(1,1)$ on the three points
   $(0,0),(1,0),(0,1)$, with family
   $A=k[t,u,v]/(u^2-tu,uv,v^2-tv)$ and standard monomials $1,u,v$.
   At $t=0$ the image of the total diagonal annihilator has dimension
   three and the new annihilator has dimension four. The different and
   contact quotient still commute with this specialization.
   [Manuscript §2](manuscript/02-projector-extension/section.tex).
   Inertia from §5.2 concerns the normalizations with specified primes,
   so an inertia comparison for a Gröbner family requires compatible
   normalized models. [Bossinger–Mohammadi–Nájera Chávez, §3](https://arxiv.org/abs/2007.14972).
4. **Nonreduced specialization.** In a rank-five finite free order with
   split étale generic fiber, specialization modulo $t^3$ can enlarge the
   different itself. Use the explicit tensor-basis witness as a test case
   for the contact quotient map. [Rank-five example](research/NonflatDifferentSpecialization.md).

Use Singular for ideal quotients in a polynomial presentation and Gfan
when several weights need comparison. For a finite group action on a
presentation, first verify that the filtration is preserved, so the action
descends to the associated graded algebra. GAP can compute sheet stabilizers,
double cosets, and candidate bases for a specified action. Macaulay2, SageMath,
and polymake remain candidates for calculations involving resolutions,
symbolic examples, and fans, respectively. A calculation should record the
presentation, coefficient field, and weight or group action so that its
output can be checked by a proof. [Singular ideal operations](https://www.singular.uni-kl.de/Manual/latest/sing_99.htm),
[Fukuda–Jensen–Thomas](https://doi.org/10.1090/S0025-5718-07-01986-2),
[GAP permutation group manual](https://docs.gap-system.org/doc/ref/chap43.html).

### 5.4. Tame and wild geometry

Develop tame and wild ramification as distinct structural regimes.

Include higher ramification filtrations, different ideals, Artin conductors, and Swan conductors.

### 5.5. Characteristic two

Recover and refine the earlier characteristic-two research spine.

Use Artin–Schreier extensions

$$
L=K(\alpha),
\qquad
\alpha^2+\alpha=a
$$

as foundational examples of finite separable extensions with potentially wild behavior.

### 5.6. Local and global monodromy

Study the extent to which local inertia and ramification data determine or constrain global monodromy.

---

## §6. Boundary geometry

### 6.1. Étale locus

Let $U\subseteq Y$ be an open locus over which the normalized cover is finite étale.

Write

$$
j:U\hookrightarrow Y,
\qquad
i:B=Y\setminus U\hookrightarrow Y.
$$

### 6.2. Missing loci

For an open geometric model $X\subseteq Y_L$, study

$$
B_L=Y_L\setminus X.
$$

Distinguish missing loci in normalizations from compactification boundaries.

### 6.3. Boundary-supported ramification

Study valuations and inertia groups whose centers lie outside the original open model.

This replaces the informal notion of inertia “escaping” detection.

### 6.4. Boundary decomposition

Investigate how the generic diagonal and residual complement extend, intersect, or degenerate at the boundary.

### 6.5. Boundary rigidity

Determine which geometric hypotheses force a generic decomposition to persist globally.

### 6.6. Cohomology with supports

Develop the localization triangle

$$
R\Gamma_B(Y,\mathscr F)
\longrightarrow
R\Gamma(Y,\mathscr F)
\longrightarrow
R\Gamma(U,\mathscr F)
\xrightarrow{+1}.
$$

This provides a cohomological realization of boundary-supported geometry, though not every boundary class is a ramification obstruction.

---

# Part III — Decomposition and Obstruction Geometry

## §7. The intrinsic decomposition problem

This should be the conceptual center of the foundational manuscript.

The generic decomposition is already given:

$$
L\otimes_K L\cong L\times R^\circ_{L/K}.
$$

The question is how this decomposition behaves across its geometric realizations.

### 7.1. Distinguished and complementary constituents

Develop the geometry of the diagonal and its residual complement without identifying either with an obstruction.

### 7.2. Extension of decomposition

Investigate whether the generic decomposition extends to normalized geometric models.

### 7.3. Extension of projectors

For a geometric collision algebra $\mathcal R$ with generic fiber $R_{L/K}$, investigate the extension problem

$$
e_\Delta\in R_{L/K}
\quad\overset{?}{\longleftarrow}\quad
\widetilde e_\Delta\in\mathcal R.
$$

Where such an idempotent exists, it induces a complementary projector

$$
\widetilde e_\circ=1-\widetilde e_\Delta.
$$

### 7.4. A concrete foundational obstruction

For a finite locally free algebra model $\mathcal R$ over an integral base $Y$, consider the subalgebra generated by the generic diagonal idempotent:

$$
\mathcal R'=\mathcal R[e_\Delta]
\subseteq \mathcal R\otimes_{\mathcal O_Y}K.
$$

Define the candidate extension obstruction

$$
\boxed{
\mathfrak O_{\mathrm{split}}
=
\mathcal R'/\mathcal R.
}
$$

Then

$$
\mathfrak O_{\mathrm{split}}=0
\iff
e_\Delta\in\mathcal R.
$$

This is a concrete initial construction rather than an assumed universal obstruction object.

It distinguishes the residual geometry from the obstruction to its complementary realization.

### 7.5. Cohomological obstruction

Investigate how the obstruction to splitting or extending the decomposition can be expressed through appropriate extension classes, relative complexes, or cohomology with supports.

### 7.6. Obstruction support

Determine where the obstruction is supported and how its support relates to ramification, inertia, singularities, and boundary geometry.

### 7.7. Distinct rigidity problems

| Rigidity problem | Desired conclusion |
|---|---|
| Vanishing rigidity | A specified constituent or obstruction vanishes |
| Splitting rigidity | The canonical decomposition extends |
| Descent rigidity | Compatible geometric data descend |
| Reconstruction rigidity | Structural data determine the geometry |
| Quantitative rigidity | Obstruction size or complexity is uniformly controlled |

---

## §8. Galois decomposition and finite simple groups

### 8.1. Subgroup lattice geometry

Study the intermediate fields of $N/K$ through the subgroup lattice of $G$.

Do not privilege a single composition tower as the foundational decomposition.

### 8.2. Simple constituents

Use composition factors and normal series to investigate the internal structure of Galois groups.

### 8.3. CFSG

Use the classification of finite simple groups as an external structural theorem where appropriate.

Distinguish classification-independent results from classification-dependent results.

### 8.4. Geometric towers

A composition series induces a tower of finite Galois extensions with simple successive Galois groups.

Study these towers as particular realizations of the subgroup geometry.

### 8.5. Extension and assembly

Investigate how simple constituents assemble into the complete Galois geometry.

Composition factors alone do not determine the group, its sheet action, or its ramification.

### 8.6. Cohomological decomposition

Use the Lyndon–Hochschild–Serre spectral sequence

$$
E_2^{p,q}
=
H^p(Q,H^q(A,M))
\Longrightarrow H^{p+q}(G,M)
$$

for extensions

$$
1\longrightarrow A\longrightarrow G
\longrightarrow Q\longrightarrow1.
$$

### 8.7. Compatibility with geometric decomposition

Investigate how group-theoretic constituents interact with collision components, monodromy, inertia, and geometric obstruction classes.

**Research question:** Can the obstruction geometry be decomposed along simple Galois constituents while retaining the extension data necessary for reconstruction?

---

# Part IV — Sheaf Geometry and Cohomological Realizations

## §9. The Galois sheet sheaf

### 9.1. Intrinsic sheaf realization

The finite étale geometry induces a locally constant sheaf of finite sets

$$
\mathscr S
$$

with geometric stalk

$$
\mathscr S_{\bar u}\cong G/H.
$$

### 9.2. Monodromy and transport

Study the monodromy representation

$$
\rho:
\pi_1^{\mathrm{\acute et}}(U,\bar u)
\longrightarrow
\operatorname{Sym}(G/H).
$$

### 9.3. Linearized sheet sheaf

Construct

$$
\mathscr V=\mathbb Q_\ell[\mathscr S]
$$

or other appropriate coefficient realizations.

### 9.4. Sheaf decomposition

Study the decomposition induced by Galois orbits, invariant subspaces, and representation-theoretic projectors.

### 9.5. Boundary extensions

Investigate

$$
j_!\mathscr V,\qquad
Rj_*\mathscr V
$$

and their local behavior.

### 9.6. Subgroup-indexed geometry

Develop compatible systems over intermediate extensions using restriction, transfer, conjugation, and Mackey-type structures.

The subgroup lattice and sheaf geometry should complement one another rather than compete as foundational architectures.

---

## §10. Galois cohomology

### 10.1. Higher collision complexes

Recover cochain structures from the higher collision geometry and its descent data.

### 10.2. Group cohomology

For suitable coefficient modules $M$, study

$$
H^n(G,M).
$$

### 10.3. Obstruction classes

Identify the precise geometric problems represented by cohomological classes.

In particular, distinguish automorphisms, twisting, deformation, extension, and lifting obstructions.

For a projective linear action $G\to\operatorname{PGL}(V)$, lifts $T_g$
obey $T_gT_h=c(g,h)T_{gh}$ for scalars $c(g,h)$. Conjugation by the
$T_g$ gives a genuine action on $\operatorname{End}(V)$ because the scalars
cancel. A marked endomorphism can therefore descend under this action
even when the class of $c$ in $H^2(G,k^\times)$ obstructs a linear lift
on $V$. This is a test for what preservation of a projector determines
about the underlying action. For semilinear lifts the cocycle uses the
induced action on $k^\times$. [Freed, §1](https://arxiv.org/html/2307.08147#S1).

### 10.4. Inertia cohomology

Study restriction maps

$$
H^n(G,M)\longrightarrow H^n(I_w,M).
$$

### 10.5. Relative and supported cohomology

Investigate how boundary-supported obstruction geometry is represented cohomologically.

### 10.6. Continuous realizations

Extend the finite theory through systems of finite extensions where continuous Galois cohomology is required.

### 10.7. Quantitative cohomology

Study obstruction rank, exponent, torsion, support, filtration, and uniform boundedness.

---

## §11. Harmonic and orthogonal realizations

Recover the relevant general machinery from our earlier Hodge Laplacian and harmonic cochain work.

### 11.1. Geometrically induced cochain complexes

Construct suitable cellular, analytic, or finite-dimensional cochain realizations.

### 11.2. Hodge Laplacian

Under the appropriate inner product hypotheses,

$$
\Delta_k
=
d_k^*d_k+d_{k-1}d_{k-1}^*.
$$

### 11.3. Harmonic decomposition

$$
\boxed{
C^k
=
\operatorname{im}d_{k-1}
\overset{\perp}{\oplus}
\ker\Delta_k
\overset{\perp}{\oplus}
\operatorname{im}d_k^*.
}
$$

### 11.4. Algebraic versus metric orthogonality

Compare the algebraic relation

$$
e_\Delta e_\circ=0
$$

with orthogonal decompositions arising in suitable inner product realizations.

### 11.5. Harmonic representatives

Investigate harmonic realizations of cohomological obstruction classes.

### 11.6. Compatibility of decompositions

In [§4.8](manuscript/04-realization-comparisons/section.tex) the two-term complex on the real sheets of $\mathbb Q(\sqrt2)$ has a Laplacian $8(I-P)$ for the coordinate difference differential. With zero differential the same projector acts on harmonic representatives and both blocks have eigenvalue zero. The [remaining formalization](PROOF-PLAN.md#next-proofs-in-galois) concerns spectral recovery and the choice of a compatible cochain action in other models.

For idempotents $P_X$ and $P_Y$ in an additive category, a comparison
$T\colon X\to Y$ satisfying $TP_X=P_YT$ also satisfies
$T(1-P_X)=(1-P_Y)T$. With splittings, the restrictions to the two
constituents give the components of $T$. A functor sends the inclusion and
retraction of a given splitting to a splitting. Additivity preserves the
formula for the complement, and a dagger functor preserves
self-adjointness. [Baez–Stay, §§2.3 and 2.7](https://math.ucr.edu/home/baez/rosetta.pdf).

### 11.7. Harmonic projection and the Green operator

For a map $T\colon H\to K$ between finite-dimensional inner product
spaces, $T^+T$ projects onto $(\ker T)^\perp$ and $TT^+$ projects onto
$\operatorname{im}T$. The restriction $T\colon(\ker T)^\perp\to
\operatorname{im}T$ is an isomorphism with inverse induced by $T^+$.
The categorical version uses the two dagger idempotents and their
splittings. [Cockett–Lemay, Definition 2.3 and Lemma 3.7](https://doi.org/10.4204/EPTCS.384.10).

For the existing positive semidefinite degree-one Laplacian $\Delta$,
define $G_\Delta$ by inverting $\Delta$ on $\operatorname{im}\Delta$
and extending by zero on $\ker\Delta$. The comparison to formalize is

$$
P_{\mathrm{harm}}=1-\Delta G_\Delta,
\qquad
G_\Delta\Delta=\Delta G_\Delta=P_{\operatorname{im}\Delta}.
$$

If $T\Delta_X=\Delta_YT$, then $T$ sends each kernel into the other
kernel and each range into the other range. Thus $T$ intertwines the
harmonic projectors and Green operators. On the ranges this follows by
inverting the restricted Laplacians, and on the kernels the Green operators
are zero. The existing isometric cochain comparison supplies the Laplacian
intertwining hypothesis. The Green operator here uses the full Laplacian.
[Degree-one Hodge model](GaloisObstructionTheory/Homotopical/Sheaf/Hodge.lean),
[isometric cochain comparison](GaloisObstructionTheory/Homotopical/Sheaf/Equivalence.lean),
[pinned range inverse](https://github.com/tonysf/rockafellar/blob/10e9c0beba469f001425f5b2aa9d2fb4f317ba65/RockafellarWets/Chapter11/QuadraticPseudoinverse.lean#L19).

In the two-term complex $\mathbb R\xrightarrow{t}\mathbb R$, the
Laplacian in the target degree is $t^2$. The harmonic projector in that
degree is zero for $t\ne0$ and the identity for $t=0$. The Green operator
is multiplication by $t^{-2}$ off zero and zero at zero. This rank jump
gives a test case for continuity and extension of metric projectors in
families.

---

# Part V — Intersection Theory and Universal Realization

## §12. Chow-theoretic realizations

### 12.1. Collision cycles

Study cycles associated with collision components, residual geometry, and Galois graphs.

### 12.2. Algebraic correspondences

For smooth projective $X$ of dimension $d$,

$$
\operatorname{Corr}^{0}(X,X)
=
\mathrm{CH}^{d}(X\times X)_{\mathbb Q}.
$$

### 12.3. Correspondence projectors

Investigate the extension of generic Galois idempotents to algebraic correspondences.

Start with the Artin motive of $Y=\mathcal C_{L/K}$. Over a marked normal
closure $N$, let $S=Y(N)=\Sigma^2$. A closed point of $Y\times_K Y$ gives
the matrix of its $G$-orbit in $S\times S$. This identifies rational
zero-cycles on $Y\times_K Y$ with the invariant matrices in
$\operatorname{End}_{\mathbb Q[G]}(\mathbb Q[S])$. The [proved Artin comparison](GaloisObstructionTheory/Hodge/Realization/Chow/CollisionArtinComparison.lean) sends
push–pull composition to matrix multiplication and the two partial
diagonals to the coordinate projectors for $\Delta_\Sigma$ and its
complement. Rational zero-cycles on $Y$ alone give the invariant vectors
in $\mathbb Q[S]$. The existing finite split Chow–Betti comparison provides
the split calculation for this descent step. The [remaining additive Chow comparison](PROOF-PLAN.md#next-proofs-in-galois) concerns the two clopen components over the base field.
[Laga–Shnidman, §4.7, Lemma 4.3](https://doi.org/10.1515/crelle-2024-0102),
[split computation](GaloisObstructionTheory/Hodge/Realization/Betti/Examples/SplitGaloisMarkedComparison.lean).

### 12.4. Boundary-supported cycles

Use Chow localization:

$$
\mathrm{CH}_i(B)
\longrightarrow
\mathrm{CH}_i(Y)
\longrightarrow
\mathrm{CH}_i(U)
\longrightarrow0.
$$

### 12.5. Equivariant Chow theory

Retain symmetry and stabilizer information through equivariant intersection-theoretic constructions.

---

## §13. Characteristic-class realizations

### 13.1. Coherent and perfect realizations

Associate appropriate obstruction objects to classes in

$$
G_0(Y)
\quad\text{or}\quad
K_0(Y).
$$

### 13.2. Chern characters

Where defined, study

$$
\operatorname{ch}:
K_0(Y)\longrightarrow\mathrm{CH}^{*}(Y)_{\mathbb Q}.
$$

### 13.3. Localized characteristic classes

Investigate classes supported on ramification and boundary loci.

### 13.4. Normal and excess intersection geometry

Study normal bundles, normal cones, and intersections of diagonal and residual components.

### 13.5. Ramification as a prototype

Use established comparisons between the different ideal, relative differentials, ramification divisors, and relative canonical classes.

For finite separable morphisms of smooth curves,

$$
K_X\sim f^*K_Y+R_f.
$$

This supplies an existing example of geometric information admitting several compatible realizations.

### 13.6. Information loss

Distinguish

$$
\mathfrak O=0,
\qquad
[\mathfrak O]=0,
\qquad
\operatorname{ch}([\mathfrak O])=0.
$$

These conditions must not be identified without a detection theorem.

---

## §14. Universal cohomological realization

A longer-term foundational research strand.

### 14.1. Common originating geometry

Investigate whether the different obstruction realizations admit a common derived or motivic source.

### 14.2. Relative and equivariant geometry

Retain the field extension, Galois action, diagonal, residual complement, ramification, and boundary data.

### 14.3. Universal property

Investigate whether there exists an object $\mathcal U(\mathfrak O)$ through which a specified family of realizations factors.

$$
\begin{array}{ccccc}
&&\mathfrak O&&\\
&&\downarrow&&\\
&&\mathcal U(\mathfrak O)&&\\
&\swarrow&\downarrow&\searrow&\\
\mathcal R_{\mathrm{Gal}}&&
\mathcal R_{\mathrm{CH}}&&
\mathcal R_{\mathrm{coh}}
\end{array}
$$

### 14.4. Motivic and bivariant comparisons

Investigate existing motivic, equivariant, and bivariant frameworks before introducing new universal constructions.

### 14.5. Compatibility

Establish the conditions under which different realizations genuinely express the same obstruction geometry.

### 14.6. Detection and reconstruction

Determine which realizations are conservative, which lose information, and whether families of realizations jointly detect the originating obstruction.

An evaluation table $E\colon X\times X\to\mathbb F_2$ uses the same
diagonal restriction on functions. In the split function algebra let
$e_\Delta$ be the indicator of equal pairs. The function
$d(x)=1-E(x,x)$ extends by zero from the diagonal to $e_\Delta(1-E)$.
The off-diagonal summand is selected by multiplication by $1-e_\Delta$.
For each index $c$, the value $d(c)$ differs from $E(c,c)$, so $d$ differs
from every indexed row. A computational separation also requires control
of the complexity of forming $d$ in the ambient class.

**Universality remains a research objective, not a foundational assumption.**

---

# Part VI — Rigidity and the Inverse Problem

## §15. Galois rigidity

### 15.1. Decomposition rigidity

Determine when the canonical generic decomposition persists globally.

### 15.2. Ramification rigidity

Determine when local ramification data force global geometric constraints.

### 15.3. Monodromy rigidity

Investigate when prescribed monodromy data determine a cover.

### 15.4. Reconstruction

Study the recoverability of Galois geometry from its realizations.

**Arithmetic examples of effective reconstruction.** Given the prime-power
factorization of $M$, the Chinese remainder theorem expresses $\mathbb Z/M\mathbb Z$
as a product of the corresponding prime-power rings. The factors determine
the primitive idempotents, and each primitive idempotent $e$ recovers its
prime-power factor as $\gcd(M,1-e)$, using an integer representative for $e$.
This gives an exact comparison between factorization and recovery of a ring
decomposition.

For discrete logarithms, take $h=g^x$ with $g$ of order $r>1$. On
$\Gamma=(\mathbb Z/r\mathbb Z)^2$ define $\phi_x(a,b)=g^a h^b$. Its kernel is
$H_x=\{(-xb,b):b\in\mathbb Z/r\mathbb Z\}$. The map
$(u,v)\mapsto(u,v-u)$ identifies the collision set
$\Gamma\times_{\langle g\rangle}\Gamma$ with $\Gamma\times H_x$ and sends
the diagonal to $\Gamma\times\{0\}$. The diagonal and residual sizes are
independent of $x$. The marked inclusion $H_x\subseteq\Gamma$ determines
$x$ by the unique element of $H_x$ with second coordinate $1$. In the
character basis of $\Gamma$, averaging over $H_x$ selects the characters
indexed by $(a,xa)$. These statements specify which data determine $x$.
Bounds for computing those data depend on the input model.
[Shor, §6](https://arxiv.org/html/quant-ph/9508027#S6),
[Bach, *Discrete Logarithms and Factoring*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1984/5973.html).

### 15.5. Comparison and transfer

#### Detecting a subtorus by collisions of weights

Let $H\subseteq T$ be tori over $\mathbb Q$, let $G$ be the Galois group of a common finite Galois splitting field, and let $M=X^*(T)$ be the geometric character lattice. Restriction $r:M\to X^*(H)$ is surjective. Its kernel $\Lambda$ is saturated since the target is torsion-free, and is $G$-stable since the inclusion is defined over $\mathbb Q$. Thus $H=T$ exactly when $\Lambda=0$. For the set $W\subset M$ of distinct weights of a representation, the off-diagonal pairs in $W\times_{X^*(H)}W$ are precisely the pairs with $0\ne\alpha-\beta\in\Lambda$. [Character-restriction square in manuscript §5](manuscript/05-rigidity-and-scope/section.tex#L42)

**Detection criterion.** Suppose $M_{\mathbb Q}=\mathbb Q\delta\oplus\bigoplus_i U_i$ is a sum of pairwise nonisomorphic simple $\mathbb Q[G]$-modules. Assume $\Lambda_{\mathbb Q}\cap\mathbb Q\delta=0$ and each $U_i$ contains a nonzero difference $\alpha_i-\beta_i$ of weights from $W$. If $\Lambda\ne0$, semisimplicity and multiplicity one imply that $\Lambda_{\mathbb Q}$ contains an entire $U_i$. Saturation gives $M\cap\Lambda_{\mathbb Q}=\Lambda$, so $r(\alpha_i)=r(\beta_i)$. The sum $R$ of the constituents outside $\Lambda_{\mathbb Q}$ is its unique $G$-stable complement, and $r_{\mathbb Q}$ identifies $R$ with $X^*(H)_{\mathbb Q}$. The constituent projectors act on $M_{\mathbb Q}$. An integral $G$-equivariant splitting would require a separate argument.

**Why the weights matter.** Take $T=\mathbb G_m^2$ with its two coordinate weights $e_1,e_2$ and $H=\{(t,t^2)\}$. The restricted weights have exponents $1$ and $2$, so the centralizer of either torus on the coordinate representation consists of diagonal matrices. Yet $\ker r=\mathbb Z(2e_1-e_2)$. Here no nonzero difference between the two weights belongs to the kernel.

**Abelian complex multiplication.** For an abelian CM field $E$, take the product $A_E$ over all its CM types. In Krisman's construction the rational character module of $T=\operatorname{MT}(A_E)$ identifies with the constant functions on $G=\operatorname{Gal}(E/\mathbb Q)$ plus $\mathbb Q[G]^-$, where complex conjugation acts as $-1$. The determinant restricts surjectively on $H=G_{\mathrm{dRB}}(A_E)$, excluding the constant direction from its kernel. Every CM-type indicator occurs as the image of an actual weight of $H^1_B(A_E,\mathbb Q)$. Lemma C produces a difference of two such indicators in each odd simple constituent. Over a splitting field a collision then supplies a nonzero map between distinct weight spaces that commutes with $H$. It has nonzero $T$-weight. Full faithfulness on abelian $H^1$ and the Hodge description give equal rational centralizers, and invariants commute with extension of scalars. This excludes the collision. The preprint deduces $G_{\mathrm{dRB}}(B)=\operatorname{MT}(B)$ for $B/\overline{\mathbb Q}$ isogenous to a product of abelian varieties with CM by fields abelian over $\mathbb Q$. [Krisman, Lemma C, Theorems A and 4.1](https://hexagonmath.org/pdf/2611.01273v1#page=7) · [Ji, Corollary 2.5](https://arxiv.org/html/2607.23171v2#S2) · [Kreutz–Shen–Vial, Theorems 5.4 and 5.12](https://arxiv.org/html/2206.08618v3#S5)

**A witness in $\mathbb Q[C_6]$.** Let $G=\langle g\rangle$ have order six and put $c=g^3$. The CM types $S=\{1,g,g^5\}$ and $S'=\{g,g^2,g^3\}$ each choose one element of every pair $\{t,ct\}$. Their indicator difference and the rational projector onto the primitive sixth-root constituent are

$$
y=1_S-1_{S'}=(1-g^3)(1-g^2),\qquad
e_6=\frac{1-g^3}{2}\left(1-\frac{1+g^2+g^4}{3}\right).
$$

The first factor of $e_6$ selects the characters odd under $c$. The second removes those trivial on $\langle g^2\rangle$. Together they select exactly the characters of order six. The factors are commuting idempotents, $cy=-y$, and $(1+g^2+g^4)y=0$ since $(1+g^2+g^4)(1-g^2)=1-g^6=0$. Thus $e_6^2=e_6$ and $e_6y=y\ne0$. If a hypothetical kernel contains this constituent rationally, the two displayed weights collide on restriction.

### 15.6. Deformation versus obstruction

Distinguish the absence of deformations from the absence of obstructions to deformation.

These are different cohomological conditions.

---

## §16. The inverse Galois problem

### 16.1. Forward and inverse geometry

$$
\text{Field extension}
\longrightarrow
\text{Galois symmetry}
$$

versus

$$
\text{Prescribed symmetry}
\longrightarrow
\text{Geometric realization}.
$$

### 16.2. Branched covers

Study regular Galois extensions of function fields and their geometric realizations.

### 16.3. Local monodromy tuples

For prescribed conjugacy classes $C_i\subseteq G$, investigate

$$
g_i\in C_i,
\qquad
g_1\cdots g_r=1,
\qquad
\langle g_1,\ldots,g_r\rangle=G.
$$

### 16.4. Hurwitz spaces

Study the geometry of admissible realizations, connected components, descent, and rationality.

### 16.5. The rigidity method

Incorporate established rigidity techniques from inverse Galois theory.

### 16.6. Realization obstructions

Investigate whether the common obstruction framework yields additional existence, descent, or reconstruction results.

This is arguably the most intrinsically Galois-theoretic application of the research program.

---

# Part VII — Geometric Specializations

The applications should follow the general theory, not determine its foundational architecture.

## §17. The affine case — Jacobian conjecture

Recover the existing collision geometry construction for Keller maps.

$$
K=\mathbb C(F_1,\ldots,F_n),
\qquad
L=\mathbb C(x_1,\ldots,x_n).
$$

Develop the relationship between étaleness, residual geometry, normalization, boundary ramification, and diagonal rigidity.

Preserve the existing dimension-independent results, planar reductions, degree-specific arguments, and unresolved boundary implications.

For an integral scalar polynomial $f$ on $\mathbb A^n$, the rank of the
rational span of its partial derivatives gives the number $r$ of
integral linear coordinates required by the factorization in
Kalai–Kumar–Volk, Lemma 4.4. In these coordinates $f=g\circ\pi$ with
$\pi:\mathbb A^r\times\mathbb A^{n-r}\to\mathbb A^r$ the projection.
Its self-fiber product over $\mathbb A^1$ is the self-fiber product for
$g$ times $\mathbb A^{2(n-r)}$. The diagonal in this product imposes
equality of the two redundant coordinates as well as the diagonal
conditions for $g$. When $r<n$, these redundant directions give
positive-dimensional fibers. This test belongs to the analysis of
affine presentations. [Kalai–Kumar–Volk, Lemma 4.4](https://arxiv.org/html/2611.21201v1#S4).

In this application, the desired conclusion is residual vanishing:

$$
R^\circ_{L/K}=0.
$$

That is a specific rigidity objective, not the general definition of obstruction.

## §18. Hodge realizations of collision correspondences

Let $X$ be a smooth projective complex variety of dimension $d$. Suppose a collision construction supplies a correspondence $p\in\mathrm{CH}^d(X\times X)_{\mathbb Q}$ with $p\circ p=p$. The diagonal class is the identity for composition, so $[\Delta_X]-p$ gives the complementary projector. The comparison problem here is to identify the actions of these two specified cycles on rational cohomology and determine their image Hodge structures. For finite split sheets the cycle class map is an isomorphism in degree zero, and the local Lean proof uses its inverse to lift each class in that model. [Finite split proof](GaloisObstructionTheory/Hodge/Realization/Betti/Examples/SplitTateBlock.lean#L189).

The Hodge Conjecture repository owns the converse existence problem. Given a rational class $\alpha$ of type $(r,r)$ in $H^{2r}(X,\mathbb Q)$, does some $z\in\mathrm{CH}^r(X)_{\mathbb Q}$ satisfy $\operatorname{cl}(z)=\alpha$? The rational Hodge conjecture asks this for every such $X$, $r$, and $\alpha$. The upstream Lean interface distinguishes a statement for one model from a statement quantified over a family. Our comparison project pins the Hodge results used here. [Hodge class interface](https://github.com/what-social-construct/HodgeConjecture/blob/1dd1b2790bd0530d1a32cab417674dc6551fa984/HodgeConjecture/Realization/HodgeClasses.lean), [comparison project](research/HodgeComparison/lakefile.toml).

For the abelian CM varieties of [§15.5](#detecting-a-subtorus-by-collisions-of-weights), equality of the two symmetry groups identifies rational de Rham–Betti classes on powers with Hodge classes, which are André-motivated. Surjectivity of $\mathrm{CH}^r(B^n)_{\mathbb Q}\to\operatorname{Hdg}^r(B^n)$ is the further cycle-class question. Taking geometric weights of a rational torus preserves the original coefficient problem. Defining de Rham–Betti classes with algebraic Betti coefficients changes it. [Krisman, Remarks 4.2 and 6.2](https://hexagonmath.org/pdf/2611.01273v1#page=8) · [Kreutz–Shen–Vial, Remark 5.15](https://arxiv.org/html/2206.08618v3#S5.SS4)

### Polarized abelian varieties

Galois Obstruction Theory owns the general Rosati equality criterion and its realization hypotheses. Let $A$ be an abelian variety of dimension $g>0$ over an algebraically closed field $K$, and let $H$ be the numerical class of a symmetric ample line bundle. For a group endomorphism $x$ of $A$, put

$$
Q_H(x)=\frac{x^*H\cdot H^{g-1}}{H^g},\qquad E=\operatorname{End}^0(A)=\operatorname{End}(A)\otimes_{\mathbb Z}\mathbb Q.
$$

**Written geometric proof.** The theorem of the cube gives a quadratic form that extends to $E$. For $x\ne0$ the image of $x$ has positive dimension. A suitable hyperplane section for a very ample multiple of $H$ pulls back to a nonzero effective divisor, whose intersection with $H^{g-1}$ is positive. Homogeneity gives positivity on nonzero rational quasi-endomorphisms. On $E_{\mathbb R}=E\otimes_{\mathbb Q}\mathbb R$, density gives positive semidefiniteness. A singular rational Gram matrix would have a nonzero rational kernel vector, so the real extension is positive definite. Consequently $Q_H(u-v)=0\iff u=v$ for $u,v\in E_{\mathbb R}$. [Written proof of the degree form and positivity](https://github.com/long-mathematics/abelian-degree-polynomials/blob/117cb4e316eb7977ff7144e68ab8fe7c8c1f0f21/papers/abelian_comparison_streamlined.tex#L33-L81).

**Written realization proof.** Write $x^\dagger=\varphi_H^{-1}x^\vee\varphi_H$. For a prime $\ell\ne\operatorname{char}K$, the degree–determinant identity on the rational Tate module gives
$$
\operatorname{Tr}_{V_\ell A}(x^\dagger x)=2g\,Q_H(x)\qquad(x\in E).
$$
For the complex realization choose an abstract field embedding $\iota:\overline{\mathbb Q}_\ell\hookrightarrow\mathbb C$ and put $V=V_\ell A\otimes_{\mathbb Q_\ell,\iota}\mathbb C$. There is a single positive definite Hermitian form on $V$ for which the action of $x^\dagger$ is the adjoint of the action of $x$ for every $x\in E$. With $W=\operatorname{End}_{\mathbb C}(V)$ viewed as a **real** vector space, set $B(T)=\operatorname{Re}\operatorname{Tr}_{\mathbb C}(T^*T)$. The real-linear extension $\rho:E_{\mathbb R}\to W$ then satisfies $B(\rho x)=2g\,Q_H(x)$. The construction of $Q_H$, its geometric positivity, the Tate trace identity, and the compatible Hermitian form have written proofs. Formalizing these geometric inputs in Lean remains open. [Degree identity and Hermitian comparison](https://github.com/long-mathematics/abelian-degree-polynomials/blob/117cb4e316eb7977ff7144e68ab8fe7c8c1f0f21/papers/abelian_comparison_streamlined.tex#L50-L91).

**Lean proofs.** Import `GaloisObstructionTheory.Hodge.LinearAlgebra.PolarizedDegreeComparison`. The three declarations below belong to the namespace `HodgeConjecture.PolarizedDegreeComparison`. For the geometric application take $Q=Q_H$ and $c=2g$. [Lean source](GaloisObstructionTheory/Hodge/LinearAlgebra/PolarizedDegreeComparison.lean).

| Declaration | Hypotheses | Proven statement |
| --- | --- | --- |
| `sub_eq_zero_iff` | A positive definite quadratic form $Q$ | $Q(u-v)=0\iff u=v$ |
| `realized_sub_eq_zero_iff` | Also a linear $\rho$, a target quadratic form $B$, and $B(\rho x)=cQ(x)$ for every $x$, with $c\ne0$ and no zero divisors in the scalar ring | $B(\rho u-\rho v)=0\iff u=v$ |
| `injective_of_quadratic_pullback` | The same pullback hypotheses | $\rho$ is injective |

Further geometric targets include mixed-degree comparison with exterior powers and its specialization to Frobenius on a curve Jacobian. P-vs-NP owns the smooth model of its degree-24 curve, the Frobenius calculation on its genus-43 Jacobian, and the common-line application. [Hu's abelian comparison](https://doi.org/10.1090/jag/806), [P-vs-NP handoff](https://github.com/what-social-construct/P-VS-NP/blob/05571eb96020927455f3eb3641d27e572a1e132c/SOURCE-LEDGER.md#handoff-to-galois-collision).

## §19. Quasi-projective and singular geometry

Study compactifications, mixed Hodge structures, singular characteristic classes, normalization, and boundary-supported obstruction geometry.

Investigate which realization theorems survive without smoothness or projectivity.

## §20. Arithmetic geometry

Develop arithmetic inertia, local–global cohomology, descent, and quantitative obstruction bounds.

## §21. Real Galois geometry — Riemann hypothesis

The companion proves the determinant and divisor identities used below. In §3, complex conjugation splits the cyclotomic zero divisor into the contribution of the maximal real subfield and the contribution of the odd Dirichlet characters. This identifies the multiplicities to which Axiom Math’s totally real and CM nonvanishing theorems apply. Section 4 traces the one-sided estimate for Dirichlet characters. [Frobenius and Cyclotomic Zero Divisors](frobenius-and-cyclotomic-zero-divisors.pdf) · [Sources and proof status](SOURCE-LEDGER.md#related-perspective)

Begin with the finite separable quadratic extension

$$
\mathbb C(s)/\mathbb C(s(1-s)).
$$

The collision decomposition is

$$
(s-t)(1-s-t)=0.
$$

Introduce the real structure and twisted diagonal

$$
s=1-\bar s.
$$

Then

$$
\operatorname{Fix}(s\mapsto1-\bar s)
=
\left\{s:\operatorname{Re}(s)=\frac12\right\}.
$$

The involution preserves the nontrivial zeta zero divisor. Invariance alone allows a pair of zeros exchanged by the involution. Confinement to its fixed locus requires an argument that the multiplicity at every off-line point vanishes.

In the pinned Dirichlet argument, write $Q$ for the enlarged modulus and $n_Q(s)$ for the sum over characters modulo $Q$ of the zero orders of the pole-removed functions $\widetilde L(s,\chi)$. The index-corrected covolume comparison gives a one-sided weighted prime-sum estimate for each admissible twist prime. For a candidate $\rho\ne 1$ and $1/2<\beta<\Re\rho$, the proof chooses a twist with no twisted zeros in the required range. The transform residue at $\rho$ is then $n_Q(\rho)/(\varphi(Q)\rho(1-\rho))$. Landau's lemma makes the residue zero. Since the orders are nonnegative, every character's order at $\rho$ is zero. The half-plane proof supplies the bound to the criterion. The public export applies reflection to the resulting nonvanishing theorem. [Covolume comparison](https://github.com/leanprover-community/riemann-hypothesis/blob/628d7ed149e6ba156da2725e296861b6990cadb7/src/New/Reduction/MainInequality.lean#L124-L137) · [Bound and change of modulus](https://github.com/leanprover-community/riemann-hypothesis/blob/628d7ed149e6ba156da2725e296861b6990cadb7/src/New/Reduction/OneSidedBound.lean#L198-L265) · [Residue and orders](https://github.com/leanprover-community/riemann-hypothesis/blob/628d7ed149e6ba156da2725e296861b6990cadb7/src/New/Reduction/Zeros/Criterion.lean#L36-L86) · [Public export](https://github.com/leanprover-community/riemann-hypothesis/blob/628d7ed149e6ba156da2725e296861b6990cadb7/src/Main.lean#L7-L19)

There is also a classical interpretation of this integer. For $K_Q=\mathbb Q(\zeta_Q)$, cyclotomic factorization gives

$$
n_Q(s)=\operatorname{ord}_s\zeta_{K_Q}\qquad (0<\Re s<1).
$$

Indeed, the factorization uses the primitive character inducing each character modulo $Q$. Passing to the imprimitive function changes finitely many Euler factors, all nonzero for $\Re s>0$, and the principal pole correction is nonzero in the open strip. Orders therefore add. This identifies the arithmetic zero divisor detected by the estimate. Identifying its multiplicities with a supported cohomology group or a collision projector would require a further comparison. For a smooth projective curve over a finite field the determinant formula already gives such a spectral interpretation of its zeta numerator on $H^1$. The order of a root equals the algebraic multiplicity of the reciprocal Frobenius eigenvalue. [Cyclotomic factorization](https://people.reed.edu/~jerry/361/lectures/zetacyclo.pdf#page=5) · [Weil's theorem for curves](https://stacks.math.columbia.edu/tag/03W2)

## §22. Mathematical physics — future research strand

**Wtf Is a Particle, Anyway?**  
*Geometry, Rigidity, and the Emergence of Realizations*

Investigate symmetry, representation-theoretic decomposition, geometric realization, quantum numbers, reconstruction, and rigidity.

This would remain a separate research strand requiring a bridge beyond finite separable field extensions.

---

# Part VIII — Semantic Parity and Formalization

## §23. Semantic parity convention

Preserve the existing `SEMANTIC-PARITY.md` architecture, extending it with the leftmost **Realization** column.

Group rows by their originating intrinsic object.

### Originating object: Canonical collision decomposition

| Realization | Manuscript notation | Semantic role | Lean declaration / owner | Status / guardrail |
|---|---|---|---|---|
| Field-theoretic | $L/K$ | Originating extension | Existing foundations | Finite separable |
| Algebraic | $L\otimes_K L$ | Collision algebra | Existing collision modules | Canonical |
| Galois | $H\backslash G/H$ | Component indexing | Existing Galois modules | Orbit decomposition |
| Scheme-theoretic | $\Delta\sqcup\mathcal C^\circ$ | Generic geometric decomposition | Existing fiber-product machinery | Generic splitting |
| Projector | $e_\Delta,e_\circ$ | Complementary idempotents | Existing idempotent machinery | Algebraic orthogonality |
| Sheaf-theoretic | $\mathscr F_\Delta\oplus\mathscr F_\circ$ | Clopen sheaf splitting | [Étale sheaf square](GaloisObstructionTheory/Hodge/SheafCohomology/EtaleSheafComparison.lean) | Proved for localized pushforwards on the small étale site |
| Representation | $\Lambda[\Sigma^2]\simeq(p_*\underline\Lambda)_{\bar\eta}$ | Sheet action and diagonal projector | [Equivariance](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionPushforwardStalk.lean), [projector square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionStalkProjector.lean) | Proved for the constant finite pushforward on the affine collision |
| Chow-theoretic | Correspondence classes | Cycle realization | [Split Chow–Betti square](GaloisObstructionTheory/Hodge/Realization/Betti/Examples/SplitSingularComparison.lean) | Proved on rational singular cohomology in degree zero of the split complex model |
| Cohomological | $H^\bullet$ | Derived realization | [Finite pushforward](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionPushforwardCohomology.lean), [collision cohomology square](GaloisObstructionTheory/Hodge/SheafCohomology/CollisionContinuousComparison.lean) | In every degree the natural comparison with continuous Galois cohomology intertwines the diagonal projector on underlying abelian groups. |
| Harmonic | $\ker\Delta_k$ | Harmonic realization | [Harmonic representatives](GaloisObstructionTheory/Homotopical/Sheaf/HarmonicCohomology.lean) | Degree one on finite real cellular cochains. The harmonic square takes a symmetric degree-one cochain action. |

The [semantic parity table](SEMANTIC-PARITY.md) gives the full hypotheses, declarations, and status of each comparison.

### 23.1. Comparison theorems

Record the precise relationships between rows.

### 23.2. Independent proof statuses

Distinguish formalization status from realization-comparison status.

### 23.3. Terminological guardrails

Preserve the distinction between diagonal, residual, complement, obstruction, and rigidity throughout the program.

### 23.4. External foundations

Explicitly identify cited mathematical results, imported Lean theorems, parameterized assumptions, and unresolved proof obligations.

---

## §24. Repository architecture

```text
galois-obstruction-theory/
│
├── GaloisObstructionTheory/
│   ├── Foundations/
│   ├── Etale/
│   ├── Galois/
│   ├── Monodromy/
│   ├── Collision/
│   ├── Decomposition/
│   ├── Ramification/
│   ├── Boundary/
│   ├── Obstruction/
│   ├── Sheaves/
│   ├── Realizations/
│   │   ├── Algebraic/
│   │   ├── Galois/
│   │   ├── Cohomological/
│   │   ├── Harmonic/
│   │   ├── Chow/
│   │   └── Characteristic/
│   ├── Comparison/
│   ├── Rigidity/
│   └── Inverse/
│
├── research/
│   ├── SimpleFactors/
│   ├── WildRamification/
│   ├── CharacteristicTwo/
│   ├── UniversalRealization/
│   └── OpenProblems/
│
├── manuscript/
├── SEMANTIC-PARITY.md
├── PROOF-SPINE.md
├── SOURCE-LEDGER.md
├── RESEARCH-PROGRAM.md
├── BUILD-PROVENANCE.md
├── CONTRIBUTING.md
└── README.md
```

### Extraction policy

Duplicate clean, modular, dimension-independent constructions from the existing repositories while preserving proofs, attribution, and provenance.

Avoid rewriting established mathematics merely to accommodate new terminology. Generalization and refactoring should occur after establishing standalone build parity.

---

# Publication and research program architecture

Rather than attempting to publish all of the above as one enormous paper, I would divide it into interconnected manuscripts.

| Manuscript | Primary subject |
|---|---|
| **I. Foundations of Galois Obstruction Theory** | Finite separability, canonical decomposition, residual geometry, obstruction and rigidity |
| **II. Monodromy, Ramification, and Boundary Geometry** | Inertia, normalization, wild ramification and extension |
| **III. Galois Decomposition and Simple Constituents** | Subgroup geometry, CFSG, towers and reconstruction |
| **IV. Sheaf and Cohomological Realizations** | Descent, Galois cohomology, harmonic decomposition |
| **V. Characteristic Classes and Universal Realization** | Chow theory, correspondences, characteristic classes and comparison |
| **VI. Galois Rigidity and the Inverse Problem** | Hurwitz geometry, realization, reconstruction |
| **Applications** | Jacobian, Hodge, arithmetic and real fixed-locus geometry |
| **Future research** | Mathematical physics and particle realization |

The foundational manuscript should be independently valuable and relatively concise. The applications can initially appear as short specialization sections and subsequently develop into their own papers.

A public research site could eventually provide expandable proof spines, semantic parity tables, theorem dependencies, formalization status, and open problems for contributors.

---

# Initial research milestones

| Phase | Objective | Deliverable | Foundational manuscript |
|---|---|---|---|
| 1 | Extract existing foundations | Standalone compiling Lean repository | [Build provenance](BUILD-PROVENANCE.md) |
| 2 | Establish canonical decomposition | Diagonal–residual decomposition and orthogonal projectors | [§1](manuscript/01-intrinsic-decomposition/section.tex) |
| 3 | Develop normalized models | Generic-to-global geometric comparison | [§3](manuscript/03-ramification-and-inertia/section.tex) |
| 4 | Construct the splitting obstruction | Explicit obstruction with a proved vanishing criterion | [§2](manuscript/02-projector-extension/section.tex) |
| 5 | Establish ramification comparisons | Relationship between inertia, boundary and decomposition | [§3](manuscript/03-ramification-and-inertia/section.tex) |
| 6 | Construct sheaf realizations | Monodromy and local–global compatibility | [§4, sheaves and representations](manuscript/04-realization-comparisons/section.tex) |
| 7 | Establish cohomological comparisons | Geometrically induced obstruction classes | [§4, cohomology](manuscript/04-realization-comparisons/section.tex) |
| 8 | Develop Chow and characteristic realizations | Compatible geometric invariants | [§4, Chow and characteristic classes](manuscript/04-realization-comparisons/section.tex) |
| 9 | Prove rigidity results | Detection, extension and reconstruction theorems | [§5](manuscript/05-rigidity-and-scope/section.tex) |
| 10 | Investigate universality | Common realization object and universal property | Research program |
| 11 | Open research contributions | Documented independent problems and proof dependencies | Research program |

The splitting obstruction and its characteristic-two example are proved in Lean and developed in the manuscript. At height one the obstruction is compared with relative inertia. The clopen sheaf and constant-coefficient representation squares are formalized for the finite separable collision. In every degree the finite-pushforward comparison and the natural comparison with continuous Galois cohomology intertwine the diagonal projectors. [Semantic parity](SEMANTIC-PARITY.md), [manuscript](manuscript/main.tex).

---

# Proposed research program statement

Galois Obstruction Theory is a proposed research program in the geometry, decomposition, and rigidity of finite separable field extensions.

Beginning with the canonical Galois sheet geometry and the decomposition of collision algebras into diagonal and residual constituents, the program investigates the behavior of these decompositions across geometric realizations. Monodromy, ramification, inertia, and boundary geometry provide the principal structural machinery.

The residual constituent is distinguished from the obstruction to its complementary realization. The central objective is to characterize the geometric obstructions governing the extension, descent, and rigidity of intrinsic decompositions, and to investigate their compatible sheaf-theoretic, intersection-theoretic, characteristic-class, cohomological, and harmonic realizations.

The program further investigates decomposition through finite simple constituents, reconstruction from monodromy and ramification data, and the possibility of a universal realization of obstruction geometry.

Its geometric specializations include affine diagonal rigidity, smooth projective correspondence geometry, arithmetic descent, inverse Galois theory, and real fixed-locus rigidity.

The organizing principle is that geometry generates realization, decomposition is intrinsic, and obstruction theory characterizes the conditions under which that decomposition is preserved, extended, or reconstructed.
