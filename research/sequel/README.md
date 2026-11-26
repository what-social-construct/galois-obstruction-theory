# Gödel squares and realization checking

The link to the foundational paper is the pullback along a diagonal. It gives both the collision relation of a map and the agreement locus of two maps with the same target. [Collision and agreement in manuscript §1](../../manuscript/01-intrinsic-decomposition/section.tex), [Lean agreement construction](../../GaloisObstructionTheory/Hodge/Collision/Agreement.lean).

## Descent through a collision relation

Let $q:A\twoheadrightarrow Q$ be a surjection of sets, let $r:B\to R$, and let $D:A\to B$. There is a unique $\bar D:Q\to R$ satisfying $\bar D\circ q=r\circ D$ exactly when

$$
q(a)=q(a')\quad\Longrightarrow\quad r(D(a))=r(D(a')).
$$

This says that $r\circ D$ equalizes the two projections of $A\times_Q A$. The factorization is given by $\bar D(q(a))=r(D(a))$. A commuting square then sends $(a,a')$ to $(D(a),D(a'))$ in $B\times_R B$. It carries off-diagonal pairs to off-diagonal pairs exactly when $D$ is injective on each fiber of $q$.

When a realization $E$ has a left inverse, its collision relation is the diagonal. The affine polynomial criterion makes this statement on coordinate rings as $I_R=I_\Delta$. [Manuscript §5](../../manuscript/05-rigidity-and-scope/section.tex).

For a finite separable $L/K$, the corresponding projections are those of $\operatorname{Spec}(L\otimes_K L)$. On affine coordinate rings the equalizer is $K=\{x\in L:x\otimes 1=1\otimes x\}$, identifying $K$ with its image. Applying a $K$-linear functional $\lambda:L\to K$ with $\lambda(1)=1$ to the first tensor factor gives $x=\lambda(x)\cdot 1$. A map from $\operatorname{Spec} L$ to an affine scheme therefore descends to $\operatorname{Spec} K$ exactly when its two composites with the projections agree. [Stacks 023Q on descent of maps to schemes](https://stacks.math.columbia.edu/tag/023Q).

## Self-substitution and the agreement locus

Fix a Gödel numbering with injective restrictions $g_1$ on formulas with at most one distinguished free variable and $g_0$ on sentences. Self-substitution $\delta_g$ and its numerical operation $d_g$ satisfy $d_g\circ g_1=g_0\circ\delta_g$ by equality of codes. Descent of self-substitution through a coarser quotient requires preservation of the pairs that quotient identifies.

Let $H_T$ be the sentences modulo $T$-provable equivalence, with quotient map $q_T$, and for a unary formula $\theta$ put $h_\theta(n)=[\theta(\bar n)]_T$. The fixed-point witnesses for $\theta$ form the agreement locus

$$
\operatorname{Eq}(q_T,h_\theta\circ g_0)
=\left\{G\in\mathrm{Sent}:q_T(G)=h_\theta(g_0(G))\right\}.
$$

The diagonal lemma gives a point of this pullback under the arithmetic and coding hypotheses below. [Grabmayr, Lemma 4.12](https://edoc.hu-berlin.de/server/api/core/bitstreams/3bd910b5-63e7-4af5-b820-57bf079a3f2a/content).

## Collisions in a chosen semantics

For a family $\mathcal M$ of models of $T$, soundness gives a surjection $c:H_T\to Q_{\mathcal M}$ onto sentence classes modulo equivalence in every chosen model. The collision relation is $H_T\times_{Q_{\mathcal M}}H_T$. In the Boolean-ring structure on $H_T$, a pair $(a,b)$ lies in this relation exactly when $a+b\in\ker c$. For a sound, computably axiomatized extension of Peano arithmetic, a true $T$-unprovable Gödel sentence gives the off-diagonal pair $([G]_T,[\top]_T)$ for $\mathcal M=\{\mathbb N\}$. For the family of all models of $T$, completeness makes $c$ injective. [Goldfarb, *Notes on Metamathematics*](https://people.math.harvard.edu/~wboney/spring19/Goldfarb_NotesonMetamath.pdf).

A statement-preserving proof translation between proof systems $f_i:P_i\to\mathrm{TAUT}$ is a section of $P_1\times_{\mathrm{TAUT}}P_2\to P_1$. The section sends $p$ to $(p,\tau(p))$. Polynomial-time translation adds a resource condition on $\tau$. [Cook and Reckhow, *The Relative Efficiency of Propositional Proof Systems*](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf).

## Semantic parity

Write $C_1$ and $C_0$ for the images of $g_1$ and $g_0$. Assume primitive recursive numeral substitution on valid formula codes, with $\operatorname{sub}_g:C_1\times\mathbb N\to C_0$ satisfying $\operatorname{sub}_g(g_1(\varphi),n)=g_0(\varphi(\bar n))$. The fixed-point entry takes $T=\mathrm{PA}$.

| Realization | Notation | Semantic role | Lean declaration / owner | Status / guardrail |
| --- | --- | --- | --- | --- |
| Gödel coding | $d_g\circ g_1=g_0\circ\delta_g$ | The map $\delta_g(\varphi)=\varphi(\overline{g_1(\varphi)})$ performs self-substitution on syntax. Its tracking map on codes is $d_g(n)=\operatorname{sub}_g(n,n)$ for $n\in C_1$. Both routes give the same sentence code. | [Grabmayr, coding diagrams](https://arxiv.org/pdf/1803.08392#page=7), [Mathlib's `Finsupp.lmapDomain`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/Defs.lean#L148) for the linear extension | The code identity follows from the definition of $\operatorname{sub}_g$. The free vector realization sends $e_n$ to $e_{d_g(n)}$. The coding assumptions and the Lean formalization are tracked separately from the identity. |
| Diagonal lemma | $q_T(G)=h_\theta(g_0(G))$, $h_\theta(n)=[\theta(\bar n)]_T$ | A proof of $T\vdash G\leftrightarrow\theta(\overline{g_0(G)})$ identifies the two classes. The fixed point is a point $(G,g_0(G))$ of the intersection of the coding graph with $\mathrm{Sent}\times_{H_T}\mathbb N$. | [Grabmayr, Lemma 4.12](https://edoc.hu-berlin.de/server/api/core/bitstreams/3bd910b5-63e7-4af5-b820-57bf079a3f2a/content), [Lawvere, §3](https://www.its.caltech.edu/~matilde/LawvereDiagonalArgCartesianClosedCats.pdf) | The diagonal lemma supplies a sentence and a proof for each unary $\theta$. The code is attached to the chosen sentence; the endpoint equality is in $H_T$. A local Lean formalization would require a syntax and proof system for $T$. |

The fiber product is the preimage of the diagonal of $H_T$ under $q_T\times h_\theta$. Projection to the sentence coordinate identifies its intersection with the coding graph with the equalizer of $q_T$ and $h_\theta\circ g_0$, using $C_0\subseteq\mathbb N$.

For maps $E_i:C_i\to V_i$ into $k$-vector spaces, the code operation descends to a map of the underlying images exactly when $E_1(n)=E_1(m)$ implies $E_0(d_g(n))=E_0(d_g(m))$. To descend linearly, let $\widetilde E_i:k^{(C_i)}\to V_i$ extend $E_i$ and set $D_g(e_n)=e_{d_g(n)}$. A linear map on the spanned images exists exactly when $\ker\widetilde E_1\subseteq\ker(\widetilde E_0\circ D_g)$.

## Sources

| Realization | Mathematical reference | Formal source | Construction | Intended use | Status |
| --- | --- | --- | --- | --- | --- |
| Arithmetized syntax and tracking maps | Balthasar Grabmayr, [*On the Invariance of Gödel’s Second Theorem with regard to Numberings*, coding diagram](https://arxiv.org/pdf/1803.08392#page=7), *Review of Symbolic Logic* **14** (2021), 51–84. | [Mathlib's `Finsupp.lmapDomain`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/Defs.lean#L148), [`CommSq.horiz_comp` and `CommSq.vert_comp`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/CommSq.lean#L103). | With $g$ fixed, the numerical substitution operation tracks syntactic substitution. The free vector space on codes carries the induced linear map. | Compare syntax, codes, and vectors and paste the commutativity proofs along a supplied finite path. | **Reference** for the tracking construction. The specific [coding square](#semantic-parity) has a set-level equation. The Lean formalization is a sequel target. |
| Provable equivalence and the diagonal lemma | Grabmayr, [Lemma 4.12](https://edoc.hu-berlin.de/server/api/core/bitstreams/3bd910b5-63e7-4af5-b820-57bf079a3f2a/content). F. William Lawvere, [*Diagonal Arguments and Cartesian Closed Categories*, §3](https://www.its.caltech.edu/~matilde/LawvereDiagonalArgCartesianClosedCats.pdf). | — | The diagonal lemma constructs $G$ with $T\vdash G\leftrightarrow\theta(\overline{g(G)})$. Lawvere describes substitution and truth in the Lindenbaum category. | Express the fixed-point witness as a point lying in both the coding graph and the fiber product over provable-equivalence classes. | **Reference** for the diagonal lemma and the categorical account. The [fiber-product formulation](#semantic-parity) is a sequel comparison. |
