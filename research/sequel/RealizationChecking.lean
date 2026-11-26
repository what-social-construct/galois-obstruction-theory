/-!
# Checking realization squares

A comparison square specifies typed maps and a proof of commutativity. The
proposed Lean checker verifies these proofs and composes them along specified
finite paths. A comparison on free vector spaces extends the map on basis
vectors. Descent through a linear quotient requires preservation of its
defining relations.

For a family of Boolean evaluations `E : C × X → 𝔽₂` and a target
`t : X → 𝔽₂`, the comparison is the equalizer of `E` and `t ∘ Prod.snd`.
Tagging the two copies of `C × X` gives the cross collision of their graphs
over the same candidate and input. In the pointwise function algebra,
`h(c,x) = E(c,x) + t(x)` and `1 + h` select disagreement and agreement.
A row represents `t` exactly when it is contained in the agreement locus.

When `C = X`, the diagonal target `d(x) = 1 + E(x,x)` has a disagreement
at `(c,c)` for each row `c`. This is the Boolean diagonal argument in the
agreement construction. A resource-bounded version requires a specified
candidate class and a proof that the evaluator and target satisfy its
resource conditions.
-/
