# Supported Hodge diagonal

The Galois manuscript uses the supported degree-zero class of the diagonal of a finite separable field extension. Its square-zero model and collision specialization build in the main package. Run `lake build GaloisObstructionTheory.Hodge.Realization.Hodge.CollisionDegreeZero` from the repository root. [Affine evaluation](../../GaloisObstructionTheory/Hodge/Realization/Hodge/AffineDegreeZero.lean), [collision square and normalization](../../GaloisObstructionTheory/Hodge/Realization/Hodge/CollisionDegreeZero.lean).

## Proposed handoff to HodgeConjecture

**Status.** The verification request has been sent to HodgeConjecture. An upstream reply with checked declarations and a revision, or the first missing lemma, is pending.

For a formally unramified affine algebra $A/k$, evaluation at the universal point on the zero-tangent test identifies the additive group of degree-zero classes with $A$. For an omitted affine clopen represented by $q:A\to D$, evaluation of supported classes has image $\ker q$. On the diagonal in dimension zero the local symbol has scalar one. These statements concern the exterior-coefficient functor on square-zero tests.

HodgeConjecture already identifies degree-zero affine *de Rham* cohomology with closed functions and, in the formally unramified case, with $A$. Its `map_coe` describes pullback on coordinates. In the same checkout `SingularSupports.extension_forget` treats rational Betti coefficients. [Affine de Rham declarations at 1dd1b27](https://github.com/what-social-construct/HodgeConjecture/blob/1dd1b2790bd0530d1a32cab417674dc6551fa984/HodgeConjecture/Realization/DeRham/AffineDegreeZero.lean#L88-L131), [supported Betti declaration](https://github.com/what-social-construct/HodgeConjecture/blob/1dd1b2790bd0530d1a32cab417674dc6551fa984/HodgeConjecture/Realization/Betti/SingularSupports.lean#L88-L104).

The local exports `AffineDegreeZero.affineEquiv`, `affineEquiv_natural`, `supportedEquiv` and `supportedEquiv_val` compute the two groups and the square on the free finite-rank test model. Galois specializes them in `CollisionDegreeZero.forget_square_hom`, `existsUnique_normalized` and `diagonalClass_add_residualClass`. All these names are under `HodgeConjecture.HodgeDiagonal`.

The proposed Hodge export should apply the affine and supported comparisons to the pinned `New.Variety.HodgeH` functor. The handoff has three parts.

1. An additive equivalence `HodgeH (freeAb.obj (reprBy A)) 0 ≃+ A` given by evaluation, natural in $A$.
2. Its supported version for a represented clopen, with forgetting support corresponding to inclusion of the kernel of $q$.
3. A proof that the empty Grothendieck symbol on a diagonal chart evaluates to one. This identifies the local normalization of `New.Variety.exists_diagonal_class` in characteristic zero.

Provide the checked declaration names, the dependency revision and the commit containing the exports. Galois owns the residual quotient, the field-pair uniqueness argument, and the identification of the normalized class and its complement with $e_\Delta$ and $1-e_\Delta$. The generic comparison requires no field-pair or collision data.

## Direct upstream comparison

This separate package pins `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. Its Lean sources are **draft adapters pending an end-to-end build**. The upstream dependency rebuild was deferred. The following command runs that verification separately from the main library.

```sh
lake -d research/HodgeDiagonal build
```

The general adapters cover point evaluation, affine representability, restriction to the omitted open, and symbol normalization. The application constructs the zero-dimensional chart of the extension and compares functions by evaluating pairs of embeddings. [Evaluation](HodgeDiagonal/Evaluation.lean), [affine equivalence](HodgeDiagonal/AffineEvaluation.lean), [relative kernel](HodgeDiagonal/RelativeEvaluation.lean), [local symbol](HodgeDiagonal/NormalizedSymbol.lean), [collision application](HodgeDiagonal/Collision.lean).
