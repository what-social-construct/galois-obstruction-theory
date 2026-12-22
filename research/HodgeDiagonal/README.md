# Supported Hodge diagonal

The Galois manuscript uses the supported degree-zero class of the diagonal of a finite separable field extension. Its square-zero model and collision specialization build in the main package. Run `lake build GaloisObstructionTheory.Hodge.Realization.Hodge.CollisionDegreeZero` from the repository root. [Affine evaluation](../../GaloisObstructionTheory/Hodge/Realization/Hodge/AffineDegreeZero.lean), [collision square and normalization](../../GaloisObstructionTheory/Hodge/Realization/Hodge/CollisionDegreeZero.lean).

## Verified generic exports

HodgeConjecture completed the three requested comparisons for the upstream Ext functor `New.Variety.HodgeH`. Its [build record](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/BUILD_RECORD.md) and [verification report](https://github.com/what-social-construct/HodgeConjecture/blob/72773bc9f7443e36602e85ec9643975fc927e22c/research/HodgeHAdapters/verification-report.json) cover [the independent package at 83cc782](https://github.com/what-social-construct/HodgeConjecture/tree/83cc782df431af0b0e2ea95c817d3076ebfc7ae0/research/HodgeHAdapters). Its namespace is `HodgeConjecture.HodgeAdapters`. The main Galois library uses `HodgeConjecture.HodgeDiagonal`.

| Result | Checked exports | Hypotheses |
| --- | --- | --- |
| Affine evaluation | `affineHodgeZeroEquiv`, `evaluate_affine`, `affineHodgeZeroEquiv_natural` | Formally unramified algebras over a field. The equivalence is additive. |
| Forgetting support | `representedRelativeHodgeZeroEquivKer`, `representedRelativeHodgeZeroEquivKer_val` | A represented omitted subfunctor and a compatible representation square for the map of formally unramified algebras. |
| Normalization | `evaluateRelative_symbolClass_zero`, `evaluateRelative_diagonal_eq_one` | The empty symbol evaluates to one over any field. The diagonal theorem uses characteristic zero and supplied chart data. |

## Collision specialization in Galois

The next step is to reuse these exports in this companion. The following dependency is planned for the companion alone. The current [manifest](lake-manifest.json) still uses the original GRH sources directly.

```toml
[[require]]
name = "hodge-h-adapters"
git = "https://github.com/what-social-construct/HodgeConjecture.git"
rev = "83cc782df431af0b0e2ea95c817d3076ebfc7ae0"
subDir = "research/HodgeHAdapters"
```

1. Import `HodgeHAdapters` and replace the duplicate generic arguments behind [absolute evaluation](HodgeDiagonal/CollisionEquivalence.lean) and [supported evaluation](HodgeDiagonal/SupportedEquivalence.lean). Verify the representation of the complement using `residualPointsIso_inclusion`. Surjectivity of the quotient alone does not give this identification.
2. Check [the field atlas](HodgeDiagonal/FieldAtlas.lean) and [the collision application](HodgeDiagonal/Collision.lean). Use the normalized value on equal pairs and support on unequal pairs to recover $e_\Delta$ by injectivity of sheet evaluation. Subtract from the unit for the residual class.
3. Run the build below and audit `collisionAbsoluteHodgeZeroEquiv`, `collisionSupportedHodgeZeroEquiv`, `collision_forget_square`, `collisionSymbol_forget_eq_diagonalIdempotent` and `exists_collisionSymbol` with `#print axioms`. Record the dependency revisions, successful import and axiom lists, or the first unresolved declaration. This is the outstanding verification for §4.7.

## Direct upstream comparison

This separate package pins `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. Its Lean sources are **draft adapters pending an end-to-end build**. The upstream dependency rebuild was deferred. The following command runs that verification separately from the main library.

```sh
lake -d research/HodgeDiagonal build
```
