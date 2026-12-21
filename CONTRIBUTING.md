# Contributing

The starting datum is a finite separable extension $L/K$. The diagonal and residual are the distinguished and complementary constituents of its canonical collision decomposition. Reserve **obstruction** for a defect of a specified property, such as failure of a generic projector to extend to a chosen model. Use **algebraic orthogonality** for the complementary idempotents and state the inner product hypotheses when making a metric comparison. Preserve inherited Lean names such as `obstructionIdeal` during extraction and record their mathematical role in the semantic parity ledger.

## Extracting existing mathematics

1. Select dimension independent constructions and the local imports needed to build them. Check each theorem's actual hypotheses, including characteristic, finiteness, and geometric assumptions.
2. Copy the files from a named commit into this workspace. Treat the Jacobian, Hodge, and `homotopical-encrypt` repositories as read-only sources. Keep declaration names, proof bodies, attribution, and license notices with the copies. Redirect imports to the copied modules.
3. Compare the copies with the pinned source and record any compatibility edits in [BUILD-PROVENANCE.md](BUILD-PROVENANCE.md). Include the source repository, commit, original path, destination, and the reason for each change beyond relocation. Establish standalone build parity before generalizing statements or reorganizing the extracted modules.

## Building and recording proof status

Run these commands from the root of this repository. `lean-toolchain`, `lakefile.lean`, and `lake-manifest.json` pin Lean and its dependencies. The cache step downloads prebuilt Mathlib artifacts.

```sh
lake exe cache get
lake build
```

Update [SEMANTIC-PARITY.md](SEMANTIC-PARITY.md) when a contribution introduces a realization or changes a comparison. Group rows by the originating object and list the realization in the first column. Record the manuscript notation, semantic role, Lean declaration or owner, and hypotheses. Track formalization and comparison status independently.

When revising the [collision diagram](manuscript/01-intrinsic-decomposition/section.tex) or the [realization guide and its comparisons](manuscript/04-realization-comparisons/section.tex), update the corresponding semantic parity rows in the same change. Keep Table 1 as a guide to the diagonal, with links to the section and equation for each realization. Define each splitting alongside its comparison map and hypotheses.

- **Formalization** identifies local Lean proofs, imported Lean theorems, explicit hypotheses, cited mathematical results, and open obligations.
- **Comparison** records the exact map, equivalence, or implication proved between realizations. Record any additional assumptions and mark a comparison open when its proof is pending.

Use [PROOF-SPINE.md](PROOF-SPINE.md) to record which hypotheses and intermediate results a proof requires. Use [RESEARCH-PROGRAM.md](RESEARCH-PROGRAM.md) for the mathematical scope and milestones.

## Placing new work

The current copies retain source-based module paths. Place new shared Lean results under the relevant mathematical area in `GaloisObstructionTheory/`, with comparison theorems in `Comparison/` as that layout develops. Develop exploratory material under `research/`, using the relevant area such as `SimpleFactors/`, `WildRamification/`, `CharacteristicTwo/`, `UniversalRealization/`, or `OpenProblems/`. Keep manuscript sources under `manuscript/`.
