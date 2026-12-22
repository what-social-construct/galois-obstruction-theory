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

When revising the [collision diagram](manuscript/01-intrinsic-decomposition/section.tex) or the [realization guide and its comparisons](manuscript/04-realization-comparisons/section.tex), update the corresponding semantic parity rows in the same change.

### Adding a realization

1. Start a numbered `realization` with a title and a `real:` label. Introduce the source, target, comparison, projectors and hypotheses locally.
2. Give the square in a `diagramreading` with a numbered equation and an `eq:` label. Use `\ProjectorSquare{source}{target}{comparison}{source projector}{target projector}`. Comparisons run horizontally and projectors vertically.
3. Use `\Constituents{diagonal}{residual}` to identify the two images and then the two kernels. Close the statement and follow it with the proof. Keep auxiliary naturality or support diagrams in the argument that needs them.
4. Add the matching title to Table 1 in reading order, with a short description of the diagonal and links to the statement and square. Run `python3 manuscript/check_realizations.py` from the repository root and rebuild the PDF.

### Recording evidence

Update the [numbered results index](SEMANTIC-PARITY.md#numbered-results) alongside the detailed rows. Keep the realizations in Table 1 order and the theorems and propositions in manuscript order. After compiling, run `python3 manuscript/check_realizations.py --aux .lake/manuscript/main.aux` to check titles, numbers and proof placement. Review the scope of the cited results and Lean declarations separately.

- **Formalization** identifies local Lean proofs, imported Lean theorems, explicit hypotheses, cited mathematical results, and open obligations.
- **Comparison** records the exact map, equivalence, or implication proved between realizations. Record any additional assumptions and mark a comparison open when its proof is pending.

Use [PROOF-SPINE.md](PROOF-SPINE.md) to record which hypotheses and intermediate results a proof requires. Use [RESEARCH-PROGRAM.md](RESEARCH-PROGRAM.md) for the mathematical scope and milestones.

## Placing new work

The current copies retain source-based module paths. Place new shared Lean results under the relevant mathematical area in `GaloisObstructionTheory/`, with comparison theorems in `Comparison/` as that layout develops. Develop exploratory material under `research/`, using the relevant area such as `SimpleFactors/`, `WildRamification/`, `CharacteristicTwo/`, `UniversalRealization/`, or `OpenProblems/`. Keep manuscript sources under `manuscript/`.
