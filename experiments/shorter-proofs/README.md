# Shorter proofs and unfinished comparisons

[Experimental catalogue](../README.md) · [Reviewed prescribed-rate paper](../../papers/prescribed/README.md) · [23 unapplied changes](Patches.md) · [Other source variants](../archive/README.md)

Each directory is an independent comparison. Some files define the same constants with different assumptions. Use separate output directories. The main library and the [simplified mathematical guide](../../guide/START-HERE.md) use the existing public proofs.

## Final motion

**Partial.** Does equality of inertia force the same final motion without first classifying all possible solutions? The [proposed argument](Fate/Argument.md) would compare two paths once a pattern is known on one side. It would need to track a bounded pair, the case of a single sublinear distance and the mass of a spectator before drawing a labelled conclusion.

[LeanWork](Fate/LeanWork.lean) is the last assembled input, through `Tail.Run.diameter_bound`. It passed one ordinary Lean check with warnings as errors in 4.74 seconds with 16 standard-axiom reports. It imports the earlier `Triples` below. No independent replay of this extension has run.

The [parts](Fate/parts) from `Tails` through `Span` are included for editing. [Choice](Fate/parts/Choice.lean) attempts to keep the label of the short pair fixed and **has never been compiled**. [Metric](Fate/parts/Metric.lean) belongs to a different comparison. Neither is part of `LeanWork`. The [separate Fate patch](patches/Fate.patch) concerns equality of the full distance records. Its stronger input does not answer the inertia question.

## Triples

**Replayed separately, with explicit conditions.** [Argument](Clock/Triples.md) · [Source](Clock/Triples.lean) · [59 selected statements](Clock/Triples-frozen.json) · [Proof costs](Clock/Triples-costs.json)

The Mathlib-only comparison covers first alignment, distance histories and inertia through binary contacts. A separate build and scan found 1,626 declarations, including 1,049 theorems, with only the three standard axioms. A fresh replay took 222.51 seconds. Of 59 selected statements, 49 use neither extra premise, three assume `Sides.Existence` and seven assume `Inertia.Classifies`. The [later Separated proof](../../papers/prescribed/Separated.lean) supplies complete separated rivals in place of the existence assumption. Its paper omits the seven conditional consequences.

To inspect the last Fate fragment use Bash in the repository root with the pinned Lean and Mathlib dependencies on hand. Use a fresh output directory so that identically named alternatives cannot shadow one another.

```bash
export SRC="$PWD/experiments/shorter-proofs"
export DEST="$(mktemp -d)"
lake env bash -eu -c '
  export LEAN_PATH="$DEST:$LEAN_PATH" LEAN_NUM_THREADS=1
  lean -j1 -DwarningAsError=true -R "$SRC/Clock" \
    -o "$DEST/Triples.olean" "$SRC/Clock/Triples.lean"
  lean -j1 -DwarningAsError=true -R "$SRC/Fate" "$SRC/Fate/LeanWork.lean"
'
```

## Other comparisons

| Source | What was checked | Limit |
| --- | --- | --- |
| [FirstMiddle](FirstMiddle/Longest.lean) | Ten standalone modules. 424 statement types and 109 definition bodies matched. Fresh replay passed in 222.77 s. | Earlier proof of four first-alignment statements. No replacement of the public dependency tree. |
| [Alignment](Alignment/Longest.lean), [determinant argument](Alignment/SideOrder.md) and [SideOrder](SideOrder) | Ordinary determinant proof comparison, including an intermediate-side mass condition. | The standalone replay stopped at a resource limit. Use the separate Triples record for its own input only. |
| [SideLaw](SideLaw/Distance.lean) · [argument](SideLaw/Argument.md) | Ordinary checks against spatial imports for the five-derivative test and comparison with maximal motions. | Relies on existing library dependencies. No separate fresh verdict here. |
| [Companion](Companion/Companion.lean) · [reflection](Companion/Reflection.md) | A Mathlib-only reflection argument checked for 14 distance results. | The coordinate sharpness example assumes existence of the maximal paths. |
| [Orders](Orders) | Ordinary checks for the [first derivative comparison](Orders/FirstRates.lean) and [maximal paths](Orders/GivenRates.lean), plus [arithmetic controls](Orders/direct.py). | The second file imports the public spatial library. The definitive standalone version is Separated. |
| [Clock comparisons](Clock) and [Rivals fragments](Rivals) | [Observations](Clock/Observations.lean), [Dates](Clock/Dates.lean) ([argument](Clock/Dates.md)) and [Transfer](Clock/Transfer.lean) underwent ordinary comparisons. | Treat the other intermediate files as drafts. Final-motion consequences in Transfer assume the classification implication. |
| [Two-vector series](Vector) and [row generator](Rows) | Ordinary checks of the Gram comparison. The generator reconstructs 25 original modules with 291 named results. Run `python3 -B check.py` inside Rows. | Reconstruction alone gives no new kernel proof or timing improvement. |
| [Ledger](Ledger/Seventh.lean) | Interpreted computation reproduced 95,927 terms. A separate rational check recomputed the products. | Proving the Boolean test in the kernel remains open. |
| [Witness](Witness), [Factor](Factor), [Cyclic](Cyclic) and [Boundary](Boundary) | Individual constructions for the corresponding [library proposals](Patches.md). | Draft components. See the specific limits of each patch, especially the two incomplete full elaborations of Witness. |

The [patch comparison](Patches.md) lists the hypotheses affected by the proposals and the checks still required. Counts of proof lines compare the stated dependency sets. They are sensitive to the chosen endpoint and to shared dependencies.
