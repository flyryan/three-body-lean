# Verifying the distance theorem

[Paper](Prescribed.pdf) · [Lean source](Separated.lean) · [Axiom check](Readback2.lean) · [File digests](SHA256SUMS)

## Reproduce the proof

Use Lean 4.36.0 with the compiled dependencies of Mathlib 4.36.0. The [pinned project manifest](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/lake-manifest.json) fixes Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From the folder containing the two Lean files, with Lean and `leanchecker` on the executable search path and the compiled dependencies on `LEAN_PATH`, run the following in a fresh shell.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean -j1 -DwarningAsError=true -o Separated.olean Separated.lean
lean -j1 -DwarningAsError=true Readback2.lean
leanchecker --verbose --fresh Separated
```

The proof imports 34 Mathlib modules and no project module. It is a self-contained alternative with names shared by the main library. Compile it separately. Loading both versions into one Lean environment would redeclare names.

The independent check used a clean build of the proof file on Linux, followed by an audit of all 1,721 declarations, including 1,122 theorem constants. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The source and compiled objects had identical hashes before and after the fresh kernel replay. The list of 60 selected statements includes seven with the [classification premise](Separated.lean#L8362) for the eventual behaviour of a motion. None is used to prove the distance theorem. The reader check tests both the permitted axioms and the presence or absence of the two specified propositions in the types of those 60 statements.

## Match the paper to Lean

* The [order function](Separated.lean#L4752) takes the [three radial products](Separated.lean#L4522). The [measurement formula](Separated.lean#L4765) recovers each product from a length and its derivative. [Feasibility](Separated.lean#L4528) is equivalent to [realizability](Separated.lean#L5616).
* The [observations](Separated.lean#L3026) use actual distances. [History](Separated.lean#L3021) includes equality of the maximal domains. [Sufficiency](Separated.lean#L4818) allows different positions and velocities in the second motion.
* [The lower bound](Separated.lean#L5573) fixes the positions and the rates in both motions. Its final two clauses give agreement through order $`k-1`$ and distinct histories. Sufficiency then forces disagreement at order $`k`$. [Minimality](Separated.lean#L5625) uses the same quantifiers as [the test](Separated.lean#L4858).

## Counting proof lines

The [comparison data](Counts.json) concern two proofs of the same conclusions. The earlier proof invoked [general spatial existence](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/Spatial.lean#L35) for three constructions. The present proof constructs complete motions explicitly.

| Common conclusions | Via existence | Direct |
| --- | ---: | ---: |
| Nine results for prescribed rates | 5,023 | 1,774 |
| All 52 without final classification | 7,984 | 4,600 |
| All 59 with the cost of classification included | 15,604 | 15,599 |

For each row, take the union of named proofs on which the selected conclusions depend. Count nonblank lines of the proof bodies, omitting comments, theorem headers, definitions and imported Mathlib. Add the analogous union for any cited project premises. The groups overlap. The counts are neither the number of lines in the file nor a prediction of compilation speed.

For the first row the earlier proof has 1,187 local lines and 3,836 in the supporting project proofs. These sets are counted separately. Subtracting even the 59 project lines whose theorem names recur locally leaves a reduction of 3,190 lines. Across all 59 conclusions most of the same existence argument already enters through classification. The new proof bodies are five lines shorter in total and 1,949 bytes longer.

## Rebuild the paper

[Prescribed.tex](Prescribed.tex) uses standard TeX packages and no external figures. Two builds with Tectonic 0.16.9 gave identical PDFs.

```sh
SOURCE_DATE_EPOCH=1797811200 TZ=UTC tectonic Prescribed.tex
```
