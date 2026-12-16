# What twelve readings can recover

[Results](#what-lean-proves) · [The gap](#what-the-physical-problem-still-needs) · [Proof](#how-the-check-works) · [Reproduction](#check-in-lean)

Suppose a record lists seven close passes. Each time two bodies pass each other, we record **when** they came closest and **how far apart** they were. Now erase one entire pass. Can the other six tell us how the bodies started?

For the [stored quadratic model](../ThreeBody/ReadingProducts.lean#L47), the answer is yes, within a small region around the example. Lean checked **all 91 ways of keeping 12 of the 14 readings**. The hard question for the actual bodies is whether the model tracks changes in their motion accurately enough throughout that region.

## What Lean proves

The twelve inputs are changes in three position components, six velocity components and three masses. The [coordinate choices](Measurements.md#checking-the-numerical-bounds) fix the remaining inputs. The fourteen outputs are seven alternating pairs of times and distances. We know which bodies are involved and the order of the encounters.

For every fixed choice of twelve readings, the [inverse estimate](../ThreeBody/ReadingForward.lean#L47) says that two inputs in the box can differ by at most $`L`$ times the largest difference in those readings. Distances in the input box also use the largest absolute coordinate. The bounds depend on the units used in this example.

| Maximum change per input | Readings kept | Upper bound $`L`$ |
| --- | --- | ---: |
| $`2^{-25}`$ | Any 12 | 71,000 |
| $`2^{-24}`$ | Any 12 | 200,000 |
| $`2^{-21}`$ | Times and distances of the first six passes | 1,743 |

* **Two readings missing.** If two states agree exactly on all twelve readings that remain, their distance is zero. This establishes uniqueness. An arbitrary report might fit no state.
* **One reading wrong, with its location unknown.** Two proposed explanations can blame different readings. They still have at least twelve good readings in common. If each good reading is accurate to $`\epsilon`$, those common readings differ by at most $`2\epsilon`$. In the smaller box the [distance between the two candidate states](../ThreeBody/ReadingPolynomial.lean#L49) is at most $`142{,}000\epsilon`$.
* **One pass missing.** For the box of radius $`2^{-25}`$ the [seven separate bounds](../ThreeBody/ReadingOmissions.lean#L34) are 1,351, 703, 1,142, 1,385, 5,610, 10,323 and 1,279, in order of the missing pass. [Omitting the last pass](../ThreeBody/ReadingOmissions.lean#L43) also works in the larger box of radius $`2^{-21}`$ with the different bound above.

These are upper bounds. They give no reason to expect the worst error on a particular observation.

## What the physical problem still needs

The [derivative hypothesis](../ThreeBody/ReadingTransfer.lean#L15) concerns how all fourteen outputs change as the inputs vary. The [transfer theorem](../ThreeBody/ReadingTransfer.lean#L52) builds the inverse certificates from that hypothesis and checked integer inequalities. Lean proves the hypothesis [for the stored polynomials](../ThreeBody/ReadingPolynomial.lean#L32) with any fixed ordering of the quadratic products and any fixed constant term.

To apply this to Newton’s equations, one must establish that the chosen coordinates describe the intended states, the same seven encounters define differentiable readings throughout the box and their derivatives satisfy the [stated error bounds](../ThreeBody/ReadingResidual.lean#L23). A bound on values alone would not bound the derivatives. The [separate forecast of the work needed for seven encounters](EncounterBudget.md) also has outstanding hypotheses.

The [one-parameter result](Secants.md) fixes all but one initial quantity. That theorem applies directly to the stated family of physical motions. Here we allow twelve quantities to change together.

## How the check works

### One table for both calculations

The [original coefficient file](data/response_cube.json) describes 22 starting quantities. Each of 14 rows contains 22 linear and 253 quadratic coefficients. The [Lean source](../ThreeBody/ReadingSource.lean) records the integers, scaled by $`2^{224}`$. The kernel checks two uses of the same 3,850 coefficients.

1. **Forward.** [Recompute all fourteen summaries](../ThreeBody/ReadingProjection.lean#L16) used by the [forward comparison](../ThreeBody/ReadingForward.lean#L38). If the supplied polynomial error bounds hold for a report, its seven times are more than 0.75 units apart, all seven distances lie strictly between 0 and 0.6 and the fifth pass is the closest. This statement alone does not exclude unrecorded passes.
2. **Inverse.** [Retain the twelve coordinates](../ThreeBody/ReadingInput.lean) and their 78 quadratic products. Lean [checks the resulting five lists](../ThreeBody/ReadingProjection.lean#L28) against the coefficients and error data used for every inverse test.

Python compares the JSON file to the Lean data. The Lean proofs start with the integer lists in the source. The JSON parser and the origin of the physical error estimates are outside that proof.

### Why the rounded matrices are sufficient

For each selection, a program proposes twelve rows of weights. Each entry is an integer divided by $`2^{128}`$. Both omitted readings have zero weight. Lean [checks each proposed matrix](../ThreeBody/ReadingCatalogue.lean#L26) by multiplication and integer inequalities. The matrix need not be an exact inverse.

Write $`F_J`$ for the twelve retained outputs, $`B`$ for the proposed matrix and $`x`$ for the input. The proof bounds the derivative of the error $`x-BF_J(x)`$ by a number $`q<1`$ throughout the box. It also verifies $`\lVert B\rVert\le(1-q)L`$. Integrating the derivative bound along the segment between two inputs gives

```math
(1-q)\lVert x-z\rVert
\le \lVert B\rVert\,\lVert F_J(x)-F_J(z)\rVert .
```

Dividing by the positive factor on the left gives the inverse estimate. The [row calculation](Measurements.md#what-the-script-calculates) explains the error terms. Lean uses [integer inequalities](../ThreeBody/ReadingWeights.lean) after clearing the denominators. The separate Python check rounds one positive contribution upward. Its decimal diagnostics need not equal the constants chosen internally by Lean.

## Check in Lean

Use the [pinned toolchain](Verification.md). From the repository root, run

```sh
lake build ThreeBody.ReadingForward
lake env leanchecker --fresh ThreeBody.ReadingForward
```

Save the following in `Review.lean` and run `lake env lean Review.lean`. The final examples check that the selected matrix passes, then fails when we change the omitted pair, erase the linear part or claim an unrealistically small bound.

```lean
import ThreeBody.ReadingForward
open ThreeBody.Recovery ThreeBody.Recovery.Stored

#print Model
#print Tangent
#print response
#print Fits
#check summaries
#check reduced
#check checked
#check all_small
#check all_large
#check pass_bound
#check six_bound
#check robust
#check inverse_from_source
#check one_bad
#check forward

#print axioms inverse_from_source
#print axioms one_bad
#print axioms forward
#print axioms robust
#print axioms pass_bound
#print axioms six_bound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
example : test readings 0 1 (2^25) 71000 (deck0 1) = true := by decide +kernel

-- The same matrix must fail when a different reading is missing.
example : test readings 0 2 (2^25) 71000 (deck0 1) = false := by decide +kernel

-- It also fails with the right omissions and a zero linear part.
example : test { readings with linear := List.replicate 12 (List.replicate 14 0) }
    0 1 (2^25) 71000 (deck0 1) = false := by decide +kernel

-- A claimed bound of 1 is too small for this matrix.
example : test readings 0 1 (2^25) 1 (deck0 1) = false := by decide +kernel
```

The [audit](AuditReadingTable.md) lists all 81 named steps. Use Python 3.12 to regenerate and compare the Lean data and run the separate rational calculation. Neither command needs external packages.

```sh
python3 -B checks/research/encounter_witnesses.py
python3 -B docs/data/check_readings.py
```

The [generator](../checks/research/encounter_witnesses.py) checks the supplied coefficient file against a fixed digest and uses rational elimination to propose the matrix entries. [The independent arithmetic check](data/check_readings.py) shares that input and the inversion routine. Lean verifies the proposed entries without relying on either Python computation.
