# Many forecast times from one calculation

[Project](../README.md) · [Position budget](Plan.md) · [Proof index](ProofIndex.md#38-many-times-from-one-calculation) · [All audited steps](AuditReuse.md) · [Check the numbers](../checks/README.md#reusing-the-series)

Imagine asking where the bodies will be at noon, a second before noon and a second after. A close encounter could happen between any two of those times. How much of the work for one answer can we use for the others?

**All the series coefficients can be reused.** Choose a time interval around the start and a position tolerance. For nonzero angular momentum, [Lean proves](../ThreeBody/SpaceSharedFast.lean#L62) that one finite table suffices for every time in the interval, including exact two-body collisions. Its size can be bounded from the starting data alone. The [executable version](../ThreeBody/SpaceSharedAll.lean#L50) takes rational inputs and answers rational time queries.

## Finding one instant

The table has a row for each [short series](Steps.md). Each series describes positions and a clock. The easy part is reading the series at a chosen value of its internal time. The hard part is finding which value corresponds to noon.

One could check all the possible intervals on a fine grid. Instead, the program [halves the search range](../ThreeBody/SpaceSharedCut.lean#L28) repeatedly. First it narrows the choice to two rows. Then it searches each row for two nearby grid points. This leaves [four candidate intervals](../ThreeBody/SpaceSharedFour.lean#L69), counting possible repeats at the edges.

The clock reading has an error bar. The [test](../ThreeBody/SpaceSharedSign.lean#L25) says “earlier” only when the entire error bar is on the earlier side in the chosen direction. An uncertain answer can go either way at the dividing point. [Keeping two neighbors](../ThreeBody/SpaceSharedCut.lean#L76) preserves the needed point in both cases. The [clock estimate](../ThreeBody/SpaceSharedWindow.lean#L33) guarantees enough separation elsewhere, even near a collision where the clock briefly stops advancing at its usual rate.

Finally, the program checks the endpoints and the position error. [Every accepted answer](../ThreeBody/SpaceSharedCartesian.lean#L62) is within tolerance, even when using a smaller table than the guaranteed size. An inconclusive search with that smaller table leaves the question open. The proof assumes the same input and plan for building and reading the table.

## Counting the work

Use the [step limit and precision](Plan.md) $`S,p`$ and the grid resolution $`n`$. Let $`N`$ be the number of vector terms in the longest series. Each vector has 26 entries.

* [One direction](../ThreeBody/SpaceSharedFour.lean#L85) uses $`(S+1)N`$ vector terms. Building two separate directions uses $`2(S+1)N`$.
* The [exhaustive upper bound](../ThreeBody/SpaceSharedCount.lean#L28) is larger by a factor of $`2(S+1)(n+1)`$. This compares two formulas for counting terms. It gives no measured speedup.
* Write $`d(k)=1+\lfloor\log_2 k\rfloor`$ for positive $`k`$, and $`d(0)=1`$. Each query costs [exactly](../ThreeBody/SpaceSharedQuery.lean#L37) $`d(S)+2d(n)`$ clock comparisons in the search, followed by up to four final checks. A single comparison can require evaluating a long polynomial.

Generating a coefficient takes many scalar operations. For a circuit with [496 product instructions and 313 sums or differences](../ThreeBody/SpaceArithCircuitPrice.lean#L54), [one pass through degree](../ThreeBody/SpaceArithCircuitPrice.lean#L60) $`m=N-1`$ costs

```math
496m(m+1) + 417m
```

scalar arithmetic operations in the coefficient recurrence. For instance, twenty tables of 91 terms cost [81,995,400 such operations](../ThreeBody/SpaceArithCircuitPrice.lean#L70) if each succeeds on its first pass. The calculation may need [retries at higher precision](../ThreeBody/SpaceSharedRetry.lean#L53). The count omits the work of reading the polynomials, rounding, moving data and carrying out each scalar operation on long integers.

## Running a smaller table

The [Lean program](../RunWindow.lean) takes the masses and initial motion, a tolerance and a list of times. It builds the table once, then reads it for each time. You choose the maximum number of half steps, the grid resolution and the precision. An output of `inconclusive` means these choices did not produce an answer for that time.

The two directions share [the first series](../ThreeBody/SpaceSharedJoint.lean#L46), for a total of $`(2S+1)N`$ stored vector terms. During bisection [a single polynomial](../ThreeBody/SpaceSharedClock.lean#L68) for the clock gives the same choice as reading the full 26 entries. The [arithmetic count](../ThreeBody/SpaceSharedFull.lean#L43) includes retries at higher precision. We still lack a practical bound on how many retries an arbitrary start will need.

The program spends half the position tolerance on the motion. It reserves the other half for [rounding the output](../ThreeBody/SpatialWindowOutput.lean#L40) to fractions whose denominators are powers of two. [Lean proves the final error bound](../ThreeBody/SpatialWindowShort.lean#L32) whenever a query succeeds. A [sufficient plan](../ThreeBody/SpatialWindowShort.lean#L54) for a full window with nonzero angular momentum uses half the requested tolerance in the budget. The counts below for the seven-pass window use the unrounded version.

We [ran two tests](../checks/README.md#many-times-in-one-run) with much smaller tables. These are short forecasts in physical time.

| Test | Times | Terms stored per table | Comparisons per time | Position tolerance |
| --- | ---: | ---: | ---: | ---: |
| [Four starting systems](Cartesian.md#what-we-ran), one table for each | 3 each | 188 | 235 | $`10^{-26}`$ |
| Seven-pass starting data with two steps each way | 7 | 755 | 184 | $`10^{-20}`$ |

In the second test the times were $`0,\pm10^{-8},\pm4\times10^{-8},\pm8\times10^{-8}`$. The two outermost queries used a new series on either side of the starting point. The other five used the central series. The five series took five precision attempts in total and 56,484,750 scalar operations in the recurrence.

All 57 position vectors passed an [independent check using Newton’s equations](Cartesian.md#how-we-checked-the-answers-independently). The checker rejected 171 separate changes to individual coordinates. The shorter test on four systems also ran with just three bits of precision. All twelve queries then returned `inconclusive`.

## The seven-pass input

For the [same starting positions and velocities](Seven.md), the [theorem in Lean](../ThreeBody/SpaceSharedFast.lean#L73) covers **every time from −12 to 12**. The tolerance is one millionth of a distance unit for each body.

| Quantity | Result |
| --- | ---: |
| Exhaustive upper bound on vector terms | $`4.43\times10^{14659}`$ |
| Vector terms for both directions separately | $`2.26\times10^{9361}`$ |
| Vector terms for one direction | $`1.13\times10^{9361}`$ |
| Comparisons to select two series | 15,551 |
| Further comparisons per selected series | 2,050 |
| Total comparisons per query | **19,651** |
| Candidate intervals left to check | **4** |

The [independent calculation](../checks/series/reuse.py) evaluates the formulas using two working precisions and rounds the large counts here to three significant figures. We have not built this table. Even the smaller bound is far too large for a practical forecast. It bounds work for positions at chosen times. Finding and counting every encounter in between is a [different problem](EncounterBudget.md).
