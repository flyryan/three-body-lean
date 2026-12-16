# How to classify 500,000 splits in at most 34 tests

[Try the search](#try-the-search) · [Why it works](#why-it-works) · [How many tests](#how-many-tests) · [Check the proof](#check-the-proof)

Suppose two bodies share a million units of mass. A third weighs 11,701,288 units. At a binary collision, how much do we need to measure to tell which motion took place? The answer depends on how we divide the million units. The [search](../MassGrid.lean) finds **all six splits that need two extra measurements** without being told where to look.

The measurement is the moment of inertia, a measure of how spread out the bodies are. We know their masses and the strength of gravity. We assume that two bodies collide while the third stays separate. We do not have to know which two collided. We want enough information to identify the whole motion, up to [a fixed change of frame and exchanges of equal masses](MassTest.md), in every case with those masses.

Order 16 uses 17 exact coefficients, starting with the value at the collision. Order 18 uses 19. The [coefficients](Twenty.md#how-much-do-we-have-to-measure) describe the record in powers of the cube root of time from the collision. The search classifies the masses. It assumes exact data and does not predict whether an arbitrary launch will collide.

The [exact point where the interval first appears](CriticalAlgebra.md) is irrational. Whole masses can get close to it, but can never equal it.

## Try the search

From the [built project](Verification.md), give the heavy mass first and the total mass of the two lighter bodies second. You can pass several pairs.

```sh
lake build ThreeBody.SpatialSplitSearchLimit
lake env lean --run MassGrid.lean 11701288 1000000 11701300 1000000 11701380 1000000
```

```text
heavy total first last count queries limit
11701288 1000000 486176 486181 6 34 34
11701300 1000000 486140 486217 78 34 34
11701380 1000000 486072 486285 214 34 34
```

In the first row the smaller body can weigh anything from 486,176 to 486,181 units, inclusive, for order 18 to be necessary. The other lighter body gets the balance. Every split outside this range requires order 16. A pair of dashes in the output means that no split requires 18. The [four-point proof](MillionSplits.md#why-four-checks-suffice) gives an independent way to check each reported interval once we know its endpoints.

**Input range.** The heavy mass $`a`$ can be an integer, a decimal or a fraction. The lighter total $`n`$ must be a whole number. In common mass units we require

```math
2\le n\le 10^{60},\qquad 1\le\frac{a}{n}\le\frac{1{,}100{,}000}{94{,}006}.
```

Each split gives masses $`a,j,n-j`$ with $`1\le j\le\lfloor n/2\rfloor`$. The result holds for every common choice of mass unit and every positive gravitational constant. For an individual triple outside this range, use the [fixed-mass calculator](MassTest.md#try-the-calculator).

## Why it works

The [critical split](CriticalMass.md) gives a reference point. At the first ratio where two extra measurements can be necessary, the smaller body has about 48.617872% of the lighter total. Above that ratio, within the input range, all the splits requiring 18 form a single interval containing the reference point. Below it the interval is empty.

An interval can fall between whole numbers. For example, hold the heavy-to-light ratio fixed at 11.70138. With 72 lighter units, only the split into 35 and 37 requires order 18. With 73 units no whole-number split does. Testing a single nearby point could miss an interval on the other side.

The [pivot](../ThreeBody/SpatialSplitSearchPivot.lean#L21) uses 60 proved decimal places of the reference fraction. Multiply the lower decimal bound by $`n`$, take the next larger integer and cap it at $`\lfloor n/2\rfloor`$. Call that integer $`p`$. Because $`n\le 10^{60}`$, the uncertainty in the reference point spans at most one grid spacing.

* Every index below $`p`$ lies [to the left](../ThreeBody/SpatialSplitSearchPivot.lean#L45) of the reference point. Every allowed index above it lies [to the right](../ThreeBody/SpatialSplitSearchPivot.lean#L52).
* Moving outward on either side, once order 16 suffices it [continues to suffice](../ThreeBody/SpatialSplitSearchProfile.lean#L27). A [binary search](../ThreeBody/SpatialSplitSearchBudget.lean#L39) finds the boundary by halving the search range at each step.
* The program tests $`p`$ separately. This handles a pivot on either side of the reference point, an exact hit and an empty interval. It then [combines the answers](../ThreeBody/SpatialSplitSearchFind.lean#L28).

## How many tests

One test asks whether a particular mass triple [requires order 18](../ThreeBody/SpatialSplitSearchQuery.lean#L20). For a million lighter units, the pivot is 486,179. The left search has 486,178 candidates and needs at most 19 tests. The right search has 13,821 candidates and needs at most 14. One more test at the pivot gives **34 in total**.

For any permitted total, let $`b(k)`$ count binary digits, with $`b(0)=0`$. Lean [bounds the number of tests](../ThreeBody/SpatialSplitSearchLimit.lean#L61) by

```math
1+b(p-1)+b(\lfloor n/2\rfloor-p).
```

The [simpler bound](../ThreeBody/SpatialSplitSearchTrace.lean#L19) is $`1+2\lfloor\log_2 n\rfloor`$. The program records the tested indices. Lean proves each one is valid and appears only once. The figure in the `queries` column is the length of this list. The `limit` column gives the sharper bound, which only needs the lighter total. These are counts of exact tests. The amount of arithmetic inside each test varies with the input. There is no elapsed-time guarantee.

## Check the proof

| Question | Lean statement |
| --- | --- |
| Does the interval give the right order for each physical split? | [`classify`](../ThreeBody/SpatialSplitSearchClassify.lean#L22) |
| Is the count exactly the size of the physical set? | [`exact_set`](../ThreeBody/SpatialSplitSearchExact.lean#L35) and [`exact_count`](../ThreeBody/SpatialSplitSearchExact.lean#L55) |
| Are all the test indices valid and distinct? | [`calls`](../ThreeBody/SpatialSplitSearchExact.lean#L60) |
| Does the search return 6, 78 and 214? | [`million_answers`](../ThreeBody/SpatialSplitSearchExamples.lean#L37) |
| Does 34 suffice for any heavy mass at this scale? | [`at_most_thirty_four`](../ThreeBody/SpatialSplitSearchLimit.lean#L85) |

The last bound applies to the query list itself. The physical interpretation needs the input range above. The proofs cover the mathematical function `solve`. Parsing, printing and executing the command use the Lean runtime.

To inspect the statements and their axioms, save the following as `Review.lean` and run `lake env lean Review.lean`. The [audit](AuditGridSearch.md) lists the supporting declarations.

```lean
import ThreeBody.SpatialSplitSearchLimit
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch

#print pivot
#print query
#print solve
#print interval
#print Budget
#check scan_ok
#check profile
#check exact_set
#check exact_count
#check classify
#check calls
#check million_answers
#check tighter
#check million_limit
#check at_most_thirty_four

#print axioms exact_count
#print axioms classify
#print axioms calls
#print axioms million_answers
#print axioms at_most_thirty_four
```

An additional [Python check](../checks/research/impact_grid.py) tests every split in eight small examples by rational arithmetic, compares three independent endpoint searches and exercises the upper input limit. It also checks that the command rejects nine invalid inputs.

```sh
python3 -B checks/research/impact_grid.py --run
```
