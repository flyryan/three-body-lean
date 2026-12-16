# How the three masses set the length of a collision record

[Try a one-unit change](#one-unit) · [The rule](#all-positive-masses) · [The universal cutoff](#one-cutoff-for-all-splits) · [Measurement limits](#how-accurate-must-the-masses-be) · [Lean](#check-the-proofs)

**Keep the heaviest mass at 15,000. Divide the remaining 1,000 units between the other two bodies.** At a split of 495 and 505 we need order 18 to identify every possible motion. Move one unit from the larger of the two to the smaller. At 496 and 504, order 16 suffices.

What do we measure? Suppose two bodies collide at time $`\tau`$ while the third stays separate. The moment of inertia $`I`$ tells us how spread out all three are. Use the cube root of the time from the collision to write

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots.
```

Order 16 means knowing the exact numbers $`J_0`$ through $`J_{16}`$. We know the masses and gravity. The colliding pair, energy and angular momentum can all be unknown. Which order guarantees that only [one motion](Twenty.md#how-much-do-we-have-to-measure) fits, up to a change of frame and exchanges of equal masses? We want the **least order that works in every case** for those masses. An individual record may give the answer sooner.

## One unit

Try the [exact rational calculator](MassTest.md#try-the-calculator) from the repository root.

```sh
lake build ThreeBody.SpatialMassInputsExamples
lake env lean --run MassOrder.lean \
  15000 450 550  15000 495 505  15000 496 504  15000 500 500
```

| Lighter pair | Least order |
| --- | ---: |
| 450 and 550 | 16 |
| 495 and 505 | 18 |
| 496 and 504 | 16 |
| 500 and 500 | 16 |

As the split approaches equality, the answer can change **in both directions**. The numbers in the table come from running the calculator. The [general theorem about adjacent integers](../ThreeBody/SpatialTransferInteger.lean#L42) has its own proof in Lean. The proof works for every sufficiently large total.

## All positive masses

Let $`A`$ be a heaviest mass. Call the other two $`B,C`$. Write

```math
q=\frac{A}{B+C},\qquad s=\frac{\min(B,C)}{B+C}.
```

If $`B=C`$, the answer is always 16. Otherwise the split determines [one continuous threshold](../ThreeBody/SpaceRarityOnset.lean#L25) $`d(s)>11`$ and [two disjoint lists](../ThreeBody/SpaceRarityThree.lean#L14) of exceptional values of $`q`$. Call the lists $`E_{19}`$ and $`E_{20}`$. Each listed value is at or above the threshold.

| Condition | Least order |
| --- | ---: |
| $`q<d(s)`$ | 16 |
| $`q\ge d(s)`$ and $`q`$ belongs to neither list | 18 |
| $`q\in E_{19}`$ | 19 |
| $`q\in E_{20}`$ | 20 |

This is the [full classification](../ThreeBody/SpaceRarityFull.lean#L49) for arbitrary positive real masses and any positive gravity. At the threshold itself, check the lists. [The smaller share tells us their lengths](LightSplit.md#the-count). They contain at most one and two values respectively. Both are empty whenever $`s\ge0.42`$.

### Why the first transition happens only once

Hold the two lighter masses fixed. Can two distinct motions still agree through order 17? The [physical ambiguity test](../ThreeBody/SpaceFlyoutCoulombImpactKnownEarly.lean#L74) gives conditions on a single unknown. They include [the requirement that both candidate velocities be possible](../ThreeBody/SpaceFlyoutCoulombImpactKnownPrice.lean#L50). The two parameters in the test are

```math
k=1+\frac{BC}{(B-C)^2},\qquad r=\frac{11}{q}.
```

Increasing the heaviest mass makes $`r`$ smaller. For each $`k>1`$, [there is a largest positive value](../ThreeBody/SpaceRaritySummit.lean#L30) $`R(k)`$ at which the conditions hold. The key step is proving that [every smaller positive value also works](../ThreeBody/SpaceRarityRay.lean#L83). So the set of ratios that allow ambiguity has no gaps. Its first point is $`d(s)=11/R(k)`$. Because [orders 16 and 17 give the same guarantee](../ThreeBody/SpaceRarityTransition.lean#L14), this decides exactly where 16 stops working.

[The threshold tends to infinity](../ThreeBody/SpaceRarityBest.lean#L66) as the two lighter masses approach equality. Even for an extremely heavy third body, two sufficiently close but unequal light masses still give order 16.

## One cutoff for all splits

Let $`D`$ be the smallest value of $`d(s)`$ over all unequal splits. [The minimum is attained](../ThreeBody/SpaceRarityBest.lean#L50). The [sharp decimal bounds](CriticalMass.md#the-cutoff) give

```math
11.7012879378312 < D<11.7012879378313.
```

* **Below $`D`$**, every split gives 16.
* **At $`D`$**, exactly one split gives 18. The smaller share is about 48.617872%. Every other split gives 16.
* **Above $`D`$**, [that same split](../ThreeBody/SpaceRarityOptimal.lean#L16) always gives 18. [An interval around it](CriticalMass.md#just-above-the-cutoff) gives 18 for ratios just above the threshold.

This is [the unique sharp cutoff](../ThreeBody/SpaceRarityUniform.lean#L77) when all we know about the masses is $`q`$.

## How accurate must the masses be?

Here we ask which order to request **before** seeing the collision. We know $`q`$, the total lighter mass and gravity exactly. Only the smaller share $`s`$ needs measuring. The error bounds here concern that share. They say nothing about noise in the coefficients or how to reconstruct an orbit with uncertain masses.

### Integer masses for the lighter pair

Fix any $`q>D`$. For [every sufficiently large integer total](../ThreeBody/SpatialTransferInteger.lean#L42) $`n`$ there is a split $`j,n-j`$ requiring 18 while $`j+1,n-j-1`$ requires 16. Both smaller shares lie strictly between 42% and 50%. In particular, taking $`q=15`$ makes [all three masses integers](../ThreeBody/SpatialTransferInteger.lean#L55).

To see why, start with a split where $`d(s)<q`$ and end nearer equality where $`d(s)>q`$. Both inequalities hold on small intervals by continuity. [Every sufficiently fine grid](../ThreeBody/SpatialTransferLattice.lean#L35) hits both intervals. Walk from one to the other in steps of $`1/n`$ and stop at the first 16. The previous point must give 18. The argument requires no assumption about how often the threshold goes up or down.

Suppose a single reading has absolute error at most $`e`$. The [sharp condition](../ThreeBody/SpatialTransferPrecision.lean#L30) for determining the least order for every split at each such total is

```math
e<\frac{1}{2n}.
```

Below this bound, multiply the reading by $`n`$ and round to recover $`j`$. At equality, one midpoint can describe both neighbouring splits. In the table that reading is 0.4955.

### Arbitrary real masses

Now let $`q\ge D`$, including equality. There is a [last split as we move toward balance](../ThreeBody/SpatialTransferLast.lean#L44) where $`d(s)=q`$. It gives 18. Every slightly more even split gives 16.

At that one split, [every finite initial string of binary digits](../ThreeBody/SpatialTransferBoundary.lean#L19) also occurs at a **rational** share giving 16, as close as we wish. The convention is to use trailing zeros for terminating expansions. Any procedure that finishes after reading finitely many digits there must give the same answer on one of those other inputs.

[Lean proves the exact dividing line](../ThreeBody/SpatialTransferBoundary.lean#L41). Even if the procedure can request as many digits as it wants on each input, it can always finish with the right order on the interval $`0.42<s<0.5`$ exactly when $`q<D`$. An exact fraction supplied as two integers gives more information than an initial string of digits. [The rational calculator](MassTest.md) still applies to exact fractions.

## Check the proofs

Save this as `Review.lean` in the [configured repository](Verification.md). In Lean, `price M n` states that the sufficient orders for masses `M` are exactly those at least `n`. The argument of `onset` is $`k`$.

```lean
import ThreeBody.SpatialTransferBoundary
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

#print price
#print onset
#check order_sixteen
#check pair_cont
#check onset_unique
#check full_diagram
#check Arc.best
#check Arc.Best.bounds
#check Arc.Best.witness
#check Arc.Best.uniform
#check universal_iff

open Transfer
#print Integers
#print Reads
#print FiniteRule
#check transfer
#check fifteen
#check precision
#check boundary
#check finite_iff

#print axioms full_diagram
#print axioms Arc.best
#print axioms Arc.Best.uniform
#print axioms Transfer.transfer
#print axioms Transfer.precision
#print axioms Transfer.boundary
#print axioms Transfer.finite_iff
```

```sh
lake build ThreeBody.SpatialTransferBoundary
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialTransferBoundary
```

[All declarations](AuditThresholds.md) · [Exact mass inputs](MassTest.md) · [Exceptional masses](LightSplit.md) · [Proof index](ProofIndex.md)
