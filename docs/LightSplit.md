# Which masses make a collision hardest to read?

[The count](#the-count) · [Why two cutoffs](#why-two-cutoffs) · [What rounding changes](#what-rounding-changes) · [Lean](#check-the-proofs)

**With lighter masses 41 and 59, there are exactly three choices of the heaviest mass that require going past order 18. With 42 and 58, there are none.** The difference depends only on how the two lighter bodies divide their combined mass. The same rule works with any positive real masses and any positive strength of gravity.

At a binary collision, two bodies meet and the third stays separate. Suppose we know the masses and gravity. We record just how spread out the system is, using its moment of inertia about the center of mass. Around the collision time $`\tau`$, the graph has an expansion

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots.
```

[Order 18](Twenty.md) means reading all the exact coefficients up through $`J_{18}`$. We want the least order that identifies the motion in **every case with those masses**. The energy and the identity of the colliding pair are unknown. A fixed change of frame or an exchange of equal masses gives the same motion for this purpose.

To decide [the least order for one particular triple](Thresholds.md#all-positive-masses), we also need to know where order 16 stops working. The count below addresses only the choices that need 19 or 20.

## The count

Fix the two lighter masses $`B,C>0`$. Vary the third mass $`A\ge\max(B,C)`$ over **all real values**. Let $`s`$ be the smaller body’s share of the combined lighter mass.

```math
s=\frac{\min(B,C)}{B+C},\qquad q=\frac{A}{B+C}.
```

Call a value of $`A`$ exceptional if order 18 can still leave two possible motions. [Two unique cutoffs](../ThreeBody/SpaceRaritySplits.lean#L13) give the entire count. Among the exceptional values, read the required orders from left to right as $`A`$ increases.

| Smaller share | Exceptions | Orders |
| --- | ---: | --- |
| $`0<s<x`$ | 3 | 20, 19, 20 |
| $`x\le s<y`$ | 2 | 20, 20 |
| $`s=y`$ | 1 | 20 |
| $`y<s\le 1/2`$ | 0 | — |

For example, 417 and 583 give the second row. Taking $`B=y`$ and $`C=1-y`$ gives the third. Every equal pair belongs to the last row.

Lean bounds both cutoffs as follows.

```math
\begin{aligned} 0.41668172271& < x<0.41668172272,\\ 0.41873980355& < y<0.41873980358. \end{aligned}
```

At $`x`$ the order-19 exception is already gone. At $`y`$ the single order-20 exception still occurs. [The counts determine both cutoffs uniquely](../ThreeBody/SpaceRaritySplitCount.lean#L56). Each exceptional ratio gives [a real mass system at the specified gravity](../ThreeBody/SpaceRaritySplitData.lean#L33) by taking $`A=q(B+C)`$.

For every other value of $`A`$ the least sufficient order is [16 or 18](../ThreeBody/SpaceRaritySplitData.lean#L22). The count alone does not distinguish those two. [The full mass test](MassTest.md) does. With 41 and 59 fixed [all three exceptional masses are irrational](ThreeRatios.md#the-split-41-to-59), so entering successively longer decimals in the calculator will miss them.

## Why two cutoffs?

Two motions with the same masses can agree through order 18 in two ways. [The equations for these ties](ThreeRatios.md#why-at-most-three) reduce to a pair of tests along a curve. Write $`t`$ for a coordinate on that curve, separate from physical time. When $`B\ne C`$, the proof uses

```math
k=1+\frac{BC}{(B-C)^2}.
```

As the lighter masses get closer to equal shares, $`k`$ increases. In the range where the count changes, the tests use [two functions](../ThreeBody/SpaceRarityBorder.lean#L36), $`U(k,t)`$ and $`V(k,t)`$.

1. **The first change.** The order-19 case needs a zero of $`V`$ where $`U`$ is strictly negative. Follow that zero as $`k`$ increases. The value of $`U`$ there [increases strictly](../ThreeBody/SpaceRarityMarker.lean#L74) and [passes through zero once](../ThreeBody/SpaceRarityFirstSwitch.lean#L32). Equality already fails the strict test. Two distinct zeros of $`U`$ still give order 20.
2. **The second change.** Those two zeros remain as long as the minimum of $`U`$ [on the relevant interval](../ThreeBody/SpaceRarityFold.lean#L32) is negative. When the minimum reaches zero, there is [just one point of contact](../ThreeBody/SpaceRarityCritical.lean#L53). After that, [neither kind of exception is possible](../ThreeBody/SpaceRarityWhich.lean#L77).
3. **Returning to masses.** Different coordinates on the curve could in principle give the same heaviest mass. [The ordering proof](../ThreeBody/SpaceRarityOrder.lean#L17) rules this out where needed. This gives the [ordered list of three](../ThreeBody/SpaceRarityWhich.lean#L24), including the position of the order-19 value. The proof handles [equal lighter masses](../ThreeBody/SpaceRaritySplits.lean#L22) separately.

[The exact arithmetic checks](../ThreeBody/SpaceRaritySwitchBounds.lean#L78) enclose the two values of $`k`$. A [separate calculation](../checks/research/impact_splits.py) solves two systems of three equations with rational intervals. It places the transitions near $`s=0.4166817227121`$ and $`s=0.4187398035685`$. Its extra digits come from Python. The global counts and the displayed inequalities above are checked in Lean.

## What rounding changes

Suppose the two lighter masses are [positive integers totaling at most 100,000](../ThreeBody/SpatialSharePairs.lean#L34). More generally their smaller share $`s`$ can be any fraction with reduced denominator at most 100,000. The heaviest mass still ranges over all real choices. Can we recover the **number** of exceptions if the instrument gives us a rounded value of $`s`$?

**Rounding to 29 binary places always works. Rounding to 30 can fail. Rounding to 31 or more always works.** The instrument rounds the true value directly to the nearest grid point, with halves rounded up. You see just that one reading.

Consider the two possible shares $`6919/16605`$ and $`39206/94091`$. The first gives three exceptions and the second gives two. The table gives the integer code sent by the instrument, after multiplying by $`2^n`$ and rounding.

| Binary places $`n`$ | First share | Second share |
| ---: | ---: | ---: |
| 29 | 223704296 | 223704297 |
| 30 | 447408593 | 447408593 |
| 31 | 894817185 | 894817187 |

At 29 places, a rounding boundary lies between the two shares. At 30 places that boundary has become the **center** of a cell containing both. If you kept the 29-place reading you could still use it. At 31 places the cells are too narrow to hold both numbers.

Why do two particular fractions matter? They are the closest allowed fractions on either side of the first cutoff. [A second pair](../ThreeBody/SpatialShareGaps.lean#L15) straddles the other cutoff. Any nondecreasing measurement rule [works exactly when it separates both pairs](../ThreeBody/SpatialShareTest.lean#L44). The calculation uses the same [fraction gap argument](MassPrecision.md#the-exact-limit) as for a measurement of the heaviest mass.

| What the instrument guarantees | Exactly when one reading always suffices |
| --- | --- |
| [Nearest binary grid point](../ThreeBody/SpatialShareBinary.lean#L30) | 29 or at least 31 places after the point |
| [Nearest decimal grid point](../ThreeBody/SpatialShareBinary.lean#L48) | At least 9 places after the point |
| [Any error](../ThreeBody/SpatialShareNoise.lean#L55) of size at most $`\varepsilon`$ | $`\varepsilon<1/3124762110`$ |
| Absolute error at most $`2^{-n}`$ | [At least 32 places](../ThreeBody/SpatialShareNoise.lean#L60) |

These limits refer to the share $`s`$. For the separate question of [choosing 16 or 18 for a specific rational heaviest mass](MassPrecision.md), the measured quantity is $`q`$ and the lighter masses are fixed at 41 and 59. [The direct rounding rule for that ratio](Rounding.md) also explains why one extra binary place can lose information.

## Check the proofs

Save the following as `Review.lean` in the repository root.

```lean
import ThreeBody.SpatialShareNoise
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

#print Splits
#print ThreeAt
#print TwoAt
#print OneAt
#check splits
#check Splits.count
#check Splits.unique
#check ListAt.read
#check ListAt.realize

open Reading
#print Pair
#print Tally
#print Works
#print nearest
#check Reading.integer
#check Reading.criterion
#check Reading.prediction
#check Reading.binary
#check Reading.decimal
#check Reading.binary_noise
#eval [29,30,31].map fun n =>
  (nearest (2^n) west.left, nearest (2^n) west.right)
#eval [416681722,416681723,418739804].map (predict (10^9))

#print axioms splits
#print axioms Splits.count
#print axioms Splits.unique
#print axioms ListAt.realize
#print axioms Reading.binary
#print axioms Reading.decimal
#print axioms Reading.sharp
```

```sh
lake build ThreeBody.SpatialShareNoise
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialShareNoise
python3 -B checks/research/impact_splits.py
```

The first evaluation prints the pairs of codes in the table. The second gives `[3, 2, 0]` for three readings rounded to nine decimal places. [The interval check](../checks/README.md#checking-the-two-changes-in-the-count) also rejects twelve shifted boxes.

[All declarations](AuditLightSplit.md) · [Why three is the maximum](ThreeRatios.md) · [Mass calculator](MassTest.md) · [Proof index](ProofIndex.md)
