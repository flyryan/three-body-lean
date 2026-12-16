# Six numbers at a collision

[Which six?](#which-six) · [Why 24?](#why-can-24-motions-fit) · [One more measurement](#one-more-measurement) · [Accuracy](#how-accurate-must-it-be) · [Lean](#check-the-proofs)

**You know the three masses and the strength of gravity. Two bodies collide. Can you reconstruct all three trajectories from a graph of the system’s size?**

Six exact numbers from that graph narrow the answer to at most 24 motions. For any three distinct masses all 24 can actually occur together. **One more reading of the size, just before or after impact, picks out the right motion.** That last reading can have some error.

This is a result about what the observations tell us. It assumes a binary collision at a known time. Every alternative we consider also has a binary collision then. We need no information about which two bodies meet. We allow one fixed change of frame, including reflection and constant drift, and exchanges of bodies with equal masses. We use the [continuation through binary collisions](AnyContact.md) throughout.

## Which six?

Size here means the moment of inertia $`I`$ about the center of mass. Near a collision at time $`\tau`$, write $`t=\tau+u^3`$. Using the signed cube root of elapsed time gives a smooth graph. The numbers are coefficients of its Taylor series.

```math
I(\tau+u^3)=\sum_{k\ge0} J_k u^k.
```

Take $`J_0,J_3,J_6,J_8,J_{10},J_{16}`$. The first is the size at impact. The second is the slope in ordinary time. The other four describe finer details of how the size changes around impact.

**Five cannot always give a finite list.** You can ask for any orders you like, even very high ones, and choose each question based on all earlier answers. For every strategy, a single set of five answers can fit [a continuum of different orbits](../ThreeBody/SpatialWeighedLower.lean#L93). This remains true if you specify any positive wait until first impact and consider only motions with nonzero angular momentum that continue for all time.

### If you already know more

Energy means total energy in the center-of-mass frame. Write $`L`$ for the magnitude of angular momentum about the center of mass. Lean uses its square. Each row gives the minimum number of questions for a finite list and an upper bound on the number of orbits left.

| Given | Orders | Minimum | Orbits |
| --- | --- | --- | --- |
| Neither | 0, 3, 6, 8, 10, 16 | 6 | 24 |
| Energy | 0, 3, 6, 10, 16 | 5 | 12 |
| $`L>0`$ | 0, 3, 6, 10, 16 | 5 | 12 |
| Energy and $`L>0`$ | 0, 3, 10, 16 | 4 | 12 |
| $`L=0`$ | 0, 3, 6, 10 | 4 | 6 |
| Energy and $`L=0`$ | 0, 3, 10 | 3 | 6 |

A row marked $`L>0`$ requires the actual value of $`L`$. The [upper bounds](../ThreeBody/SpatialWeighedOrbits.lean) apply to any binary collision. The [matching lower bounds on the number of questions](../ThreeBody/SpatialWeighedMinimum.lean#L67) hold for each fixed choice of the supplied values at all sufficiently short positive waits until first impact. If every supplied value is zero, they hold at **any** prescribed positive wait. In general we can prescribe any positive wait if we also allow [a change in scale](../ThreeBody/SpatialWeighedScale.lean#L55) that multiplies energy and squared angular momentum by reciprocal positive factors.

[Without the mass list](NineNumbers.md), the minimum for a finite list rises to nine.

## Why can 24 motions fit?

There are three choices of the body outside the collision. For each choice, three signs can still be missing from the six answers. That gives $`3\times 2^3=24`$ possibilities.

* $`J_8`$ gives the square of a number tied to the energy of the colliding pair. Either sign can survive. Then $`J_6`$ fixes the speed of the third body relative to the pair.
* $`J_{10}`$ tells us the square of a cosine. That can leave two directions for the collision axis relative to the third body.
* $`J_{16}`$ gives [a squared velocity component after a correction](../ThreeBody/SpatialSparseSquare.lean#L109). Again we can lose a sign.

Could the physical constraints prevent these choices from all occurring together? [Lean checks a construction](../ThreeBody/SpatialTwoDozenSharp.lean#L74) for **every triple of distinct positive masses**, every positive gravity constant and every prescribed positive time to first impact.

In [collision coordinates](CollisionData.md), first set the size to one and its slope to zero. Set $`J_{10}=J_{16}=0`$. Pick a small positive $`J_8`$ and a large positive $`J_6`$. The proof finds [choices that work simultaneously](../ThreeBody/SpatialTwoDozenFamily.lean) for all three pairs and every sign combination. Each gives a physical trajectory of positive energy and nonzero angular momentum that continues for all time. A common [rescaling](../ThreeBody/SpatialTwoDozenWait.lean#L73) sets the requested collision date and preserves equality of the six readings.

Energy and three more coefficients, $`J_4,J_{12},J_{13}`$, [distinguish the 24 motions](../ThreeBody/SpatialTwoDozenBundle.lean#L48). This proves the worst case for these six orders. A strategy using other orders might leave a shorter list.

## One more measurement

Imagine drawing every candidate size graph on one sheet. At impact all pass through the same point. Just to either side, all distinct motions on the list have different sizes. This follows from two facts.

1. The [known-mass theorem](Twenty.md) guarantees that distinct motions disagree on at least one coefficient by order 20.
2. For a pair of graphs, the first unequal coefficient controls how quickly the graphs separate. With finitely many pairs we can choose one time window and one error bound that work for all of them.

Choose **any one time** in that window other than the collision itself. If one observation agrees within the allowed error with two predictions, [both predictions come from the same orbit](../ThreeBody/SpatialSampleRates.lean#L49). This works for every row in the table, including zero angular momentum.

**Could you just ask for one more coefficient?** After the six orders 0, 3, 6, 8, 10 and 16, [four motions can give the same answers](ThreeNumbers.md#why-the-last-measurement-matters). Two agree at every odd order. The other two agree at every even order. Any choice of seventh coefficient leaves a tie. This works whenever at least two masses differ.

## How accurate must it be?

Let $`d=|t-\tau|`$ be the time from impact. For some $`c>0`$, an error at most $`c\,d^\alpha`$ suffices whenever $`d`$ is small enough. Both $`c`$ and the size of that window can depend on the exact record. A larger exponent demands finer precision as impact approaches.

For the six orders in the first row, [all five thresholds below are sharp](../ThreeBody/SpatialSampleFive.lean#L68). Use the [mass calculator](MassTest.md) to find the last order needed if you read every coefficient starting at zero.

| Masses and last order | Smallest exponent that always works | Example |
| --- | --- | --- |
| All equal | 13/3 | 1, 1, 1 |
| At least two masses differ, order 16 | 5 | 3, 4, 5 |
| Order 18 | 6 | 7000, 41, 59 |
| Order 19 | 19/3 | [One exceptional ratio for the split 41 to 59](ThreeRatios.md#the-split-41-to-59) |
| Order 20 | 20/3 | [Two exceptional ratios for that split](ThreeRatios.md#the-split-41-to-59) |

For masses 3, 4 and 5, moving ten times closer to the collision reduces the worst-case error allowance by a factor of $`10^5=100{,}000`$. That is a reason to be cautious about measuring too close to impact.

**Why does order 16 give an exponent of 5?** The six answers already contain $`J_{16}`$. Distinct motions must therefore differ by order 15, which corresponds to $`d^{15/3}`$. With all masses equal, [two more coefficients are forced](../ThreeBody/SpatialSampleMiddle.lean) and order 13 suffices. For each mass list the proof also gives [rivals that defeat any smaller exponent](../ThreeBody/SpatialSampleRivals.lean#L50), even at a prescribed first impact.

The bounds concern error in the **last reading only**. We do not yet have a general procedure that takes six numbers and returns both a safe sampling window and a numerical tolerance. Nor does the proof show how to estimate the six exact coefficients from noisy observations.

## Why the collision date matters

A construction at impact has to give real starting positions and velocities before impact. It also has to rule out an earlier collision between the chosen start and impact. With zero angular momentum even a triple collapse is a concern.

One useful [safety bound](../ThreeBody/SpatialAnalyticSafetyProtect.lean#L51) applies if $`J_0\ge\varepsilon>0`$ and $`|J_k|\rho^k\le C`$ for all orders, with $`C,\rho>0`$. In the interval

```math
|t-\tau|<\min\!\left(\frac{\rho}{2},\frac{\varepsilon\rho}{4C}\right)^3
```

the motion exists, the size stays at least $`\varepsilon/2`$, and every time except the center is collision free. This gives an interval of existence conditional on a bound on **all** the coefficients. For the lower bounds, a [Baire category argument](../ThreeBody/SpatialAnalyticSafetyCommon.lean#L68) finds a common interval for a whole open set of data before the observer chooses any questions.

## Check the proofs

[Build the project](Verification.md) or run `lake build ThreeBody.SpatialSampleFive`. Save the following as `Review.lean` in the project root and run `lake env lean Review.lean`.

```lean
import ThreeBody.SpatialSampleFive
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries.Lift
#print Weighed.Prior
#print Weighed.Prior.rows
#print Weighed.limit
#print Weighed.covered
#check Weighed.enough
#check Weighed.six
#print Safety.reach
#check Safety.protect
#check Safety.common
#print Many.Bundle
#check Many.at_date
#check Many.sharp
#print Sample.Reliable
#print Sample.Sharp
#check Sample.criterion
#check Sample.one_more
#check Sample.Sharp.iff
#check Sample.Conflict.failure
#check Sample.sharp
#check Sample.rational
#check Sample.all_five
#print axioms Many.sharp
#print axioms Sample.one_more
#print axioms Sample.sharp
#print axioms Sample.all_five
open Weighed.Prior
#print Eligible
#print Minimum
#check short
#check prescribed
#check six
#check five_at_zero_energy
#check four_at_zero_spin
#check three_at_both_zero
#check lower
#check Ambiguous.continuum
#print axioms Weighed.enough
#print axioms Safety.protect
#print axioms short
#print axioms six
#print axioms three_at_both_zero
```

[Complete list of checked declarations](AuditSixNumbers.md) · [The mass calculator](MassTest.md) · [Unknown masses](NineNumbers.md) · [All results](../README.md#all-findings)
