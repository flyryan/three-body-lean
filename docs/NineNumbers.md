# Nine measurements at a binary collision

[The nine numbers](#which-nine) · [Why eight can fail](#why-eight-can-fail) · [One common collision date](#choosing-the-date-in-advance) · [Lean](#check-the-proofs)

You can ask for any detail of the size graph at the instant two bodies collide. You can choose your next question after you hear the last answer. You know when the collision happens. You don’t know the masses, energy or angular momentum.

**How many exact coefficients do you need to reduce the possibilities to a finite list of motions?** [Nine are necessary and sufficient](../ThreeBody/SpatialSimilarityLeast.lean#L90). The same nine always work. For every strategy that asks for eight or fewer, a single set of answers can fit as many distinct orbits as there are real numbers.

If you know the three masses and gravity, the answer drops to [six](SixNumbers.md). In that test, every candidate has a binary collision at the observation date.

## Which nine?

The graph is the moment of inertia $`I`$ about the center of mass. Write time near the collision as $`t=\tau+u^3`$. Using $`u`$ lets us take ordinary Taylor coefficients even when derivatives in clock time fail to exist.

```math
I(\tau+u^3)=\sum_{k\ge0}J_k u^k.
```

Each question asks for one number $`J_k`$, with no upper limit on $`k`$. Choose the following orders.

```math
0,\ 3,\ 4,\ 6,\ 8,\ 10,\ 12,\ 14,\ 16.
```

| Information available | What Lean proves |
| --- | --- |
| Any eight orders, even chosen as you go | [A continuous range of answers](../ThreeBody/SpatialSimilarityInterval.lean#L82) can remain for one of the nine numbers above |
| Those nine orders | [At most 480 complete orbits](../ThreeBody/SpatialSparseUpper.lean#L86) |
| Every order through 16 | [At most 120 complete orbits](FiniteOrbits.md) |
| Every order through 15 | [Infinitely many orbits can agree](FreeDirection.md) |

There are two different minimums here. **Nine** counts questions. **Sixteen** is the lowest ceiling you can put on the allowed orders and still always get a finite list. The nine questions above attain both minimums. Neither 480 nor 120 is known here to be the largest possible list.

We count [whole orbits](FiniteOrbits.md#what-the-graph-tells-us). One fixed change of labels, rotation or reflection, shift of origin and constant drift are allowed. The convention also accounts for a change of scale if gravity is unknown. A competing motion need only exist at the observation date. [Matching these readings forces it to collide too](../ThreeBody/SpatialSparseDetect.lean#L71).

## Why nine work

The first eight orders on this list give at most [120 possible triples of numbers](../ThreeBody/SpatialTurningList.lean#L49). These numbers describe the internal energy of the pair and the two gravitational strengths determined by the total mass and the third mass at the observed separation. They leave a possible direction of motion unresolved.

The sixteenth coefficient recovers [the square of a velocity component after a correction](../ThreeBody/SpatialSparseSquare.lean#L109). In the [collision coordinates](CollisionData.md) the square is $`(y-5pz)^2`$. A square can lose a sign. The proof [keeps two sign choices](../ThreeBody/SpatialSparseBranches.lean#L106), one for the orientation of the unequal partners and one for the corrected component. It treats the right angle and equal partners explicitly.

For each of at most $`120\times2\times2=480`$ choices the nine numbers [fix all the coefficients through 16](../ThreeBody/SpatialSparseUpper.lean#L49). Within that choice they also fix the physical orbit. Some choices may coincide or be impossible. The theorem guarantees a finite list of genuine representatives. It does not give a running time for finding them.

## Why eight can fail

It is tempting to count the adjustable quantities and stop there. That would leave two problems. A change of coordinates could be describing the same orbit twice. And a later question could depend on earlier answers in a complicated way.

1. **Build a family with nine independent variables.** The [open set of collision data](../ThreeBody/SpatialParametersDomain.lean#L54) uses unequal partners approaching at an angle. Three directions span space. The [physical constraints hold](../ThreeBody/SpatialParametersDomain.lean#L77) throughout this set, and [each coefficient varies smoothly](../ThreeBody/SpatialParametersSmooth.lean#L70) at every order.
2. **Keep each answer fixed in turn.** If the current question changes to first order somewhere, [the inverse function theorem](../ThreeBody/SpatialDimensionSlice.lean#L27) gives a smaller family with one fewer free variable and a common answer. If all its first derivatives vanish, it is constant on a small ball. In either case the observer sees the same answer throughout the family and must therefore ask the same next question. The [induction](../ThreeBody/SpatialDimensionAdaptive.lean#L18) leaves a continuous curve after eight questions.
3. **Check that the motion really changes.** At least one of the nine listed coefficients [takes every value in an interval of positive length](../ThreeBody/SpatialParametersQuery.lean#L68) along that curve. Distinct values imply physically different motions.

The lower bound allows arbitrary rules for choosing the next order, including discontinuous ones. It also covers [more general scalar questions](../ThreeBody/SpatialSimilarityInterval.lean#L49) that are continuously differentiable in the collision parameters for each fixed answer history and each positive scale.

## Choosing the date in advance

Suppose we tell the observer the gravitational constant and the exact wait until the **first** collision. The answer is still nine, for every positive choice of both. All the ambiguous motions in the lower bound can [exist for all time with nonzero angular momentum](../ThreeBody/SpatialSimilarityObserve.lean#L47).

To see why timing matters, imagine constructing each possible orbit separately near a collision. One might have been in another collision a moment earlier. We need a common interval with all three bodies apart before the observation.

[The Baire category theorem](../ThreeBody/SpatialAnalyticWindowCommon.lean#L53) gives a smaller open family with a common bound on the Taylor coefficients. [Analytic continuation](../ThreeBody/SpatialAnalyticWindowIsolation.lean#L68) then rules out any second binary collision in a common short interval. We can [start all the motions at the same delay](../ThreeBody/SpatialAnalyticWindowPhysical.lean#L68).

Finally [Newtonian scaling](../ThreeBody/SpatialSimilarityScale.lean#L52) changes the delay to the requested value. Speed up time by a factor $`l^3`$ and divide distances by $`l^2`$. This preserves the masses and gravity of each motion. [Each reading](../ThreeBody/SpatialSimilarityTerms.lean#L64) changes by the known positive factor $`l^{k-4}`$. The observer’s choices are made with the new date and the new answers. The proof works with those choices from the start.

## What this tells us about prediction

This is an inverse problem. It asks which motions can explain measurements at a known event. [Predicting the event](Questions.md) from initial positions and velocities is a separate problem. The proof assumes exact coefficients. It does not say how accurately a telescope could estimate them, and nine individual samples at nearby times would be different data.

## Check the proofs

Save the following as `Review.lean` in the project root. See [verification](Verification.md) for setup. The final declaration `Similarity.least` includes the prescribed time and gravity.

```lean
import ThreeBody.SpatialSimilarityLeast
open ThreeBody
#check MeasurementDimension.adaptive
open Space.Tidal.LongRange
open Impact.ContactSeries.Lift
#print Sparse.nine
#print Sparse.Covered
#check Sparse.nine_enough
open Parameters
#print domain
#print query
#print Solves
#print Many
#check Parameters.physical_interval
#check Parameters.many
#check Parameters.upper
#check Parameters.lower
#check Parameters.least
#print axioms Sparse.nine_enough
#print axioms Parameters.many
#print axioms Parameters.least
#check Window.isolation
#check Window.physical
#check Window.local_interval
#print Similarity.Eligible
#print Similarity.FiniteAt
#print Similarity.Ambiguous
#check Similarity.maximal
#check Similarity.any_policy
#check Similarity.Ambiguous.continuum
#check Similarity.least
#print axioms Window.isolation
#print axioms Similarity.maximal
#print axioms Similarity.any_policy
#print axioms Similarity.least
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialSimilarityLeast
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialSimilarityLeast
```

[All audited declarations](AuditNineNumbers.md) · [An order-15 test](FreeDirection.md) · [Counting orbits](MoreOrbits.md) · [Other measurements](Measurements.md)
