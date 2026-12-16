# When a collision hides a direction of motion

[The test](#how-to-check-a-record) · [The possible answers](#what-can-the-next-coefficient-be) · [Why it works](#why-a-direction-can-disappear) · [Lean](#check-the-proofs)

Imagine tracing the total spread of three bodies as two of them collide. You already have enough detail to narrow down the shape of the encounter. Can you tell whether a finite list of motions will explain it?

**You can decide from the measurements themselves.** At order 15, [a test with just two candidates](../ThreeBody/SpatialPrefixDichotomy.lean#L102) separates the records that leave at most 240 orbits from those that allow a continuous range of answers for the next coefficient. In the second case, even a perfect measurement of the energy and angular momentum can leave infinitely many choices.

## How to check a record

The instrument measures the moment of inertia $`I`$ about the center of mass. At a collision at time $`\tau`$, use a clock $`u`$ that makes the graph smooth.

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots
```

Here we know the exact numbers through $`J_{15}`$. The masses, gravity and identity of the colliding bodies can all be unknown. The [orbit count](FiniteOrbits.md#what-the-graph-tells-us) allows a constant change of frame, relabeling and the scale convention for unknown gravity.

Three things must be possible **together** for the list to be infinite.

1. The colliding pair have equal masses.
2. As the two bodies meet, their line approaches a right angle with the line to the third body.
3. The third body has some sideways velocity relative to the pair.

The test asks whether **any** motion fitting the record has these properties. The actual encounter may be unknown. Here is what to do with a physical record, for which $`J_0`$ and $`J_4`$ are positive.

Try both signs of the one square root. For each choice, compute

```math
\begin{aligned}a&=\pm\sqrt{28J_8/J_4},\qquad p=\frac{J_3}{2J_0},\\ h&=-\frac{35}{4}\left(\frac{J_{10}}{J_4}+\frac{a^3}{63}\right),\\ r&=\frac{2002}{81h}\left(\frac{J_{14}}{J_4}+\frac{1213a^5}{252252}-\frac{2a^2h}{637}\right),\\ g&=\frac{J_4h}{J_0r},\qquad V=\frac{J_6-J_4a}{J_0}+g. \end{aligned}
```

Skip a choice as soon as $`h`$ or $`r`$ fails to be positive. The letters here are the [normalized collision data](CollisionData.md). In particular, $`V-p^2`$ measures squared sideways speed in units set by the distance to the third body.

[Form the candidate](../ThreeBody/SpatialPrefixTest.lean#L51) with $`I=J_0`$, $`\Lambda=J_4`$ and $`z=y=w=0`$. Require $`V>p^2`$, check the [physical constraints](../ThreeBody/SpatialLiftConditions.lean#L43) and substitute the candidate back into [every coefficient through 15](../ThreeBody/SpatialPrefixShared.lean#L49). The check includes the equations we used to find the candidate.

* **Neither choice passes.** At the observed collision time, [at most 240 full orbits](../ThreeBody/SpatialPrefixDichotomy.lean#L106) can fit. A record that fails the physical constraints altogether may have no explanation.
* **A choice passes.** There are [as many distinct motions as real numbers](../ThreeBody/SpatialPrefixDichotomy.lean#L52). They can share the same masses, gravity, energy, angular momentum vector and time of first collision. They all exist for all time under the project's [binary collision rule](Existence.md).

The second statement gives a family for each sufficiently short positive wait from launch to collision, at any chosen positive gravity. It does not prescribe an arbitrary wait while keeping every coefficient unchanged.

## What can the next coefficient be?

We can give the [exact set of possible values](../ThreeBody/SpatialPrefixPhysical.lean#L92) for $`J_{16}`$ when the time from launch is free. Each value can also occur at a first collision after a sufficiently short wait. How short can depend on the value.

| Exact data | Possible values of $`J_{16}`$ |
| --- | --- |
| Through 14 | A union of [at most 240 closed intervals](../ThreeBody/SpatialPrefixIntervals.lean#L92), counting single points as intervals |
| Through 15 | [At most one interval of positive length](../ThreeBody/SpatialPrefixUnique.lean#L84), plus isolated points, at most 240 pieces in total |
| Through 15, neither sign passes | At most 240 points |

At order 14, the same [finite or infinite distinction](../ThreeBody/SpatialPrefixDichotomy.lean#L91) holds. The right angle and sideways motion suffice. The pair can have unequal masses. At this order Lean uses [existence of compatible collision data](../ThreeBody/SpatialPrefixShared.lean#L57) for the test.

## Why a direction can disappear

Hold the two lines at right angles and fix the third body's sideways speed. Turn the sideways velocity around the line to the third body. Call its component along the pair's line, divided by the distance to the third body, $`y`$.

Orders 0 through 14 do not detect that turn. Equal partners also hide it at order 15. That is why the test can start with $`y=0`$. At order 16 the [exact change](../ThreeBody/SpatialPrefixRange.lean#L73) is

```math
\begin{aligned}J_{16}(y)-J_{16}(0)&=\frac{657}{5200}\Lambda h\,y^2,\\ 0\le y^2&\le V-p^2.\end{aligned}
```

Every value in the resulting interval [comes from an actual trajectory](../ThreeBody/SpatialPrefixRealize.lean#L70). The proof that there is only one such interval at order 15 uses an extra observation. Two different choices of $`a`$ for equal partners at a right angle would give [strictly different fourteenth coefficients](../ThreeBody/SpatialPrefixUnique.lean#L50). That rules out a second interval.

The bounds here describe exact records. They give no error tolerance for testing whether a real measurement is exactly zero. The largest attainable number of isolated alternatives remains open in this project.

If we can choose individual coefficients, [nine questions always suffice](NineNumbers.md) to narrow the possibilities to a finite list.

For known masses and a known collision, [six questions](SixNumbers.md) are enough. The schedule still uses order 16.

## Check the proofs

Save the following as `Review.lean` in the project root. The short [build instructions](Verification.md) explain how to get Lean and the pinned dependencies.

```lean
import ThreeBody.SpatialPrefixDichotomy
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries.Lift
open Prefix
#print MatchAt
#print Free
#print perpendicular
#print passes
#print root
#check test
#check segments
#check one_interval
#print Actual
#check physical
#print Many
#check dichotomy
#check explicit
#check Prefix.finite_orbits
#print axioms one_interval
#print axioms physical
#print axioms explicit
#print axioms Prefix.finite_orbits
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialPrefixDichotomy
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialPrefixDichotomy
```

[All audited declarations](AuditFreeDirection.md) · [The order-16 bound](FiniteOrbits.md) · [Known masses](Twenty.md) · [Other measurements](Measurements.md)
