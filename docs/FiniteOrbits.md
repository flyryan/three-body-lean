# The first order that guarantees finitely many orbits

[Result](#what-the-graph-tells-us) · [The count](#where-120-comes-from) · [Why 15 fails](#infinitely-many-motions-through-order-15) · [A further reading](#one-more-size-reading) · [Lean](#check-the-proofs)

Two bodies collide. A third stays separate. All you have is the graph of a single number, the moment of inertia about the center of mass. Think of it as a measure of how spread out the three bodies are. You don't know the masses or even which two bodies met.

**How many different motions could explain what you see?** Through order 15 there can be as many as there are real numbers. At order 16 the list drops to at most 120. [Lean proves where that change occurs](../ThreeBody/SpatialInfiniteLeast.lean#L71).

## What the graph tells us

Ordinary derivatives can fail at the collision. To see more detail, slow down the clock around the collision time $`\tau`$. Write $`t=\tau+u^3`$. Order 16 means knowing every Taylor coefficient from $`J_0`$ through $`J_{16}`$ in

```math
I(\tau+u^3)=\sum_{n\ge0}J_n u^n.
```

These are exact numbers. Seventeen readings taken at different times would be a different experiment.

| What you know | What you can conclude |
| --- | --- |
| [Eight coefficients](../ThreeBody/SpatialShortSparse.lean#L55) at orders 0, 3, 4, 6, 8, 10, 12 and 14 | At most 120 possible pairs of energy and squared angular momentum, even if the date is unknown |
| [Through order 15](../ThreeBody/SpatialInfiniteCrowd.lean#L57) | A continuum of distinct motions can fit, even with the masses, gravity, energy and angular momentum vector supplied |
| [Through order 16](../ThreeBody/SpatialTurningOrbits.lean#L87) | At most 120 complete orbits, with none of those extra inputs |
| [Through 16 and one sufficiently accurate nearby size reading](../ThreeBody/SpatialShortThreshold.lean#L88) | One complete size graph, including its time span and every binary collision date |

The **order** 16 is sharp. At that order the largest possible **number** of distinct orbits is [between 5 and 120](MoreOrbits.md#how-large-could-the-list-be). The [upper bound drops to 60](../ThreeBody/SpatialTurningOrbits.lean#L81) if $`J_8=0`$ and to 24 if also $`J_{10}=0`$. Knowing the [energy or angular momentum](TwoOrbits.md) gives much smaller bounds. If we know the masses and gravity, [order 20 leaves exactly one motion](Twenty.md).

**How many of those coefficients do we need?** [Nine are necessary and sufficient for a finite list](NineNumbers.md). The nine alone give a bound of 480. The bound of 120 here uses all the information through order 16.

If we know the masses, gravity and the fact of a binary collision, [six coefficients](SixNumbers.md) leave at most 24 orbits.

At orders 14 and 15, [we can tell which records leave a finite list](FreeDirection.md). At order 15 the test needs just two candidates. When neither passes, at most 240 orbits fit.

An orbit starts with three separate bodies at time zero and follows them as far as possible in both directions. We use [binary continuation](Spatial.md) when just two meet. The collision we observe can be the first or a later one. For the orbit count, compare all possible histories at the same time $`\tau`$. Only the reference history has to be known to have a collision there.

We count two histories as [the same orbit](../ThreeBody/SpatialSignalStart.lean#L30) if a single choice of labels, rotation or reflection, translation and uniform drift fits the entire motion. If the gravity constant can change, there is also [one change of scale](../ThreeBody/SpatialCongruenceScale.lean#L23) that preserves time and size. With fixed gravity that scale factor must be one.

## Where 120 comes from

First use the eight coefficients in the table. The [collision equations](CollisionData.md#a-test-for-any-record-through-order-20) describe the measurement in terms of the positions, velocities and masses near contact. Let $`I=J_0>0`$ and $`\Lambda=J_4>0`$. The limiting internal energy of the pair is $`5\Lambda a/9`$, where

```math
a^2=28J_8/\Lambda.
```

There are at most two choices for $`a`$. Fix one. Write $`R`$ for the distance to the third body at contact, $`M`$ for total mass and $`m`$ for that body's mass. The two unknowns we need are

```math
\begin{aligned}g&=GM/R^3,\quad h=Gm/R^3,\\ &\qquad 0 < h < g.\end{aligned}
```

**Why these two?** Once we have $`a,g,h`$, we can [compute both conserved quantities](../ThreeBody/SpatialTurningList.lean#L97) and the ratio of the pair's mass to the third body's mass. With those fixed, [order 16 gives at most one orbit](../ThreeBody/SpatialTurningLabel.lean#L86). So it is enough to count the possible triples $`(a,g,h)`$.

### Counting pairs without losing special cases

Let $`z`$ be the cosine of the angle between the pair's limiting separation direction and the line to the third body. The [scaled mass parameters](../ThreeBody/SpatialLiftMasses.lean#L41) $`w,r`$ describe the split within the pair. The [eight coefficients](../ThreeBody/SpatialTurningRead.lean#L50) determine $`c,d,e,k,f`$ such that

```math
\begin{aligned}c&=h(3z^2-1),\\ D&=d+eg=hwz(5z^2-3),\\ K&=k+fg\\ &=h(w^2+r)(35z^4-30z^2+3).\end{aligned}
```

Set $`l=\Lambda/I`$, $`L=g(w^2+4r)`$ and

```math
\begin{aligned}A&=(h+c)(5c-4h)^2,\\ B&=35c^2-20hc-28h^2.\end{aligned}
```

[Three identities](../ThreeBody/SpatialTurningKey.lean#L64) contain all the information needed for the bound.

```math
\begin{aligned}4L^3&=81g^3(g-h)^2,\\ (L-4lh)A&=27ghD^2,\\ (L-3lh)B&=9ghK.\end{aligned}
```

Dividing by an angular factor could discard a real orbit. The proof [eliminates the extra variable](../ThreeBody/SpatialTurningShape.lean#L51) by multiplication and subtraction.

* If $`c\ne0`$, the resulting two polynomials have total degrees at most 5 and 12. At $`g=0`$ they are [coprime](../ThreeBody/SpatialTurningPrime.lean#L39). The [resultant argument](../ThreeBody/SpatialTurningSixty.lean#L50) gives at most 60 pairs. To avoid counting just the different values of $`g`$, the proof [chooses a projection](../ThreeBody/SpatialTurningPairs.lean#L64) separating any finite set of proposed pairs.
* If $`c=0`$, a separate elimination gives [at most 24 pairs](../ThreeBody/SpatialTurningTwentyFour.lean#L29) when $`d`$ or $`k`$ is nonzero. When both vanish, [a cubic in the ratio](../ThreeBody/SpatialTurningCubic.lean#L55) gives at most three.

Two possible signs and at most 60 pairs per sign give the stated bound. Some algebraic roots can fail the physical constraints. [The final list](../ThreeBody/SpatialTurningOrbits.lean#L50) consists entirely of actual matching solutions. This is an existence proof. We still lack a practical way to produce that list from measurements.

## Infinitely many motions through order 15

Choose any positive masses with the colliding bodies equal. Choose any positive gravity constant, any positive size at collision, any ordinary slope of the size graph, any real energy and any positive angular momentum magnitude $`j`$. [The construction](../ThreeBody/SpatialInfiniteTune.lean#L71) gives every motion the **same vector** $`(0,-j,0)`$.

Arrange for the pair's line to meet the line to the third body at a right angle. The third body has some sideways velocity relative to the pair. Vary how much of this sideways motion points along the pair's limiting direction. Let $`y`$ denote that velocity component divided by $`R`$.

The right angle and equal masses make $`z=w=0`$. All dependence on $`y`$ [disappears through order 15](../ThreeBody/SpatialInfiniteFamily.lean#L76). The next coefficient changes by exactly

```math
J_{16}(y)-J_{16}(y')=\frac{657}{5200}\Lambda h\bigl(y^2-(y')^2\bigr).
```

Using distinct positive values of $`y`$ therefore gives distinct orbits. Each [starts with the three bodies apart](../ThreeBody/SpatialInfiniteProfile.lean#L48), has this collision as its first after launch and continues for all time under the binary rule.

There is a timing issue. Each choice works for sufficiently short waits between launch and collision, but the waiting limit could vary. For each integer $`n\ge0`$, group together the parameters that allow all waits shorter than $`1/(n+1)`$. A [diagonal argument](../ThreeBody/SpatialInfiniteCommon.lean#L47) gives a group of continuum size that allows **every** wait in one such interval. This proves the result for every sufficiently small common collision date. The indexing by the real numbers need not be continuous.

## One more size reading

Start with an exact record through order 16. Choose any sufficiently near time $`s\ne\tau`$, on either side. A single reading then suffices to select the entire [size graph](AllOrders.md) if its absolute error is at most

```math
\frac{C}{2}|s-\tau|^{m/3}.
```

The positive constant $`C`$ and the time range can depend on the record. One integer $`m`$ works for all records. The proof gives no practical values for these parameters. Errors in the original coefficients are outside the theorem.

Why can this work? Among the finite list of representatives, each pair of different graphs has a first coefficient where they disagree. That term [bounds the gap from below](../ThreeBody/SpatialShortMargin.lean#L69) sufficiently close to contact. Taking the smallest margin across the list lets one observation rule out every different graph. Moving closer can make the required accuracy much more demanding.

The [least possible integer](../ThreeBody/SpatialShortThreshold.lean#L80) $`m`$ equals the least order at which matching coefficients always force matching complete size graphs at a binary collision. Indeed, two motions that agree through that order have a difference smaller than any positive multiple of $`|s-\tau|^{m/3}`$ sufficiently close to contact. The least order is [at least 26](HiddenEnergy.md). Its exact value is unknown.

Two further conclusions follow.

* If one body escapes at least linearly and the bounded pair keeps colliding, [the extra reading identifies the orbit itself](../ThreeBody/SpatialShortEndpoints.lean#L101). Only the reference orbit needs to meet those conditions.
* For any common error bound, [the two ends of a sufficiently short symmetric interval](../ThreeBody/SpatialShortEndpoints.lean#L50) preserve every decision guaranteed by continuous observation on that interval. The [sampling theorem](ThreeChoices.md) now applies to **all** histories fitting the exact order-16 record, even without a list supplied in advance.

## Check the proofs

After [setup](Verification.md), save this as `Review.lean`.

```lean
import ThreeBody.SpatialShortSparse
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries.Lift
#print Counts.Reads
#print Resolve.eight
#check Resolve.eight_bound
#print Counts.Covered
#check Counts.finite_orbits
#check Counts.smaller
#print Continuum.Profile
#print Continuum.Crowd
#check Continuum.continuum
#check Continuum.least_order
#print Resolve.Margin
#check Resolve.noisy
#check Resolve.optimal
#check Resolve.ends
#check Resolve.recurrent
#print axioms Counts.finite_orbits
#print axioms Continuum.continuum
#print axioms Continuum.least_order
#print axioms Resolve.eight_bound
#print axioms Resolve.optimal
#print axioms Resolve.recurrent
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialShortSparse
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialShortSparse
```

[All audited declarations](AuditFiniteOrbits.md) · [What one graph can identify](OneGraph.md) · [Related work](References.md)
