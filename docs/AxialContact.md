# What one collision reveals about three unequal masses

[The theorem](../ThreeBody/SpatialAxialEvent.lean#L57) · [Worked example](#three-different-masses) · [Why seven can fail](#why-the-eighth-reading-matters) · [Audit](AuditAxialContact.md)

Imagine two bodies heading for a collision. One weighs more than the other. From a third body, which one would you see in front just before they meet?

The first seven measurements from the system’s size graph can miss that distinction. **Lean proves that two real motions can agree on all seven at their first collision, then disagree on the eighth.** This happens even with the same masses, energy and collision time, and even when both motions eventually separate into an escaping body and a pair that keep colliding.

Under the conditions below, eight exact measurements at one collision determine **all three masses and the entire motion** up to the stated freedoms. You need no other encounters. The measurements are values and limits from the graph near the collision. Eight ordinary snapshots would give different information.

## Three different masses

In units with $`G=1`$, put three bodies on the x-axis. All other position and velocity components are zero.

| Body | Mass | Starting position | Starting velocity |
| --- | ---: | ---: | ---: |
| A | 3 | 5 | 4 |
| B | 4 | 0 | 0 |
| C | 5 | 1 | 0 |

A heads away from the others. C lies between A and B. This launch uses the same masses as the [Burrau problem](Burrau.md), with different positions and velocities.

**Lean proves** that A escapes and the distance between B and C stays bounded. [Every open interval of length 4/3](../ThreeBody/SpatialAxialWindow.lean#L63) starting at time zero or later contains a collision of B and C. Any one of their future collisions identifies the whole orbit from the eight quantities.

The [proof from the starting data](../ThreeBody/SpatialAxialExample.lean#L73) bounds the distance between B and C by $`6/5`$ and [keeps A at least 7/2 away](../ThreeBody/SpatialAxialWindow.lean) from each partner. Between collisions the inward acceleration of the gap is at least $`11/2`$. If the gap stayed positive for $`4/3`$ time units, [its midpoint value](../ThreeBody/SpaceFlyoutRepeated.lean#L28) would be at least $`11/9`$, exceeding the bound.

**An independent interval calculation** puts the first contact at about $`0.371006801528169`$. It extracts all eight quantities from the clock and the moment of inertia, then solves the equations for a collision on the axis. With gravity fixed, it recovers 3 for the outside body, 5 for the nearer partner and 4 for the farther one. The proof of uniqueness among spatial motions is in Lean. The decimal time comes from [Python](#reproduce-the-calculation).

## What the eight readings determine

Use Newtonian point masses in three-dimensional space, with [the regularized continuation](Spatial.md) through isolated binary collisions. Both motions start at three separate positions. The clock and the observation time are shared.

We observe only the moment of inertia $`I`$ about the center of mass. At the collision time $`\tau`$, take $`I(\tau)`$, half its derivative, [five limits from nearby values of the second derivative](LateWeights.md#the-seven-quantities), and [one more limit](OneGraph.md#how-to-define-the-eighth-quantity-from-the-graph). The second derivative itself diverges there.

Call the outside mass $`a`$ and the colliding masses $`b,c`$. Only the true motion has to satisfy the following [hypotheses](../ThreeBody/SpatialAxialMeasure.lean#L35).

1. **Direction.** As the pair meet, the line through them approaches the line joining their collision point to A. The velocity of A relative to the pair can have a transverse component.
2. **Slope.** The derivative of $`I`$ at the collision is nonzero.
3. **Energy sign.** The internal energy of the pair is zero or passes [one of two sign tests](#the-sign-test).
4. **Mass ratios.** Either condition below suffices. The first uses a convenient number just below the [exact cutoff](AxialThreshold.md#the-exact-boundary).

```math
\begin{aligned}q&=\frac{b+c}{a},&u&=\frac{bc}{(b+c)^2},\\q&\le 6.719&\text{or}\quad 3q(1-36u)&\le16.\end{aligned}
```

The second condition holds whenever the heavier partner weighs [at most 33 times](../ThreeBody/SpatialAxialTest.lean#L49) as much as the lighter partner, regardless of the outside mass.

If we know only the total mass ratio $`q`$, the [largest value that works for every split](AxialThreshold.md) is about 6.71934806. For every larger value, two different escaping systems can give the same eight readings. At least one of them meets the first three conditions above. The second mass test still covers many individual systems above that cutoff.

The competing motion can have different masses and gravity. It need only exist at the observation time and give the same readings. [The proof](../ThreeBody/SpatialAxialResolve.lean) deduces that it has a binary collision and determines how to line up the labels. The same choices of names, translation, common velocity, rotation or reflection work for the full lifetime. If gravity is unknown, multiplying all lengths and speeds by $`s>0`$, masses by $`s^{-2}`$ and gravity by $`s^5`$ preserves the data.

## Why the eighth reading matters

For **any unequal pair** and any positive outside mass and gravity, [the paired example theorem](../ThreeBody/SpatialRaySharp.lean#L67) gives two ordinary launches with a first binary collision on the same date. The date can be any sufficiently small positive number. Both motions have the same energy. Both are on a line. In each, A escapes at least linearly, while B and C remain a bounded distance apart and collide arbitrarily late.

At the shared collision the partners approach in opposite orders. The first seven readings agree exactly. The eighth separates them. For masses passing the test above, each eight-number reading singles out its orbit among **all** admissible competitors.

This is a lower bound for this particular sequence of readings. It leaves open whether a different choice of seven quantities would work. When the masses, gravity and energy are given, [one collision at any angle](AnyContact.md) suffices with enough higher derivatives.

When the readings are taken in [increasing order on the cubic clock](SharpOrders.md#what-an-order-means), Lean gives a complete answer for this class of collisions. [Order 12 or 14](SharpOrders.md#when-the-masses-are-unknown) suffices, depending on the range of masses. The [all-angle count](TwoOrbits.md) allows up to two orbits with energy and angular momentum supplied.

How do we know both motions exist? The [realization theorem](../ThreeBody/SpatialRayRealization.lean#L54) permits any positive masses and gravity, any energy, any nonzero displacement of A from the collision, any relative velocity of A and any unit direction for the colliding edge. It places that contact a short time after a regular launch, with no earlier encounters. The paired examples choose the two opposite directions and [verify the escape inequalities](../ThreeBody/SpatialRayEscape.lean) at contact.

## How the proof rules out a tilted alternative

Let $`Y`$ point from the pair’s center of mass to A at contact. Let $`d`$ be the limiting unit vector from B to C. Write $`z=Y\cdot d/\|Y\|`$, so the true contact has $`z^2=1`$. Keep the notation $`q,u`$ above. Set $`m=(b-c)/(b+c)`$ and $`w=qu`$.

After the energy sign is fixed, the readings determine two dimensionless quantities. The [signed expression](../ThreeBody/SpatialAxialDirection.lean#L57) uses the eighth reading.

```math
\begin{aligned}C&=\frac{3z^2-1}{1+q},\\S&=wmz\left(5C-\frac4{1+q}\right).\end{aligned}
```

Reversing the direction changes the sign of $`S`$. The harder issue is that an entirely different mass ratio and a tilted line might compensate for each other.

Suppose a second explanation has pair-to-outside mass ratio $`p`$. Matching $`C`$ forces $`p\le q`$. If $`p<q`$, put $`v=w'/w`$ and $`l=(q-p)/(1+p)`$, where primes refer to the other explanation. Matching the leading coefficient and the exterior field gives

```math
\begin{aligned}0& < v<1,&l&=q(1-v^3),\\v^2u'&=u(1+l),& (m')^2& < m^2.\end{aligned}
```

Squaring the equality of the two signed expressions would require

```math
v^2(m')^2(3+l)(3-2l)^2=27(1+l)m^2.
```

The [two mass tests](../ThreeBody/SpatialAxialTest.lean#L65) each force the left side to be smaller. One bounds the angular factor alone using [exact polynomial identities on six intervals](../ThreeBody/SpatialAxialPolynomial.lean). The other also uses how much the mass imbalance must decrease. Thus [the mass ratio agrees](../ThreeBody/SpatialAxialRatio.lean#L66), and the remaining steps recover the masses and the signed direction. For equal partners, exchanging them is an allowed change of names.

### The sign test

At contact write $`I=I(\tau)`$, $`U=Ga(b+c)/\|Y\|`$, $`J`$ for total angular momentum magnitude, $`h`$ for the pair’s internal energy and $`\eta`$ for the leading coefficient. One of the following suffices.

```math
\begin{gathered}h=0,\qquad J^2+\frac{18hI}{5}<0,\\\text{or}\qquad \frac{18\eta U}{I}\le\frac{8|h|^3}{75}.\end{gathered}
```

The [first inequality](../ThreeBody/SpaceFlyoutCoulombImpactSign.lean#L61) makes the other energy choice predict a negative squared angular momentum. Under the last inequality, the wrong energy sign would put the angular contrast outside its physical range. For the [launch on a line](../ThreeBody/SpatialAxialLine.lean#L63), the angular momentum vanishes and the internal energy stays negative at later collisions.

## Reproduce the calculation

From the repository root, build `ThreeBody.SpatialRaySharp` with Lake. Save this block as `Contact.lean` and run `lake env lean Contact.lean`.

```lean
import ThreeBody.SpatialRaySharp
open ThreeBody.Space.Tidal.LongRange.Impact
#print AxialEvent
#print EightAlone
#print Fork.Case
#print axioms AxialEvent.alone
#print axioms Axial.Trial.eight_example
#print axioms Fork.realize
#print axioms Fork.seven_short
```

For [the independent check](../checks/research/axial_record.py), use Python 3.12 and `python-flint==0.9.0` in a virtual environment.

```sh
python3 -B checks/research/axial_record.py
```

The script uses a regular time coordinate and interval bounds on every step. The two runs use Taylor degrees 72 and 90 with 40 and 56 steps per unit of regular time. They bracket the first collision in 30 and 42 steps. Reversing the partner order in the local data changes the signed residual from about $`-13.39979`$ to $`+13.39979`$. The intervals overlap for the first seven quantities. The proof of exact agreement in the [constructed examples](../ThreeBody/SpatialRaySharp.lean#L67) is separate.

The theorem requires exact limits. How accurately they can be estimated from noisy observations remains open. It also leaves open a general method for classifying the future of an arbitrary launch.
