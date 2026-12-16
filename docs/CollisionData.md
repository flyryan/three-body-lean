# Which collision records are physically possible?

[Example](#two-orbits-through-order-19) · [Test](#a-test-for-any-record-through-order-20) · [Construction](#from-numbers-to-motion) · [Lean and Python](#check-the-result)

Imagine weighing three bodies by watching a single graph of how spread out they are. At one instant two bodies collide. You can measure the graph in extraordinary detail on both sides of that instant. You even know the total energy and angular momentum.

**Two very different sets of masses can still fit.** In this example the heaviest body outweighs the lightest by nearly 14 to 1 in one system and less than 2 to 1 in the other. Their size graphs agree through order 19. [Order 20 identifies each orbit uniquely](../ThreeBody/SpatialLiftCount.lean#L81).

There is a more general question behind that example. Given a list of numbers, how do we know whether any motion under gravity could produce it? [Lean proves a test in eleven real variables](../ThreeBody/SpatialLiftCriterion.lean#L81). It works at any angle, including head-on approaches, and allows zero angular momentum.

The formulas on this page go through order 20. The [general test](AllOrders.md#could-any-collision-produce-these-numbers) works to any order and allows missing entries. [Try the calculation](AllOrders.md#try-three-equal-masses) with three equal masses.

## Two orbits through order 19

Measure size by the moment of inertia $`I(t)`$ about the center of mass. At the collision time $`\tau`$ use the signed cube-root clock $`t=\tau+u^3`$. The graph in this clock has an ordinary Taylor series. Write $`J_n`$ for the coefficient of $`u^n`$. An order-19 record starts at $`J_0`$ and ends at $`J_{19}`$.

Here are the masses rounded to six decimal places with gravity $`G=1`$. Bodies B and C collide.

| Body | First system | Second system |
| --- | ---: | ---: |
| A | 0.250789 | 0.458584 |
| B | 1.955822 | 0.639678 |
| C | 0.140422 | 0.332309 |

The proof uses [exact algebraic numbers](../ThreeBody/SpaceFlyoutCoulombImpactTiltSeed.lean#L38). For **any** prescribed $`G>0`$ we can choose two triples and start both systems with all bodies apart. For every sufficiently small positive $`\tau`$ we can arrange their first collisions at exactly that time. Both motions exist for all past and future times with binary collisions regularized. The two have the same positive energy and the same nonzero angular momentum **vector**.

Both graphs have size one and zero slope at collision. The third body moves across the line of sight in a direction perpendicular to the plane formed by that line and the limiting pair direction. Both systems have $`\cos^2\theta=1/3`$ in the [angle test](AngleTest.md). The [exact agreement](../ThreeBody/SpaceFlyoutCoulombImpactTiltAgreement.lean#L70) includes all the odd coefficients through 19.

[At most two orbits](TwoOrbits.md) can fit an order-16 record with the specified centered energy and angular momentum magnitude. These two still fit at 19. Their next coefficients differ, so each order-20 record leaves just one orbit. This count allows other labels, other masses and even other gravity constants, with [the usual changes of frame and scale](AngleTest.md#what-counts-as-one-orbit) counted as the same orbit.

### How small is the difference?

Write $`\Delta I=I_1-I_2`$. In physical time, on either side of the collision,

```math
\lim_{t\to\tau}\frac{\Delta I(t)}{|t-\tau|^{20/3}}=c,
```

where [Lean bounds the coefficient](../ThreeBody/SpaceFlyoutCoulombImpactTiltAgreement.lean#L42) by $`0.00034263<c<0.00034264`$. The same strict bounds hold for the ratio [sufficiently close to the collision](../ThreeBody/SpaceFlyoutCoulombImpactTiltLimit.lean#L75). Getting ten times closer makes the leading difference about 4.6 million times smaller.

**The required order can be even higher.** In [two other examples](LongMatch.md) order 23 still leaves two orbits with the same energy and angular momentum. Order 24 distinguishes them. The [separate calculation for known masses](SizeRecords.md#when-two-bodies-meet) addresses a different question. For [collisions where the squared cosine is changing](SharpAngles.md), the least order is 17.

## A test for any record through order 20

Given $`J_0,\ldots,J_n`$ for $`n\le20`$, ask if there is a choice of the eleven numbers below that satisfies all the tests. If energy or angular momentum is known, include the corresponding equation.

* $`I,\Lambda`$ are the size at collision and the positive coefficient of $`u^4`$.
* $`z,p,y,V`$ describe the angle and the third body's velocity.
* $`a`$ sets the pair's limiting internal energy, $`5\Lambda a/9`$.
* $`g,h,w,r`$ describe the strength of gravity and the mass split within the pair.

First impose the [mass and geometry conditions](../ThreeBody/SpatialLiftConditions.lean#L43).

```math
\begin{aligned} I&>0,\quad\Lambda>0,\quad g>h>0,\\ Igr&=\Lambda h,\\ 4(w^2+4r)^3&=81(g-h)^2,\\ z^2&\le1,\qquad p^2\le V,\\ (y-pz)^2&\le(1-z^2)(V-p^2).\end{aligned}
```

Then equate each supplied number to its [polynomial in those variables](../ThreeBody/SpaceFlyoutCoulombImpactRowMap.lean#L37). For example, the first few equations are

```math
\begin{aligned}J_0&=I,\quad J_1=J_2=J_5=0,\\ J_3&=2Ip,\quad J_4=\Lambda,\\ J_6&=I(V-g)+\Lambda a,\\ J_7&=0,\quad J_8=\Lambda a^2/28.\end{aligned}
```

The optional centered energy and squared angular momentum are

```math
\begin{aligned}E&=5\Lambda a/9+IV/2-Ig,\\ S&=I^2(V-p^2).\end{aligned}
```

For instance, a negative $`J_8`$ rules out a collision immediately. Even a list passing all these early checks can fail at a later coefficient. Only a **single common solution** to the equations through the requested order will do.

### Exactly what the test guarantees

* [Necessity](../ThreeBody/SpatialLiftCriterion.lean#L56). Every actual binary collision of a motion from an ordinary launch gives a solution of the equations. The collision need not be its first.
* [Sufficiency](../ThreeBody/SpatialLiftCriterion.lean#L67). For every positive $`G`$, a solution gives fixed masses and ordinary launches realizing the record at every sufficiently short positive time to first contact. The starting positions and velocities may depend on the chosen time.

Equivalently, [some first collision produces the record if and only if the test passes](../ThreeBody/SpatialLiftCriterion.lean#L93). A prescribed long wait until the collision would require additional information. The theorem gives a finite system of equations and inequalities. It supplies no general fast algorithm for solving them or estimating derivatives from noisy measurements.

## From numbers to motion

Let $`x`$ point from the pair's center of mass to A, let $`R=\|x\|`$ and let $`Y`$ be the relative velocity there. Let $`d`$ be the limiting unit direction of the pair. The [four geometric entries](../ThreeBody/SpaceFlyoutCoulombImpactRowInput.lean#L54) are

```math
\begin{aligned}z&=x\cdot d/R,&p&=x\cdot Y/R^2,\\ y&=Y\cdot d/R,&V&=\|Y\|^2/R^2.\end{aligned}
```

The last inequality in the test says the part of the velocity perpendicular to $`x`$ has enough length to account for its measured projection. [Lean constructs three vectors with those dot products](../ThreeBody/SpatialLiftGeometry.lean#L46), even on the boundary where $`V=p^2`$.

Write $`M`$ for the total mass and $`m_A`$ for the mass of the third body. Then $`g=GM/R^3`$ and $`h=Gm_A/R^3`$. To recover the masses at a chosen $`G`$, take the positive roots

```math
R^5=\frac{IGg}{h(g-h)},\qquad k^2=w^2+4r.
```

This gives $`m_A=hR^3/G`$ and $`m_B+m_C=(g-h)R^3/G`$. The fractions of the pair mass are $`(1+w/k)/2`$ and $`(1-w/k)/2`$. [Both are positive](../ThreeBody/SpatialLiftConditions.lean#L68).

The key step is to [construct a real motion](../ThreeBody/SpatialLiftLaunch.lean#L49) from these numbers. The proof then [computes its coefficients from Newton's equations](../ThreeBody/SpaceFlyoutCoulombImpactRowMap.lean#L105). With $`V>p^2`$, the angular momentum is nonzero and the [regularized motion exists for all time](../ThreeBody/SpatialLiftLaunch.lean#L69). The test makes no such promise for zero angular momentum.

## Check the result

Run `lake build ThreeBody.SpatialLiftCount` with the [pinned toolchain](Verification.md). Save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpatialLiftCount
open ThreeBody.Space.Tidal
open LongRange.Impact
open ContactSeries
open Lift
#print Possible
#print Feasible
#print Realized
#check of_record
#check Feasible.launch
#check criterion
#check exists_iff
#print Tilted.RunAt
#print Tilted.Difference
#print SplitAt
#check Pair.nineteen
#print axioms criterion
#print axioms Pair.nineteen
```

Run `python3 -B checks/research/impact_masses.py` for an [independent series calculation](../checks/research/impact_masses.py). It checks the two sets of collision parameters and the exact signed difference at order 20 using algebraic arithmetic. It chooses unit outer radius for each system. The [mass construction](../ThreeBody/SpatialLiftMasses.lean#L64) gives the conversion to a common gravity constant used in the table.

For a review, check the [definitions of a candidate and its measurements](../ThreeBody/SpatialDoubleTrial.lean#L40), the [domain and quantifiers in the test](../ThreeBody/SpatialLiftCriterion.lean#L44), the [count after a first difference](../ThreeBody/SpatialLiftCount.lean#L52) and the [full declaration list](AuditCollisionData.md).
