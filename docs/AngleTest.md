# When does one more derivative separate two orbits?

[Decision](#the-decision) · [Calculation](#the-six-coefficients) · [Example](#an-example-with-a-flat-size-graph) · [Proof](#why-the-angle-matters) · [Lean](#check-the-proof) · [Audit](AuditAngleTest.md)

Suppose you have a graph of how spread out three bodies are. Two known quantities, the energy and angular momentum magnitude, narrow the possibilities to [at most two orbits](TwoOrbits.md) when you read the graph through order 16 at a collision. You have no mass measurements. **Can the next derivative tell the orbits apart?**

Draw a line through the two bodies about to meet. Draw a second line from their center of mass to the third body. Call the angle between the lines $`\theta`$. At the instant of collision use the limiting direction of the first line.

**If two distinct orbits still fit, order 17 separates them exactly when $`\cos^2\theta`$ is changing at that instant.** The graph itself and the two known quantities let you [check the condition](#the-six-coefficients). You never have to see the lines.

## The decision

Let $`I(t)`$ be the moment of inertia about the center of mass. At a binary collision at time $`\tau`$, use the clock $`t=\tau+u^3`$. An [order-16 record](SharpOrders.md#what-an-order-means) includes the value and all derivatives through order 16 of $`I(\tau+u^3)`$ at zero. The derivative of the **squared cosine** is measured in ordinary physical time.

| What the geometry does at the collision | What the size graph determines |
| --- | --- |
| $`\cos^2\theta`$ is changing and is at least $`1/3`$ | [Order 15 already gives one orbit](../ThreeBody/SpatialSweepTest.lean#L68). |
| $`\cos^2\theta`$ is changing and is below $`1/3`$ | [Order 17 gives one orbit](../ThreeBody/SpatialSweepTest.lean#L73). |
| $`\cos^2\theta`$ has zero derivative | [Order 17 leaves the order-16 list unchanged](../ThreeBody/SpatialSweepTest.lean#L62). The list may already have a single entry. |

[Both orders are sharp for their respective ranges](SharpAngles.md). If two different orbits fit through 16 and the [next derivative separates them](../ThreeBody/SpatialSweepTest.lean#L80), the second row must apply.

A change in the overall size and a change in this angle are different measurements. For example, the third body can move across the line of sight while the graph of $`I(t)`$ has [zero slope](#an-example-with-a-flat-size-graph). Conversely, the third body can move directly away while keeping the angle fixed. With [zero angular momentum](../ThreeBody/SpatialSweepDecision.lean#L78), every order-16 tie survives. There are [exactly two escaping orbits](../ThreeBody/SpatialSweepTwins.lean#L65) giving one particular order-17 record, even if no conserved quantities are supplied.

[Two more orbits](CollisionData.md) agree through order 19 with the same nonzero angular momentum vector. Their squared cosine is stationary at the collision. The first difference is at order 20.

In [two examples with a larger mass contrast](LongMatch.md) the first difference comes at order 24. The error needed to tell the two predictions apart scales as the eighth power of the time from contact.

### What counts as one orbit?

The result covers ordinary launches of three positive point masses in three dimensions. Each rival must exist at the same date. Its masses, gravity constant, labels and even the identity of the colliding pair can be unknown. Matching the graph [forces a collision on the rival](../ThreeBody/SpatialDoubleTrial.lean#L97).

A unique [orbit](../ThreeBody/SpatialSignalStart.lean#L30) includes the starting positions and velocities, the whole motion and its maximal time interval under binary regularization. We ignore relabeling, translations, rotations, reflections and uniform changes of velocity. If the gravitational constant is unspecified there is [one freedom to rescale](OneGraph.md). Fixing gravity removes it.

The theorem uses exact derivatives. It gives no error tolerance for observations and no guarantee that a particular launch will collide. It does not continue a solution through triple collapse.

## The six coefficients

Write $`J_n`$ for the coefficient of $`u^n`$, so the measured derivative is divided by $`n!`$. Use the centered energy $`E`$ and **squared** angular momentum $`S`$. Only $`J_0,J_3,J_4,J_6,J_{10},J_{13}`$ enter the test.

```math
\begin{aligned}p&=\frac{J_3}{2J_0},\\ B&=\frac{(J_3/2)^2+S}{2J_0},\\ a&=\frac{9}{4J_4}(J_6-E-B).\end{aligned}
```

The two numbers to check are

```math
\begin{aligned}T&=\frac{35}{4}\left(\frac{J_{10}}{J_4}+\frac{a^3}{63}\right),\\ W&=\frac12\left(pT+\frac{91J_{13}}{18J_4}\right).\end{aligned}
```

[Lean proves](../ThreeBody/SpatialSweepTest.lean#L55) that $`W\ne0`$ means the squared cosine is changing, and $`T\ge0`$ means it is at least one third. The six numbers let you select the applicable row. To identify an orbit, use all coefficients through the order specified by that row.

The formulas follow from [Newton's equations in the collision clock](../ThreeBody/SpaceFlyoutCoulombImpactRowPhysical.lean#L63), the [individual coefficients](../ThreeBody/SpaceFlyoutCoulombImpactRowReadings.lean#L45) and the [energy and angular momentum identities](../ThreeBody/SpatialSweepReadings.lean#L43). The calculation of $`T,W`$ is [short](../ThreeBody/SpatialSweepScanner.lean#L42).

### An example with a flat size graph

Take three unit masses and gravity equal to one. At collision let the vector from the pair to the third body be $`(1,0,0)`$ and its velocity $`(0,1,0)`$. Let the limiting pair direction be $`(3/5,4/5,0)`$. Choose zero limiting internal energy for the pair. The [realization theorem](../ThreeBody/SpatialRayRealization.lean#L54) allows these contact data.

Here $`E=-5/3`$, $`S=4/9`$ and $`L=9^{2/3}/2`$. Substitution gives

```math
\begin{aligned}J_0&=2/3,&J_3&=0,\\ J_4&=L,&J_6&=-4/3,\\ J_{10}&=8L/875,&J_{13}&=432L/2275.\end{aligned}
```

Thus $`p=0`$, $`B=1/3`$ and $`a=0`$. The test gives $`T=2/25`$ and $`W=12/25`$. Both are positive, so order 15 identifies the orbit, even against rivals with different masses. The geometry gives the same check directly. The cosine is $`3/5`$ and its rate is $`4/5`$. This substitution illustrates the general proof.

## Why the angle matters

Let $`R`$ be the distance from the pair's center of mass to the third body, whose mass is $`m`$. Write $`A=Gm/R^3>0`$ and $`z=\cos\theta`$. The formulas above yield

```math
T=A(3z^2-1),\qquad W=Az\dot z.
```

The [pair direction has zero first derivative at the collision](../ThreeBody/SpaceFlyoutCoulombImpactUnfold.lean#L56). The third body's motion can still change the angle. The [derivative of the squared cosine](../ThreeBody/SpatialSweepAngle.lean#L48) is $`2W/A`$.

Order 16 has already fixed the first few terms describing how the third body's gravity varies across the pair. [Order 17 compares the rates of the fourth terms](../ThreeBody/SpaceFlyoutCoulombImpactRowSeventeen.lean#L63). Removing the contribution of the changing distance leaves an angular part proportional to $`z\dot z`$. If $`W=0`$, this part vanishes in both systems.

For $`W\ne0`$, suppose two candidates have different strengths $`A_1,A_2`$.

* For $`T\ge0`$, equality of the third terms and their rates would [force](../ThreeBody/SpatialSweepRigidity.lean#L41) $`8A_1A_2+20T(A_1+A_2)+5T^2=0`$ unless both inner pairs have equal masses. The left side is positive. When both pairs are balanced their mass ratios [already agree](../ThreeBody/SpatialSweepRatio.lean#L61).
* For $`T\le0`$, equality of the fourth terms and their rates would [force](../ThreeBody/SpatialSweepRigidity.lean#L61) $`4A_1A_2-14T(A_1+A_2)-5T^2=0`$. Again the left side is positive, since $`T\ge-A_i`$.

This leaves one strength and [one mass ratio](../ThreeBody/SpatialSweepContact.lean#L58). At order 16 that [fixes the whole orbit](../ThreeBody/SpatialDoubleRecover.lean). In the first case the angular change also rules out the last [fixed-mass ambiguities at order 15](../ThreeBody/SpatialSweepRatio.lean#L44).

## Check the proof

Run `lake build ThreeBody.SpatialSweepTest` with the [pinned toolchain](Verification.md). Save the following as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpatialSweepTest
open ThreeBody.Space.Tidal
open LongRange.Impact
open Double
#print Trial.matched
#print Trial.Identified
#print Trial.angularTest
#check Trial.observed_angle
#check Trial.separates
#check Trial.identified_iff
#check Trial.unique_high
#check Trial.unique_sweep
#check Magic.sharp17
#check Magic.sharp17_free
#print axioms Trial.separates
#print axioms Trial.unique_high
#print axioms Trial.unique_sweep
#print axioms Magic.sharp17_free
```

Inspect [the collision model](../ThreeBody/SpatialDoubleTrial.lean#L38), [the exact order-17 comparison](../ThreeBody/SpatialSweepCompare.lean#L70), [the change of scale](../ThreeBody/SpatialSweepLift.lean) and [the full declaration list](AuditAngleTest.md). The recorded energy and angular momentum are constraints on candidates. At nonzero size slope, [either one suffices for uniqueness](../ThreeBody/SpatialSweepDecision.lean#L69) under the corresponding angle condition, and the [sign test](../ThreeBody/SpatialDoubleFree.lean#L41) can make both unnecessary.
