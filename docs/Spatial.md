# Following all three bodies through a collision

[Project](../README.md) · [Physical assumptions](../ThreeBody/SpatialFlight.lean#L26) · [Theorem](../ThreeBody/Spatial.lean#L35) · [Every audited step](AuditSpace.md) · [Background](References.md#continuing-through-two-body-collisions)

Give each of three point masses a position and a velocity in space. The starting positions must be distinct. They can lie on a line. No symmetry, bound on the energy or restriction on the direction of motion is needed.

**There is one longest motion under the collision rules below.** It runs forward and backward from the starting time. It includes the instant when two bodies meet. If the motion has a finite endpoint in either direction, all three bodies come together there. Nonzero angular momentum about the center of mass guarantees a motion for all time.

Lean checks [existence](../ThreeBody/Spatial.lean#L35) and [uniqueness](../ThreeBody/Spatial.lean#L40). The statement compares physical position curves, so the choice of hidden coordinates in the proof cannot decide which competitors count.

## Why positions survive when velocities fail

Consider a head-on encounter between bodies 1 and 2. Follow the distance between them, with zero on the clock at the instant of contact.

![The leading gap near collision has a vertical tangent on a physical clock and a horizontal tangent when time is cubic in a new parameter.](data/collision-clocks.svg)

Close to contact, cutting the time remaining by a factor of eight cuts the gap by a factor of about four. The average speed of approach over that last stretch roughly doubles. The gap has a precise limiting value of zero. **Neither body has a finite velocity at that instant.**

For a collision of bodies $`i,j`$ at time $`T`$, write $`r`$ for their separation. From either side,

```math
\lim_{t\to T}\frac{r(t)^3}{(t-T)^2}
  =\frac92\,G(m_i+m_j).
```

[Lean proves the limit and the loss of differentiability for each body](../ThreeBody/SpatialContactLaw.lean). The third mass can change where and when the encounter happens. It does not enter this leading coefficient. The figure plots the leading terms with constants scaled out. The exact curve away from the collision depends on the whole system.

## What counts as continuing the motion

Newton’s force law involves division by the square of the separation. At zero separation it cannot tell us what to do. A continuation needs a rule at that instant. Here are the conditions in [`Physical`](../ThreeBody/SpatialFlight.lean#L26) and [`Flight`](../ThreeBody/SpatialFlight.lean#L40).

* Positions are continuous on an open time interval containing the start. All three bodies never occupy one point **inside** that interval.
* Wherever all three positions are distinct, Newton’s equations hold. The [energy in the center-of-mass frame](../ThreeBody/PhysicalData.lean#L55) has one value throughout, including on the ordinary stretches before and after a collision.
* The center of mass and the body outside the colliding pair have ordinary derivatives through the collision. This rules out a sudden kick to either.
* Imagine an arrow from body 1 to body 2. Shrink or stretch it to unit length. Its direction just before contact must have the same limit as just after. The labels matter. Interchanging the two labels on exit reverses the arrow.

This is the usual same-direction continuation for point masses. It says nothing about how real stars merge, bounce or lose matter. In Lean the normalized zero vector is zero. Requiring a **unit** limit on the entire punctured neighborhood therefore also excludes an accumulation of contacts at an interior time. [Only finitely many contacts](../ThreeBody/SpatialEnds.lean#L27) occur on each closed time interval contained in the flight. There is no bound here on their number over the whole flight.

One can also **start at a two-body collision**. Supply the three positions, the velocity of the center of mass, the third body’s velocity, the internal energy and the limiting unit arrow. [All three choices of pair](../ThreeBody/SpatialBinaryStart.lean#L27) give a unique longest motion. The two singular velocities never appear as input.

## How the proof works

### 1. Give each pair a smooth coordinate

Use the three directed edges 12, 23 and 31. Represent each edge by a four-dimensional vector $`u_i`$ through a quadratic map $`Q`$. The key [identity](../ThreeBody/SpaceHopf.lean#L60) is $`\lVert Q(u_i)\rVert=\lVert u_i\rVert^2`$. Passing through zero in the new coordinate makes the physical separation vanish quadratically.

Three roots and their three momenta give 24 real coordinates. The [constraints](../ThreeBody/SpaceData.lean#L65) make the edges close, fix the energy, remove extra momentum components and keep the common momentum shift under control. [Every ordinary start has such coordinates](../ThreeBody/SpaceLift.lean#L25). Different choices that describe the same start give [the same physical motion and clock](../ThreeBody/SpatialChoice.lean#L75).

### 2. Slow the physical clock

Let $`r_i`$ be the three edge lengths, $`R`$ their sum and $`p`$ the lifted state. The [equations](../ThreeBody/SpatialScale.lean#L72) in an auxiliary parameter $`s`$ have the form

```math
\frac{dp}{ds}=\beta(p)F(p),\qquad
\frac{dt}{ds}=\beta(p)r_1r_2r_3,\qquad \beta(p)>0.
```

The factor $`\beta`$ keeps the rates of the coordinates, the physical clock and $`1/R`$ bounded in the new parameter. [The lifted motion exists for every real value of that parameter](../ThreeBody/SpatialGlobal.lean#L37). The [constraints persist](../ThreeBody/SpatialRun.lean#L20).

When just two bodies meet, [one root passes through zero with nonzero derivative](../ThreeBody/SpaceBinary.lean#L75). The physical clock pauses to second order in its rate, so elapsed time has a cubic leading term. It [remains strictly increasing](../ThreeBody/SpatialClock.lean#L54), even through the pause. Eliminating the auxiliary parameter gives the two-thirds power law above. The [ordinary Newton equations](../ThreeBody/SpatialInertial.lean#L38) and [contact conditions](../ThreeBody/SpatialBinary.lean) both follow.

### 3. Rule out a false stopping time

An infinite amount of auxiliary time might fit into a finite number of physical seconds. Why must all three bodies then meet?

* On a compact set of admissible states away from total collision, the clock [gains a positive minimum amount](../ThreeBody/SpatialGain.lean#L29) over one unit of auxiliary time. This works even for a step that starts at contact.
* Suppose the perimeter of the triangle stays above a positive lower bound. When a pair gets close, the third body stays far enough away that its acceleration is bounded. [Following it from the last entry into the close encounter](../ThreeBody/SpatialOutside.lean#L25) controls its momentum regardless of earlier encounters. The [weighted momentum identity](../ThreeBody/SpatialVariance.lean#L30) makes the shrinking distance compensate for the large velocities in the pair.
* On a finite physical interval those estimates [bound the size of the system](../ThreeBody/SpatialTrap.lean#L18) and keep the lifted state in a compact region. This contradicts the clock estimate. The perimeter must get arbitrarily small.
* A [monotone combination of radial motion and energy](../ThreeBody/SpatialVirial.lean#L57) prevents repeated recovery to a fixed size as the endpoint approaches. The perimeter [tends to zero](../ThreeBody/SpatialCollapse.lean#L69). The bodies all reach the moving center of mass in the limit. [Time reversal](../ThreeBody/SpatialTime.lean#L51) handles the other endpoint.

A total collision forces zero angular momentum. The [all-time conclusion](../ThreeBody/SpatialLifetime.lean#L49) follows immediately when angular momentum is nonzero. Zero angular momentum alone does not predict a collision. The [escaping family](AlmostSymmetric.md) gives counterexamples.

### 4. Compare every physical motion

Uniqueness for the new equations would still leave a question. Could some physical curve satisfy the stated conditions without coming from those equations?

Take any such curve. The proof first [derives uniform motion of its center](../ThreeBody/SpatialLine.lean#L45). On every ordinary stretch, [local uniqueness for Newton’s equations](../ThreeBody/SpatialOrdinary.lean#L60) identifies the lifted motion up to each endpoint. At contact the limiting direction and the derivative of the remaining body [identify the same collision data from either side](../ThreeBody/SpatialIdentify.lean#L49). The [two sides join](../ThreeBody/SpatialJoin.lean#L33). Agreement on overlapping intervals then [gives a single lifted motion](../ThreeBody/SpatialTrace.lean#L61) for the entire curve.

This proves [maximality in physical time](../ThreeBody/SpatialExtension.lean#L66). Every admissible competitor with the same start has a time interval contained in the one constructed here and agrees with it everywhere on that interval.

## Getting positions at a chosen time

[One series gives positions for the entire flight](Series.md), including at every two-body collision. A finite test puts a bound on the error. With nonzero angular momentum that test can succeed for any requested time. For zero angular momentum a passing test guarantees that the requested time lies inside the flight.

## What remains open here

The result establishes which path to follow under the stated binary rule and what a finite endpoint means. It leaves three separate problems.

1. Given a zero-angular-momentum start, decide whether its physical clock has a finite endpoint. [Some classes have exact tests](StartingData.md).
2. For an unfamiliar system, guarantee how much computation will put the positions at a requested physical time within a chosen error. The [collision and seven-pass calculations](Motion.md) test particular inputs.
3. Supply a physical rule if a continuation through **total** collision is desired. None is built into this theorem.

[Sundman, Heggie and other authors](References.md#continuing-through-two-body-collisions) established essential results on these questions. The formalization gives a way to inspect the hypotheses and check the deduction step by step. Priority and the comparison with other collision models require mathematical review.
