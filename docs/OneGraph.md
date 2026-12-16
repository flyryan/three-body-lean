# Reconstructing the motion from one size graph

[Main theorem](../ThreeBody/SpatialImprintRecurrent.lean#L79) · [Finite derivatives](../ThreeBody/SpatialImprintFull.lean#L30) · [Worked example](#an-observation-window-you-can-predict) · [Independent calculation](#check-the-first-collision-numerically) · [Lean audit](AuditOneGraph.md)

Imagine watching three bodies through an instrument that records just one number, the moment of inertia. A heavy body far from the center contributes a lot to that number. A light body nearby contributes very little. The instrument gives no directions and no separate distances. Could a completely different orbit produce exactly the same graph?

**For the following class of motions, the graph determines the orbit.** One body recedes at least linearly. The other two stay within a bounded distance of each other and collide at arbitrarily late times. Their masses can differ.

The result includes a concrete example where **one collision suffices**. The first encounter in that example is at about time 3.262, according to an [independent numerical calculation](#check-the-first-collision-numerically). Lean proves an observation window directly from the starting data. A [second example with three different masses](AxialContact.md#three-different-masses) uses the eighth reading.

What if all eight readings agree at one collision? [Two separate escaping systems](AxialThreshold.md) can do that, even with the same gravity and energy. Here the whole graph contains more information than the eight readings.

If the masses, gravity and energy are known, [a single binary collision at any angle](AnyContact.md) suffices. It can occur anywhere in the lifetime. No escape or later collision is required. See the [sharp orders for one collision](SharpOrders.md), including two ranges of angles where the masses can also be recovered.

Even two escaping histories can [agree through order 17 at a single collision](AngleTest.md#the-decision). In [other systems](LongMatch.md), two orbits with the same energy and angular momentum vector agree through 23. Each of these finite records gives less information than the exact graph on an interval.

## What the theorem says

Take any positive masses and gravity in three-dimensional Newtonian space. Start at three distinct positions. At an isolated two-body collision use the [specified continuation](Spatial.md). The record is

```math
I(t)=\sum_{i=1}^3 m_i\|q_i(t)-q_{\rm cm}(t)\|^2.
```

Only the first orbit must satisfy the escape and collision assumptions above. Compare it with **any** second physical solution starting at three distinct positions. Its masses, gravity, initial state and subsequent behavior may all be unknown.

With the same physical clock, each row gives a separate [necessary and sufficient condition](../ThreeBody/SpatialImprintFull.lean) for the two motions to agree up to the freedoms below.

| Data to compare | Where the comparison is made |
| --- | --- |
| [The size graph](../ThreeBody/SpatialImprintRecurrent.lean#L79) | The second system lives for all sufficiently late times and the two values agree at every such time. |
| [Eight exact quantities per contact](../ThreeBody/SpatialImprintFull.lean#L64) | There are matches at arbitrarily late collision dates. Both motions are observed on the same dates. Some contacts may be skipped. |
| [Samples of size alone](../ThreeBody/SpatialImprintFull.lean#L46) | They agree at distinct dates accumulating at a time inside both lifetimes. That time may itself be a binary collision. |
| [The value and a finite list of derivatives](../ThreeBody/SpatialImprintFull.lean#L30) | Compare at one common time when both solutions are collision-free, including the launch. One finite order works uniformly. Its smallest value remains open. |

**What can change?** Permute the names of the bodies, choose a different origin, add a constant velocity to the entire system and apply a rotation or reflection. Use the same choices for all times. If gravity is free, there is also the [scale ambiguity](LateWeights.md#what-counts-as-the-same-motion). Multiply all distances and speeds by $`s>0`$, all masses by $`s^{-2}`$ and gravity by $`s^5`$. Known gravity forces $`s=1`$. No total mass is required.

**What has to agree?** With one such choice, the [positions and velocities at the start](../ThreeBody/SpatialSignalStart.lean#L25), the entire position history including binary contacts, and the full interval of existence agree. The graph determines the energy and angular momentum magnitude even if gravity is unknown. A single fixed choice of labels and frame matters. Allowing a new rotation at every instant could conceal real differences in velocity.

With [different clock origins](../ThreeBody/SpatialImprintRecurrent.lean#L38), arbitrarily late pairs of matching eight-quantity observations suffice to align the centered motions relative to a matched contact. The synchronized theorem above compares the actual starting states at time zero.

## Why the eighth quantity helps

**With arbitrarily late collisions during escape**, [seven readings per contact](LateWeights.md#the-seven-quantities) recover the masses up to scale, energy, angular momentum magnitude and some information about the angle. They involve a squared directional projection. [Two actual launches](AxialContact.md#why-the-eighth-reading-matters) agree on the seven readings at their first collision and differ on which partner approaches from which side.

Call the colliding masses $`b,c`$ and the outside mass $`a`$. Let $`Y`$ point from the center of the pair to the outside body, $`R=\|Y\|`$, and $`d`$ be the limiting unit direction from B to C. Write $`z=Y\cdot d/R`$. A term in the [eighth quantity](../ThreeBody/SpaceFlyoutCoulombImpactSixLimits.lean#L33) is proportional to

```math
\chi=\frac{Ga}{R^4}\frac{b-c}{b+c}\,\frac{5z^3-3z}{2}.
```

Keeping the labels fixed and reversing the direction of the pair reverses this term. If the partners are equal, exchanging them is already an allowed relabelling. For unequal masses the [recurrence theorem](Recurrence.md) puts the late encounters on a line, so $`z=\pm1`$. The factor is then nonzero and [removes the sign ambiguity](../ThreeBody/SpaceFlyoutCoulombImpactReconstruct.lean#L53).

### How to define the eighth quantity from the graph

Use the [notation for the first seven](LateWeights.md#the-seven-quantities). Put $`u=t-\tau`$, where $`\tau`$ is the collision time. At nearby regular times form

```math
\begin{aligned}y&=I''(t)/2-\gamma u-\beta,\\ B&=(u^2y^3/\eta-1)y^2,\\ \xi&=\lim_{u\to0}\big((B-\delta)y-\sigma\big)y.\end{aligned}
```

The [definition](../ThreeBody/SpaceFlyoutCoulombImpactSixth.lean#L35) uses only the scalar graph. Its interpretation involves the motion. For the internal energy $`h`$, the tidal coefficient $`T=Ga(3z^2-1)/R^3`$, and the [curvature term](../ThreeBody/SpaceFlyoutCoulombImpactExteriorCubic.lean) $`K`$ from the outside position and velocity, Lean proves

```math
\begin{aligned}\xi={}&\frac32\eta K+\frac{3141}{67375}h^4\\&+\frac{162}{55}\eta hT+\frac{135}{11}\eta Gbc\,\chi.\end{aligned}
```

The [other terms agree](../ThreeBody/SpaceFlyoutCoulombImpactShapeGram.lean#L68) after the masses and collision state data from the seven quantities have been matched. There is no universal claim that this eighth quantity identifies the direction at an arbitrary tilted collision. The factor $`5z^3-3z`$ can vanish.

The [collision-state argument](../ThreeBody/SpaceFlyoutCoulombImpactRigidity.lean#L45) then recovers the relative motion on both sides of a matched contact. The [frame proof](../ThreeBody/SpatialImprintFrame.lean#L45) differentiates at the ordinary launch time to recover the velocities with the same orthogonal transformation. The [finite derivative theorem](FiniteRecord.md) lets us replace equality of the whole graph by a comparison at a single regular time.

## An observation window you can predict

Use the following [exact input](../ThreeBody/SpatialEscapeExactData.lean#L30) on the x-axis. All other components vanish and $`G=245/968`$.

| Body | Mass | Position | Velocity |
| --- | ---: | ---: | ---: |
| A | 1 | 7/4 | 1 |
| B | 1 | −1/2 | −25/132 |
| C | 1 | 1/2 | 25/132 |

**Any one positive-time collision of B with C identifies the entire orbit.** The [seven quantities](LateWeights.md#the-seven-quantities) measured around that one date suffice. No eighth limit, subsequent collision or known total mass is needed. The competing solution can start in three dimensions, with arbitrary positive masses and gravity.

**There is such a collision in every open interval $`(s,s+8)`$ for $`s\ge1`$.** In particular one occurs strictly between time 1 and time 9. The [single Lean theorem](../ThreeBody/SpatialImprintWindow.lean#L79) gives both the window and what the observer can infer.

1. The launch satisfies [both escape inequalities at equality](../ThreeBody/SpatialEscapeEquality.lean#L35). The [later estimates](../ThreeBody/SpatialImprintBudget.lean#L51) force increasing size and negative internal energy at every subsequent contact. This selects the sign of the energy of the pair.
2. The partners have equal masses. Their collision direction lies on the line to the outside body. The [local calculation](../ThreeBody/SpatialImprintAxis.lean#L58) fixes the angle and the mass ratios. Changing the direction of the line just exchanges the identical partners. The [seven measurements determine the full trajectory](../ThreeBody/SpatialImprintTest.lean#L56).
3. Until the spectator reaches distance 5/2 from the center of the pair, its radial speed is at least 3/4. Starting at 7/4, it reaches that distance [by time one](../ThreeBody/SpatialImprintWindow.lean#L34). The escape bound keeps the pair within 14/11. Each partner is then at least 41/22 from the spectator.
4. If the pair stayed apart throughout eight time units, its separation would have second derivative at most −1/6 there. The midpoint would have to be at least $`8^2/(6\cdot8)=4/3`$ above the average of the endpoints. This exceeds 14/11. [The contradiction](../ThreeBody/SpatialImprintWindow.lean#L42) works even when an endpoint is itself a collision.

There is also a [single-contact criterion](../ThreeBody/SpatialImprintTest.lean#L30) without assuming escape. It requires equal partners and [explicit sign and angle conditions](../ThreeBody/SpaceFlyoutCoulombImpactOneRecord.lean#L41). Either the angular momentum must vanish or the collision line must point along the outside position. [At zero angular momentum](../ThreeBody/SpatialImprintRadial.lean), the spectator velocity is radial at impact, which supplies the remaining inner product. Every sufficiently late contact of a recurrent equal pair with zero angular momentum [meets the criterion](../ThreeBody/SpatialImprintTest.lean#L68).

## Check the first collision numerically

Run `python3.12 -B checks/research/first_record.py` with [python-flint 0.9.0](../checks/requirements.txt). The [independent script](../checks/research/first_record.py) integrates the regularized collinear equations using interval arithmetic. It brackets the first future zero of the binary coordinate and checks that neither outside separation vanishes. The two meshes use different step sizes and Taylor orders.

Both runs locate the first collision at approximately **3.2620229304453388**. The script extracts the limits from the clock and the moment of inertia. The inverse calculation receives only the seven entries and gravity.

| Quantity | Rounded value |
| --- | ---: |
| Moment of inertia at contact | 11.8959848580 |
| Half its derivative | 1.7885670702 |
| $`\eta`$ | 0.007117687962 |
| $`\beta`$ | −0.2351972931 |
| $`\delta`$ | 0.007813150101 |
| $`\gamma`$ | −0.01801688555 |
| $`\sigma`$ | 0.0008057314693 |

The resulting intervals contain three masses of one, energy −35/176 and zero squared angular momentum. The reconstructed spectator distance is about 4.2242132 and the radial speed is about 0.6351125. The script also checks the eighth coefficient at [two unequal-mass encounters](ImpactRecord.md#two-different-pairs). Omitting or reversing the signed term fails both comparisons.

The displayed decimals are rounded. Use the full intervals in the script to reproduce the calculation. Lean establishes the window and the uniqueness result independently. The numerical time and table come from Python.

## Check in Lean

Follow the [build instructions](Verification.md), then run `lake build ThreeBody.SpatialImprintFull`. Use `lake env lean` on a file containing

```lean
import ThreeBody.SpatialImprintFull

open ThreeBody.Space.Tidal.LongRange.Impact
#print SameOrbit
#print Standalone
#print Isolating
#print FrequentlyEight
#check FrequentlyEight.scaled
#check samples_motion
#check Isolating.orbit
#print axioms recurrent_tail_iff
#print axioms eight_motion
#print axioms finite_motion
#print axioms seven_example
```

## How far does this reach?

The theorem says when a record has just one physical explanation, allowing for the stated freedoms. The [recurrence condition](Recurrence.md) is restrictive. A bounded pair with arbitrarily close flybys may never collide. Burrau’s [collision-free escape](Burrau.md) is outside the class.

The local quantities are exact limits of a singular signal. Eight quantities at a collision cannot be replaced by eight ordinary samples in this argument. A stability bound for noisy data, an efficient inversion procedure and a classification for general launches remain open. See [related work](References.md#repeated-collisions-during-escape) for the distinction between collision regularization, recurrence and inverse recovery.

With a [fixed finite list of candidates](OrbitTest.md), a single ordinary measurement has a positive error margin for separating different size histories. One may also [test two rational launches directly](OrbitTest.md#run-the-examples).
