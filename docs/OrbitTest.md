# Comparing starting data and designing an observation

[Results](../README.md) · [Reconstructing a motion](OneGraph.md) · [Run the examples](#run-the-examples) · [Proof index](AuditOrbitTest.md)

Imagine two proposed explanations for the same observation of three stars. In one, the stars have different names and a camera follows them at a different speed. In the other, someone changed one component of a star’s velocity by a billionth. **Can we tell which changes affect the orbit before computing a trajectory?**

For rational inputs, a [short Lean program](../ThreeBody/SpatialScaleDecision.lean#L33) answers that question exactly. A separate theorem asks when a measurement can tell the proposals apart. It uses just the moment of inertia, the sum of each mass times its squared distance from the center of mass.

| What you have | What Lean proves |
|---|---|
| Two rational sets of starting data | [Testing at most six permutations](../ThreeBody/SpatialScaleLaunch.lean#L70) decides whether they represent the same motion, allowing the changes of frame, names and scale below. |
| A fixed finite list of proposed motions | [A single observation](../ThreeBody/SpatialScaleReliable.lean#L39) can separate all **different size histories** in the list. There is room for error in both the time and the measured size. |
| A fixed countable list, even all rational starts | [One exact reading](../ThreeBody/SpatialScaleCatalogue.lean#L68) separates the different size histories at every time outside a countable exceptional set. Compare only motions alive at that time. |
| An unrestricted motion with unknown starting data | Different motions can have [identical size histories](#why-the-orbit-and-the-size-graph-can-disagree). A size graph alone cannot generally recover an orbit. |

The program is executable. The observation theorems establish existence. They do not output a schedule or an error budget.

## What counts as the same motion?

Start each system at three distinct positions with positive masses and a positive gravitational constant. Allow one fixed relabelling of the three bodies, a rotation or reflection, a translation and a common velocity added to all three. Keep the same clock. If the gravity constants differ, allow a positive scale factor $`s`$ from the first system to the second.

```math
\begin{aligned}q_i&\mapsto s q_i,& v_i&\mapsto s v_i,\\m_i&\mapsto m_i/s^2,&G&\mapsto s^5G.\end{aligned}
```

These changes preserve the size graph. If both values of $`G`$ are the same, the scale factor is one. The [whole-motion theorem](../ThreeBody/SpatialScaleDecision.lean#L58) covers the entire interval of existence in both directions, with the [specified continuation through binary collisions](Spatial.md). It makes no assumption about escape.

## Six ways to line up the names

Try each permutation of the second set of bodies. For a given permutation, let $`z`$ be the mass of A in the second proposal divided by its mass in the first. The other two masses must have the same ratio. Gravity must obey

```math
G_1^2=G_2^2 z^5.
```

For each of the three directed sides AB, BC and CA, take its displacement $`p`$ and the difference $`v`$ of the endpoint velocities. Form the three numbers $`p\cdot p`$, $`p\cdot v`$ and $`v\cdot v`$. A tenth number records a signed cross term.

```math
p_{AB}\cdot v_{BC}-v_{AB}\cdot p_{BC}.
```

Each number in the first system must equal $`z`$ times its counterpart in the second. These checks compare all the relative positions and velocities up to a single change of frame. They use [rational arithmetic](../ThreeBody/SpatialScaleTransport.lean) even if the length scale $`1/\sqrt z`$ is irrational.

* `invalid` means a mass or gravity is nonpositive, or two bodies coincide at launch.
* `equivalent` means at least one permutation passed. The [size graphs agree](../ThreeBody/SpatialScaleDecision.lean#L68) for all time in the common lifetime.
* `distinct` means the two launches represent different motions under these rules.

What does `distinct` tell us about the size graph? Suppose the first motion has a body escaping at least linearly and two partners that stay a bounded distance apart and collide arbitrarily late. In that case the [reconstruction theorem](OneGraph.md) rules out equal size histories, no matter how the other system behaves. The program [does not test the escape and collision assumptions](../ThreeBody/SpatialScaleDecision.lean#L82). [One qualifying collision](AxialContact.md#what-the-eight-readings-determine) also suffices, even without an escape assumption.

## How to tell a finite list apart

Take a closed time interval of positive length within the lifetime of every proposal. If two different size histories agreed infinitely often there, their agreement times would accumulate somewhere in that interval. The [continuation theorem](../ThreeBody/SpatialSignalOutcomes.lean#L45) would then force agreement throughout their lifetimes, even if the accumulation point were a binary collision.

That leaves [only finitely many misleading times](../ThreeBody/SpatialScaleReliable.lean#L30) across the whole finite list. Choose any rational time between the endpoints away from those times. Each pair of different histories has a positive gap at that time. With finitely many pairs, one can take a single positive tolerance below half the smallest gap. Continuity leaves some room for the clock to be wrong as well.

**What the error guarantee means.** The clock can be off by a different amount in each proposed motion. If both proposals fit the same measured value within the allowed errors, their [entire size histories agree](../ThreeBody/SpatialScaleMargin.lean#L59). The nominal time and both positive error limits can all be rational. The limits depend on the list and might be extremely small.

For a finite list of valid rational inputs and [any positive deadline](../ThreeBody/SpatialScaleObservation.lean#L43), there is such an observation after launch and before the deadline. If the true entry has the escape and collision property above, every surviving candidate must pass the exact orbit test against it.

## What changes for an infinite list?

Each pair of different histories agrees at [at most countably many common times](../ThreeBody/SpatialScaleCoincidences.lean#L53). A countable list has only countably many pairs. Take the union of their exceptions. The remaining times are dense, so every open time interval contains one.

[One exceptional set works for all valid rational launches together](../ThreeBody/SpatialScaleReading.lean#L54). At any other time, if the first motion is identifiable from its graph, exact equality of the two readings is equivalent to `equivalent`. A countable exceptional set could contain every rational time. The proof gives neither a rational choice nor positive error margins for this infinite list. The observation assumes exact access to the candidate predictions.

## Why the orbit and the size graph can disagree

Place masses 1, 2 and 3 at the three unit coordinate vectors. Give them velocities $`(0,1,-1)`$, $`(-1,0,1)`$ and $`(1,-1,0)`$. Make a second launch by reversing every velocity.

The [two launches](../ThreeBody/SpatialScaleLimits.lean#L44) give the same size graph and even the same three labelled distance graphs. Their initial triangles turn in opposite directions. The unequal masses fix which vertex is which, so a single change of frame cannot account for that reversal. Lean [checks the difference and the matching graphs together](../ThreeBody/SpatialScaleLimits.lean#L63).

## Run the examples

From the repository root, run `lake build ThreeBody.SpatialScaleObservation`. Save this block as `Compare.lean` and run `lake env lean Compare.lean`.

```lean
import ThreeBody.SpatialScaleObservation

open ThreeBody.Space.Tidal.LongRange.Impact.QuotientTest
open Example
#eval run base moved
#eval run base (change (1/10^9))
#eval run base bad
#eval names.filter (tryName base moved)
#eval run triangle otherTurn
#print axioms equivalent
#print axioms different
#print axioms two_checks
#print axioms limitation
#print axioms whole
#print axioms simultaneous
#print axioms early
```

The five evaluations give `equivalent`, `distinct`, `invalid`, `[cab]` and `distinct`, with namespace prefixes. In the [first comparison](../ThreeBody/SpatialScaleExamples.lean#L28), the second system doubles the lengths and speeds, divides the masses by four and multiplies gravity by 32. Its bodies have been moved, boosted, rotated and renamed. The next comparison adds $`10^{-9}`$ to one velocity component. The fourth line names the permutation that works for the first comparison.

The example verdicts have [separate proofs by kernel reduction](../ThreeBody/SpatialScaleExamples.lean#L50). The [audit](AuditOrbitTest.md) lists the general correctness theorems and the assumptions Lean uses. The [full verification instructions](Verification.md) cover replay of the proof terms.
