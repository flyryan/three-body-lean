# What do repeated collisions tell us about escape?

[Check the examples](#try-the-examples) · [The symmetry test](Recurrence.md) · [Seven types of final motion](FinalMotion.md)

Suppose the total energy in the center-of-mass frame is zero or positive. A single collision can be followed by many kinds of motion. But if two bodies collide at arbitrarily late times, [Lean proves that the third body escapes](../ThreeBody/SpaceFlyoutCoulombEscapeFromHits.lean#L60). Its distances to both grow at least linearly. The colliding pair stays bounded. The [symmetry test](Recurrence.md#what-to-look-for) then tells us how the system had to start.

The results use three positive Newtonian point masses in space. They allow [continuation through binary contact](Spatial.md). The condition “arbitrarily late” requires actual collision times in the physical solution. It excludes a hypothetical accumulation of collisions at a finite endpoint.

## What can we rule out immediately?

**Start at the corners of a triangle with three different side lengths.** At zero or positive energy, collisions cannot keep occurring arbitrarily far into the future. The same conclusion holds at any observation where the bodies form such a triangle. It also holds for any noncollinear triangle if the three masses are all different.

Here is why. If there are arbitrarily late collisions, [at least one fixed pair](../ThreeBody/SpaceFlyoutCoulombRecurrence.lean#L48) has arbitrarily late collisions. Once the other body escapes, [the other two pairs can have no more late contacts](../ThreeBody/SpaceFlyoutCoulombOnlyPair.lean#L52). The [global symmetry](../ThreeBody/SpaceFlyoutCoulombOnlyPair.lean#L71) forces every observation at distinct positions to show [a line or an isosceles triangle](../ThreeBody/SpaceFlyoutCoulombShape.lean#L68). In the triangle case the two base masses are equal.

If the motion lasts for every future time, this excludes [infinitely many future collisions](../ThreeBody/SpaceFlyoutCoulombOnlyPair.lean#L36). It leaves open early collisions. The geometry test alone also leaves open whether the solution ends in triple collapse.

## Even a bounded return is enough

The pair can miss every time. If at arbitrarily late times the same two bodies are closer than one fixed distance, [that is equivalent to escape with this bounded pair](../ThreeBody/SpaceFlyoutCoulombReturnBand.lean#L53) at nonnegative energy. The condition sets no upper limit on the gaps between observations. One observed return by itself does not suffice.

Combining this fact with the launch symmetry gives a two-way test. For the pair B and C to collide at arbitrarily late times, both of the following must hold.

1. Their masses, positions and velocities meet the [exact symmetry test](Recurrence.md#what-to-look-for) at launch.
2. A escapes at least linearly while B and C stay a bounded distance apart.

[Lean proves both directions](../ThreeBody/SpaceFlyoutCoulombRecurrence.lean#L65). It also proves that the second requirement can be replaced here by [one successful test at an integer time](../ThreeBody/SpaceFlyoutCoulombRecurrence.lean#L77). The test at that time checks a sufficient condition for escape. Finding a late collision on an integer time grid is unnecessary.

## Two ways to check rational inputs

[`screen`](../ThreeBody/SpaceFlyoutCoulombScreen.lean#L33) tries the quick escape test under all three choices of label. At nonnegative energy it can also exclude recurrence immediately if [all three symmetry tests fail](../ThreeBody/SpaceFlyoutCoulombAnyInput.lean#L59). For a valid input [`some true` means arbitrarily late collisions and `some false` excludes them](../ThreeBody/SpaceFlyoutCoulombScreen.lean#L56). A return value of `none` leaves the question open.

[`findCollisions`](../ThreeBody/SpaceFlyoutCoulombScreen.lean#L91) has a different purpose. For valid rational input, [some search stage returns true exactly when the energy is nonnegative and there are arbitrarily late collisions](../ThreeBody/SpaceFlyoutCoulombScreen.lean#L99). The input need not include a trajectory or a proof of permanent escape. At nonnegative energy a true answer proves the motion exists for all future time. A false answer at a particular stage gives no general stopping rule.

## Try the examples

* **Positive energy.** Place equal unit masses at $`(0,24,0)`$, $`(-1/2,0,0)`$ and $`(1/2,0,0)`$, with $`G=1`$. Only the first moves. Let $`h=2^{-100}`$. With velocity $`(0,2,h)`$ the pair collides infinitely often. With $`(h,2,0)`$ there are finitely many collisions. [Both launches have the same positive energy](../ThreeBody/SpaceFlyoutCoulombTwin.lean#L42).
* **Zero energy.** Start masses 3, 4 and 5 at $`(1,3,0)`$, $`(-2,-1,0)`$ and $`(1,-1,0)`$. Give each body a velocity numerically equal to its position, with $`G=1800/769`$. [All three quick escape checks are inconclusive at stage zero](../ThreeBody/SpaceFlyoutCoulombLaunchCases.lean#L44). The failed symmetry tests still settle recurrence. [Lean proves this motion lasts forever and has only finitely many collisions](../ThreeBody/SpaceFlyoutCoulombLaunchCases.lean#L52). These velocities and gravitational constant differ from [the Burrau example](Burrau.md).

From the [pinned project](Verification.md), run `lake build ThreeBody.SpaceFlyoutCoulombReadout`. Save this as `Review.lean` and run `lake env lean Review.lean`.

```lean
import ThreeBody.SpaceFlyoutCoulombReadout
open ThreeBody.Space.Tidal.LongRange
open ThreeBody.Space.Tidal.LongRange.Example
#eval [Example.across, towards, expanding].map fun p => screen p 0
#check visits_iff
#check found_iff
#print axioms found_iff
#print axioms twins
#print axioms zero_motion
```

The first line of output is `[some true, some false, some false]`. The [kernel checks](../ThreeBody/SpaceFlyoutCoulombLaunchCases.lean#L66) include the other labels for both positive-energy examples. The [full replay](FinalMotion.md#reproduce-the-proof) also covers the measurement theorem.

[Launch examples at any energy](Recurrence.md) · [Audited declarations](AuditFinalMotion.md)
