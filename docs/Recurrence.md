# Which escaping systems keep colliding?

[The proof and the historical question](LongRange.md) · [Check the Lean results](AuditRecurrence.md) · [All findings](../README.md#all-findings)

Suppose one body flies away while the other two stay a bounded distance apart. Assume that from some time on, the escaping body’s distance from each of the others is at least a positive constant times the elapsed time.

Even from very far away, the third body’s gravity still nudges the pair. Their passes can get closer and closer forever. **Will the two actually collide again and again?**

[Lean proves an exact test](../ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) from a single observation, once we know this is how the system escapes. It works in three dimensions for any three positive masses, at any energy. The model uses Newtonian point masses and [continues through a binary collision](Spatial.md) with the same limiting direction on both sides. Real stars can merge or break up.

## Change one tiny velocity component

Use units in which gravity and all three masses equal one. Place B and C at opposite ends of a horizontal segment of length one. Both start at rest. Place A 24 units directly above their midpoint. Give A a speed of one upward, plus a small sideways component of size $`2^{-100}`$.

| What changes at launch | What Lean proves |
|---|---|
| A’s sideways motion is **perpendicular** to the segment | B and C collide infinitely many times. |
| A’s sideways motion is **along** the segment | Only finitely many collisions occur. |
| A moves straight up, with no sideways component | B and C collide infinitely many times. |
| A moves straight up, but C is heavier by $`2^{-100}`$ | Only finitely many collisions occur. |

In all four cases the motion exists for every future time, A escapes, and B and C stay within a bounded distance of each other. The two sideways choices give A exactly the same speed. In the first, A stays equally far from the two bodies. In the second, the symmetry breaks.

[The input list](../ThreeBody/SpaceFlyoutCoulombExamples.lean#L42) uses exact fractions. [The physical theorem](../ThreeBody/SpaceFlyoutCoulombVerdict.lean#L70) links the calculations to the trajectories. “Finitely many” includes zero. This test alone gives no count or last collision date.

In [one example with three unit masses](OneGraph.md#an-observation-window-you-can-predict), seven exact quantities around any positive-time collision identify the entire trajectory. For the broader recurrent escape class, [arbitrarily late observations](OneGraph.md#what-the-theorem-says) of eight exact quantities suffice, even when the masses differ.

The [single-collision result](AxialContact.md) also includes unequal partners under extra hypotheses. It can apply without recurrence.

## What to look for

Draw a line through B and C. Work with velocities relative to one another, so adding the same velocity to all three makes no difference.

1. B and C must have **no sideways motion relative to each other**. Their relative velocity may be zero.
2. One of the following two arrangements must hold.
   * **Motion along a line.** A lies on the same line, and its velocity relative to the midpoint of B and C points along the line or is zero.
   * **A symmetry plane.** B and C have equal masses. A lies in the plane halfway between them, perpendicular to their line. Its velocity relative to their midpoint stays in that plane.

Both steps are necessary. Together they are sufficient under the stated escape assumption. The second arrangement allows genuine three-dimensional motion. A can travel around the midpoint while the pair moves along a fixed direction.

![Two arrangements with repeated collisions and the effect of breaking the symmetry](data/recurrence.svg)

*The arrows show A’s velocity relative to the midpoint. The top two arrangements give repeated collisions under the escape assumption. The tilt in the last drawing is exaggerated.*

[The same test works at any instant when the three positions are distinct](../ThreeBody/SpaceFlyoutCoulombInitial.lean#L50), including the launch. For a precise formula, use $`x=C-B`$ and $`y=2A-B-C`$, with $`v,w`$ their time derivatives. The [comparisons](../ThreeBody/SpaceFlyoutCoulombCheck.lean#L30) are

```math
\begin{gathered} x\times v = 0, \qquad\text{and either}\\ x\times y = x\times w = 0, \qquad\text{or}\\ m_B = m_C,\qquad x\cdot y=x\cdot w=0. \end{gathered}
```

The second line describes collinearity. The third describes reflection symmetry. A cross product of zero means the vectors lie along the same line or one vanishes. A dot product of zero means the vectors are perpendicular or one vanishes.

## What if we only know A escapes?

At zero or positive energy, [arbitrarily late collisions imply escape](LateReturns.md) even without this assumption. The following statements take escape as given and cover either sign of the total energy.

Here and in the theorem, **A escapes** means its distances from both other bodies eventually exceed a common positive constant times elapsed time. That can happen even when B and C also separate.

* At zero or negative energy in the center-of-mass frame, [the launch geometry suffices](../ThreeBody/SpaceFlyoutCoulombInfinite.lean#L50).
* At any energy, [infinitely many collisions occur exactly when the geometry holds and B and C stay bounded](../ThreeBody/SpaceFlyoutCoulombInfinite.lean#L38). If B and C come back below the same finite distance at arbitrarily late times, [that already proves boundedness](../ThreeBody/SpaceFlyoutCoulombInfinite.lean#L28).
* If B and C separate without bound, their distance eventually grows like time to the power two thirds or like time itself. [The energy and the final relative velocity of A distinguish the cases](LongRange.md#what-can-happen-to-the-pair).

## What can we check from exact fractions?

The two programs take rational masses, gravity, positions, velocities and a natural number $`n`$ controlling the search.

| Program | What it checks | When a larger search must give an answer |
|---|---|---|
| [`quick`](../ThreeBody/SpaceFlyoutCoulombQuick.lean#L42) | Five strict inequalities at the launch, then the symmetry test | [When the inequalities hold there](../ThreeBody/SpaceFlyoutCoulombTrigger.lean#L63) |
| [`classify`](../ThreeBody/SpaceFlyoutCoulombAnswer.lean#L45) | A search from launch for an observation that certifies this escape, then the symmetry test | [Exactly when A escapes and B and C stay bounded](../ThreeBody/SpaceFlyoutCoulombAnswer.lean#L76) |

For valid inputs, `some true` means infinitely many collisions and `some false` means finitely many, with the bounded-pair escape proved in both cases. `none` leaves the question open at that search stage. No general time limit for a successful search is known here. [The eight examples](../ThreeBody/SpaceFlyoutCoulombExamples.lean#L48) include an all-at-rest launch where the first test gives `none`.

## Can the energy and momenta settle it?

In [an explicit example](VelocitySphere.md), even fixing the initial expansion rate leaves a sphere of possible velocities. Exactly two points give infinitely many collisions. Every other point rules out even a single collision. A more general perturbation argument below answers the question about repeated collisions for a wider range of launches.

Consider a launch that passes the [five strict tests](../ThreeBody/SpatialKickOpen.lean#L24) and gives infinitely many collisions. Keep the masses, the starting positions, the energy, the total linear momentum and all components of angular momentum unchanged.

[Lean constructs a continuous curve of different velocities](../ThreeBody/SpatialKickArc.lean#L33) through the original one. Every sufficiently close point on either side still gives the same escaping body and bounded pair. Within this short arc, only the original point gives infinitely many collisions. Each other nearby point has a whole neighborhood in velocity space where the number of collisions is finite, even if energy and momentum vary. [The proof gives both directions](../ThreeBody/SpatialKickRelease.lean#L42) and [a density statement at fixed energy and momenta](../ThreeBody/SpatialKickRelease.lean#L63).

If the initial state fails the five tests, [the same construction works at every sufficiently late observation with distinct positions](../ThreeBody/SpatialKickLate.lean#L28) on a recurrent escape. This last result changes the velocity at the observation time.

## How to reproduce the checks

From the [pinned Lean project](Verification.md), run

```sh
lake build ThreeBody.SpatialKickRelease
lake env leanchecker --fresh ThreeBody.SpatialKickRelease
```

To see the eight verdicts and inspect the physical statements, save this as `Review.lean` and run `lake env lean Review.lean`.

```lean
import ThreeBody.SpatialKickRelease
open ThreeBody.Space.Tidal.LongRange
#eval Example.problems.map fun p => quick p 0
#print RepeatTest
#print initial
#print infinite_iff
#print contrast
#print axioms contrast
#print axioms ThreeBody.Space.Tidal.Retune.constrained_density
```

[The proof guide](LongRange.md) explains why near misses cannot keep imitating exact collisions outside these symmetries. [The audit](AuditRecurrence.md) links the individual steps.
