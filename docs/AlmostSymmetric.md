# Can a triangle stay almost symmetric forever?

[Project](../README.md) · [Theorem in Lean](../ThreeBody/EscapeExample.lean#L25) · [All assumptions](../ThreeBody/EscapeBodies.lean#L26) · [Proof index](AuditEscape.md) · [Original question, page 17](https://arxiv.org/pdf/1412.2263#page=17)

**Yes.** Pick any tolerance, however small. Three equal masses can move under gravity for all past and future time, stay within that tolerance of an isosceles shape, and still form a triangle with **three different side lengths** at time zero. The bodies never collide. The motion has zero angular momentum and can have any prescribed negative energy.

This gives a negative answer to [Moeckel and Montgomery’s Question 3](References.md#almost-isosceles-motion) as written. They ask whether sufficiently close symmetry forces *exact* symmetry. Lean checks the [negation of that implication](../ThreeBody/EscapeExample.lean#L45). One body arrives from far away and leaves again. **What if all three bodies have to stay in a bounded region?** That question remains open here.

You choose the tolerance first. A tighter tolerance may require a different orbit. The proof gives existence. A [separate calculation](#an-example-with-exact-starting-data) considers specific starting numbers.

## What does “close” mean?

Picture two bodies a meter apart and a third body a kilometer away. The two long sides of this triangle differ by at most a meter. In a drawing scaled to fit the page, they look almost equal. The same effect occurs as the third body escapes while the other two remain within a bounded distance of each other.

![Three drawings with a unit base. As the distance from the midpoint to the third body increases from 1 to 4 to 16, the angular distance to the isosceles circle falls from 36.43 to 14.37 to 3.71 degrees.](data/flyby-shapes.svg)

*The drawings illustrate the geometry. Each uses its own scale. The third body lies in the direction (0.6, 0.8) from the midpoint. These are three example triangles, independent of the orbit in the proof.*

The **shape sphere** records a triangle after removing its location, orientation in the plane and size. The labels still matter, and mirror images can give different points. Each choice of which two sides should be equal gives a great circle, like the equator on a globe. The angles above measure distance to that circle on the globe. They don't measure the corners of the original triangle.

The proof keeps the orbit near **one fixed circle** the entire time, including when the third body passes close to the pair. The third body escapes in both directions of time. At both ends the shape tends to the [same point on the circle](../ThreeBody/EscapeShapeTail.lean#L79), where the pair would occupy one point in the drawing. The actual shape [never reaches it](../ThreeBody/EscapeShapeTail.lean#L84).

<details>
<summary>How to calculate the angle from the positions</summary>

Write $`x=q_2-q_1`$ for the base and $`y=q_3-(q_1+q_2)/2`$ for the displacement from its midpoint. The other two sides have lengths $`\|y\pm x/2\|`$. They agree exactly when $`x\cdot y=0`$. The [distance to that circle](../ThreeBody/EscapeCircle.lean#L16) in radians is

```math
\arcsin\!\left(\frac{4\sqrt 3\,|x\cdot y|}{3\|x\|^2+4\|y\|^2}\right).
```

Lean checks that the [sphere has the right equivalence classes](../ThreeBody/EscapeSimilarity.lean#L91), that [all points occur](../ThreeBody/EscapeSphereMap.lean#L65) when binary shapes are included, and that the [three circles](../ThreeBody/EscapeSides.lean#L70) give precisely the three possible side equalities.

</details>

## How can a proof cover all time?

**1. Find a symmetric flight that gets away.** Start two bodies a unit apart with zero relative velocity. Send the third through their midpoint at right angles, at relative speed $`77/20`$. In units where the masses and gravity are one, the [energy is negative](../ThreeBody/FlyChart.lean#L57), $`-71/1200`$. The pair is bound tightly enough that the third body can still escape. Lean proves that this reference flight [reaches any chosen height](../ThreeBody/EscapeHeight.lean#L49).

There is a catch. The two bodies in the pair can collide on this reference motion. To follow it, the proof writes the plane as the complex numbers, takes a square root of the base and slows the physical clock near each meeting. In those variables the [equations stay regular](../ThreeBody/FlyField.lean#L52) even when the base vanishes. This reference serves as a guide. The final orbit must avoid the collisions.

**2. Change the starting triangle.** Pick a large distance beyond which escape alone will keep the shape close to the chosen circle. That leaves a finite part of the flight to control. Small changes in the initial data keep this part close to the reference. They also preserve enough outward speed at both ends. Lean finds [a whole open set of choices](../ThreeBody/FlyZone.lean#L66) with zero angular momentum and three distinct side lengths at the start. The [escape estimates](../ThreeBody/FlyStay.lean#L43) then keep the pair bounded and the third body moving away on each end.

**3. Exclude every collision, including ones arbitrarily far in the future or past.** The key is to count how many choices can lead to one. We have [seven real coordinates](../ThreeBody/FlyChart.lean#L18) for the starting data, allowing energy to vary for now. At a meeting of the pair there are just [five free coordinates](../ThreeBody/FlyCollision.lean#L16). The direction of their regularized velocity contributes one. The third body's position contributes two, its velocity along that line contributes one, and the pair's energy contributes one more.

Allow **one extra number** for the time from the meeting back to the start. That gives six. Counting alone would be insufficient because a continuous map can fill space. The [regularity estimate](../ThreeBody/EscapeDimension.lean#L24) bounds the Hausdorff dimension of the entire set reached this way by six. The [exceptional set has zero seven-dimensional volume](../ThreeBody/FlyCollision.lean#L77), so it cannot fill the open set from step 2. [Choose a start outside it](../ThreeBody/FlyJoin.lean#L60). The other two possible collisions have already been excluded by the flight estimates.

**4. Return to ordinary time.** If the pair comes very close repeatedly, an infinite amount of the new clock might conceivably fit into finite physical time. A [bound on accumulated physical time](../ThreeBody/FlyGrowth.lean#L44) rules that out. Lean constructs [an inverse clock](../ThreeBody/FlyPhysicalTime.lean#L43) on the whole real line and verifies [Newton's equations](../ThreeBody/FlyJacobi.lean#L18) in physical time. Finally it [rescales the solution](../ThreeBody/EscapeUnits.lean#L27) to the requested common mass, gravity and energy. This keeps the shape unchanged.

<details>
<summary>Why the clock cannot stop</summary>

Let $`s`$ denote the new time, $`u^2=x`$ and $`w=du/ds`$. Physical time satisfies $`dt/ds=\ell=\|u\|^2`$. On each escaping end, $`P=u\cdot w`$ satisfies $`|P|\le 10`$ and the [identity](../ThreeBody/FlyVirial.lean#L23)

```math
\frac{dP}{ds}=1+\ell\,(2h+x\cdot F).
```

Here $`h`$ is the pair's energy and $`F`$ is half the difference of the third body's accelerations on the pair. The escape bounds give a finite $`C>0`$ with $`2h+x\cdot F\ge-C`$. Over any stretch of the escaping end starting at its entry point, $`\Delta s\le 20+C\,\Delta t`$, with both clocks measured in the direction of escape. So physical time is unbounded at both ends.

</details>

## What Lean checks

| Claim | Evidence |
| --- | --- |
| A complete solution exists for every tolerance, common mass, positive gravity and negative energy. | [Theorem](../ThreeBody/EscapeExample.lean#L25) · [Meaning of a physical solution](../ThreeBody/EscapeBodies.lean#L26) |
| The orbit starts off all three circles and stays close to the same one forever. | [Full lifetime](../ThreeBody/EscapeExample.lean#L32) · [Closest point](../ThreeBody/EscapeGreat.lean#L65) |
| No positive tolerance can force exact symmetry. | [Direct statement of the quantifiers](../ThreeBody/EscapeExample.lean#L45) |
| A specified rational launch has the claimed flight and minimum separation. | [Computer-assisted draft](drafts/near_isosceles.md#explicit-rational-counterexamples). The existence proof uses no numerical input. |

The difference between **never colliding** and **always keeping a fixed minimum distance** matters here. A positive distance at each finite time could still shrink arbitrarily close to zero along a sequence of late passes. The [stronger family claim](drafts/near_isosceles.md#removing-every-binary) proposes a positive lower bound throughout a neighborhood of starting data at fixed energy and angular momentum. Its volume argument concerns that stronger claim.

## An example with exact starting data

Place two bodies one unit apart. Start the third exactly halfway between them. Give it a velocity almost perpendicular to the line, with a tiny sideways component. The two outer bodies move together in the opposite direction so the center of mass stays at rest. All three masses and the gravitational constant are one.

In the [explicit example](drafts/near_isosceles.md#explicit-rational-counterexamples), the bodies **start on a line**. The triangle then develops three different side lengths. The draft proposes that the shape stays within **0.00046°** of the chosen circle for all past and future time. That angle measures distance on the shape sphere. The angles at the corners of the physical triangle can vary widely.

<details>
<summary>Exact positions and velocities</summary>

Start the bodies at $`(-1/2,0)`$, $`(1/2,0)`$ and $`(0,0)`$, in that order.

1. Choose $`n=10^6`$. Set $`s=2n/(n^2+1)`$ and $`c=(n^2-1)/(n^2+1)`$. These fractions satisfy $`s^2+c^2=1`$.
2. The third body’s velocity relative to the midpoint of the pair is $`w=\frac{77}{20}(2sc,1-2s^2)`$.
3. Give the three bodies velocities $`-w/3`$, $`-w/3`$ and $`2w/3`$.

Every component is an exact fraction. The energy is $`-71/1200`$ and the total angular momentum is zero.

</details>

**What the computer checks.** Two computations with [different step sizes and precision](../checks/README.md#checking-the-almost-symmetric-flyby) bound the motion through the flyby for a range of tilts that includes this example. The code also checks the constants used in the escape estimates. The [argument for all later times](drafts/near_isosceles.md#the-infinite-tail) has to show that the estimates keep holding as the third body recedes. A symmetry of the initial data relates the past to the future.
