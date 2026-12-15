# Infinitely many near misses without a collision

[The unit-speed theorem](../ThreeBody/SpatialAverageExample.lean#L65) · [Choose the energy](../ThreeBody/SpatialAverageExample.lean#L54) · [Distance formula](Torque.md) · [Proof index](AuditTorque.md)

**One body escapes. The other two pass closer to each other than any distance you name, over and over, yet they never touch.** All three obey the ordinary Newtonian equations at every future instant.

A simulation of a thousand near misses would leave the next pass in doubt. Here the proof covers every pass. It also tells us how quickly the distances shrink.

For unequal masses and motion in three dimensions see [the construction at prescribed energy and angular momentum](Integrals.md). It also allows a [choice of the starting gap](GapScale.md).

## Starting positions and velocities

All three masses and the gravitational constant equal one. Everything happens in a plane. These coordinates use the same length and time units throughout.

| Body | Position | Velocity |
| --- | --- | --- |
| A | $`(300,400)`$ | $`p(3/5,4/5)`$ |
| B | $`(-1/2,0)`$ | $`(0,-k/2)`$ |
| C | $`(1/2,0)`$ | $`(0,k/2)`$ |

For **every** $`p\ge1`$ the unique choice $`k`$ that makes the final relative angular momentum zero satisfies

```math
-\frac{1}{50000}\le k<0
```

and gives the behavior below. At $`p=1`$ the energy in the center-of-mass frame is strictly less than $`-2/3`$. Alternatively, [prescribe any energy](../ThreeBody/SpatialAverageExample.lean#L54) from $`-2/3`$ upward, including zero. [Both velocities are then determined](../ThreeBody/SpaceFlyoutTuneOutput.lean#L43) in this family.

**We can calculate the missing velocity.** Within $`|k|\le 1/100`$, [exactly one choice](Tuning.md) makes the pair's angular momentum tend to zero. At $`p=1`$ it is about −0.000001804. The proof supplies approximations with any requested accuracy. The exact value matters for what happens after arbitrarily long times. [The higher-precision calculation](Wave.md) estimates this velocity directly from the starting data.

**What if the velocity changes?** [Exactly one value per pass](Collisions.md#the-collision-sequence) leads to a collision. These values converge to the velocity used here, which produces no collisions. For a nearby rational velocity [a separate bound](Collisions.md#an-example-with-exact-starting-data) keeps the two bodies apart even though they come extraordinarily close. [The sensitivity law](Sensitivity.md) gives the leading effect of a small error on the closest gap.

## What happens

Let $`r(t)`$ be the distance from B to C and $`R(t)`$ the distance from A to their midpoint. [Lean verifies the following together](../ThreeBody/SpatialAverageExample.lean#L29).

* For every $`t\ge0`$ the three positions are distinct and the ordinary force equations hold.
* $`R(t)\ge500+0.9pt`$ and $`0<r(t)<2`$. A leaves while B and C stay together.
* There are arbitrarily late closest approaches. [Each sufficiently late cycle](Radial.md#when-the-limiting-motion-is-a-line) has exactly one local minimum and one local maximum.
* There is a constant $`D>0`$ for this launch. Along **all** the late times of closest approach, $`t^4 r(t)\to D`$. Over all real times, $`\liminf_{t\to\infty} t^4 r(t)=D`$.

The [uniform bounds](../ThreeBody/SpatialAverageBounds.lean#L53) are

```math
\frac{1}{25}\le p^6D\le\frac{3}{50}.
```

At unit speed, the constant is between **0.04 and 0.06**. If one late close approach happens at roughly twice the elapsed time of another, the later separation is roughly one sixteenth as large. This is a limit statement. It does not give a first date when a specific percentage error is guaranteed.

## Why the pair keeps missing

There are two separate steps.

**Pick the launch.** The pair starts with a small amount of sideways motion. A pulls unequally on B and C, changing their relative angular momentum. Because A gets farther away, we can [bound the sum of all later changes](../ThreeBody/SpaceFlyoutShootLimit.lean#L39). The final angular momentum depends [continuously on the chosen velocity](../ThreeBody/SpaceFlyoutShootLimit.lean#L67). The proof lets trial trajectories pass through possible collisions, using [continuity in regularized time](../ThreeBody/SpatialAdvance.lean#L27). Two trial velocities give opposite signs. An [intermediate value argument](../ThreeBody/SpaceFlyoutShootTarget.lean#L49) selects a velocity giving exactly zero in the limit.

**Rule out every earlier contact.** A zero limit leaves open whether the angular momentum also vanishes at some finite time. Write $`j`$ for the signed angular momentum of the relative position and velocity of the pair. [The torque estimate](../ThreeBody/SpaceFlyoutShootTorque.lean#L74) gives

```math
j'(t)\ge -\frac{|j(t)|}{(100+t)^2}.
```

The coefficient on the right has a finite integral. With $`j(t)\to0`$, this prevents $`j`$ from becoming positive. If it reached zero, it would have to stay there. But at a later ordinary time the [geometry of this launch](../ThreeBody/SpaceFlyoutShootTorque.lean#L39) would force a positive derivative. Consequently [the signed angular momentum is strictly negative at every finite future time](../ThreeBody/SpaceFlyoutShootNever.lean#L36). It must vanish at contact, so contact is impossible.

The [asymptotic calculation](Torque.md) then gives the constant $`D`$. A sign argument rules out collision even during early passes for which the asymptotic formula may be inaccurate.

## Historical scope

[Chazy in 1922, p. 86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=59) considered angular momentum tending to zero without vanishing identically. He estimated the scale of the periapsis distance of the instantaneous two-body orbit.

[Jacques Lévy’s 1943 thesis, chapter II](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=35) studied arbitrarily close approaches. [Section 15](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=36) treats positive total energy and discusses repeated minima and the possibility of actual collisions. [Sections 16–18](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=38) vary initial data to make the limiting angular momentum vanish and discuss both planar and spatial motions.

The existence idea, the use of continuity and the inverse fourth power all have historical precedents. The precise comparisons worth checking are the **negative-energy family**, the proof of **no collision at any future time** for the selected launch, and the **two-sided bound on the actual asymptotic distance constant**. Independent review and a broader priority check are still needed.

For the distinction between infinitely many close passes and infinitely many actual collisions, see [Lévy’s footnote on symmetry](LongRange.md#what-lévy-suggested) and [the exact test](Recurrence.md).

## Reproduction

```sh
lake build ThreeBody.SpatialAverageExample
lake env leanchecker --fresh ThreeBody.SpatialAverageExample
```

Start with [the conclusion in physical variables](../ThreeBody/SpatialAverageExample.lean#L29), then check [the selection argument](../ThreeBody/SpaceFlyoutShootIVT.lean#L42), [the strict sign](../ThreeBody/SpaceFlyoutShootNever.lean#L36), and [the uniform distance estimate](../ThreeBody/SpatialAverageBounds.lean#L53). [Full verification](Verification.md)
