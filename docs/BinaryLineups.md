# Which triangle makes two chosen bodies collide first?

[Project](../README.md) · [The inverse problem](BrakeMap.md) · [Lean statement](../ThreeBody/AllBinary.lean#L62) · [Related work](References.md)

Imagine watching a fall in reverse. In the last frame, two bodies have just met and the third is one meter away. You know their masses and the total energy. Could you recover the triangle they fell from, even if you never saw the fall?

**Yes, provided the three started from rest and this was the first time they lined up.** There is exactly one starting triangle up to translation, rotation and reflection. The result holds for **any positive distance** in place of that meter. It works for all positive masses and for each choice of colliding pair.

## What the theorem says

Fix Newton's constant $`G>0`$ and energy $`-h<0`$. A release starts with zero velocity at each vertex of a noncollinear triangle. Its labeled lengths $`(a,b,c)=(r_{12},r_{23},r_{13})`$ satisfy

```math
U=G\left(\frac{m_1m_2}{a}+\frac{m_2m_3}{b}+\frac{m_1m_3}{c}\right)=h.
```

The three lengths change during the fall. Stop at the first instant when any one length equals the sum of the other two. Record the three final lengths in the same order, including zeros.

* For each $`r>0`$, the records $`(0,r,r)`$, $`(r,0,r)`$ and $`(r,r,0)`$ each have [exactly one source](../ThreeBody/AllBinary.lean#L62).
* The record $`(0,0,0)`$ comes from [the equilateral triangle](../ThreeBody/BrakeOrigin.lean#L43). At this energy its size is fixed.
* Around **every** attainable record, [all sufficiently close collinear records](../ThreeBody/BrakeDisk.lean#L46) have unique sources. Those sources [vary continuously](../ThreeBody/BrakeOpen.lean#L63). Near a collision this includes lineups on either side of a change in the middle body.

The proof works in the plane and in space. It gives no uniform estimate of how accurately one must measure the last frame to obtain a given accuracy in the first. The recovery is a mathematical existence and uniqueness result. Turning it into a fast numerical method is a separate problem.

## What was known

Moeckel, Montgomery and Venturelli proved that the attainable set contains a neighborhood of the binary collision locus. See [Theorem 1](https://arxiv.org/pdf/1109.1089#page=1) and the [minimizing paths in Theorem 3](https://arxiv.org/pdf/1109.1089#page=3) of *From Brake to Syzygy*. **Existence of these falls is already in the literature.** The questions to check here are uniqueness among all such releases, continuity of the inverse across the entire image for every choice of masses, and the direct proof of existence below.

## Why every distance works

Follow the case where bodies 2 and 3 collide. Picture the records $`(r,0,r)`$ as points on a ray. The proof rules out a first missing point on that ray.

### 1. Attainable records fill a neighborhood

The [uniqueness argument](BrakeMap.md#the-comparison) gives a continuous one-to-one map from starting triangles to their records. Both spaces have two coordinates.

* For the start, put body 1 at the origin and body 2 one unit to its right. Place body 3 at $`(1+x,e^y)`$. [Rescale the triangle](../ThreeBody/BrakeChart.lean#L36) to give it the chosen energy. Every starting triangle occurs exactly once as $`(x,y)`$ ranges over the plane.
* For the end, use [the differences](../ThreeBody/LineCoordinates.lean#L22) $`x=a-c`$ and $`y=b-c`$. Collinearity recovers $`c=\max(-x-y,x-y,y-x)`$. These coordinates work even at collisions.

A continuous one-to-one map of the plane into itself has open image. This is the planar case of invariance of domain. Lean [proves this step](../ThreeBody/PlaneOpen.lean#L49) using a [test on a circle](../ThreeBody/CircleTest.lean#L34). Consequently, the attainable records form [an open topological disk](../ThreeBody/BrakeDisk.lean#L41) in the space of collinear records. This describes how the set fits together. Its outline can be curved and unbounded.

In particular, the equilateral fall reaches the origin, so the ray contains [a whole interval of attainable small distances](../ThreeBody/BrakeOrigin.lean#L60).

### 2. The starting triangle cannot grow without bound

Restrict attention to final distances $`\ell\le r\le B`$ with $`0<\ell\le B`$. A [uniform upper bound on the duration](LineupTime.md) and [a bound on displacement](../ThreeBody/RemainingDistance.lean#L61) limit the diameter of every possible starting triangle. The initial potential fixes a positive minimum separation. One danger remains. A sequence of starting triangles could flatten into a straight line, so the limiting release would already be lined up.

### 3. A nearly flat triangle would give the colliding pair a net turn

For two bodies to meet, the angular momentum of their relative motion must [tend to zero](../ThreeBody/BinaryImpulse.lean#L27). It also starts at zero. Until they meet, the third body's gravity exerts a torque on the pair. With a fixed choice of orientation its sign depends on which of $`a`$ and $`c`$ is larger. Its magnitude is proportional to

```math
\text{area of the triangle}\ \left|c^{-3}-a^{-3}\right|.
```

Here is why a nearly flat release would make cancellation impossible.

1. The two distances to body 1 [stay bounded away from zero](../ThreeBody/BinaryBand.lean#L86). Near the end they tend to $`r\ge\ell`$ with a uniform displacement bound. Earlier in the fall, if $`s`$ units of time remain, the kinetic energy $`K`$ and moment of inertia $`I`$ satisfy [the estimate](../ThreeBody/RemainingSpeed.lean#L40) $`2Ks^2\le I`$. Energy conservation then [bounds all three distances from below](../ThreeBody/RemainingGap.lean#L74).
2. The [area never increases](../ThreeBody/FlatBand.lean#L31). If it starts sufficiently small, side $`b`$ cannot tie for longest. Such a tie with both outer distances bounded below [requires positive area bounded away from zero](../ThreeBody/FlatBand.lean#L64). Since $`b`$ ends at zero, it stays shorter than the longer outer distance.
3. Set aside a short final interval. On the rest, all sides have a common positive lower bound. [Heron's formula](../ThreeBody/FlatForce.lean#L15) now keeps $`a^2-c^2`$ away from zero if the starting triangle is sufficiently flat. The torque has a fixed sign there.
4. On a fixed initial interval the factor $`|c^{-3}-a^{-3}|`$ has a [positive lower bound](../ThreeBody/FlatForce.lean#L60). It has a finite upper bound throughout. Choose the final interval short enough that even a torque of the opposite sign could not cancel the initial contribution. The decreasing area [makes this comparison valid](../ThreeBody/SignedTorque.lean#L51) however small the starting area is. The interval is chosen before the final cutoff on flatness.

This contradicts zero angular momentum of the pair at both ends. Lean gives a [positive lower bound on the starting area](../ThreeBody/BinaryThickness.lean#L43) for the whole band of final distances.

### 4. There can be no gap

Every convergent sequence of attainable distances in the band now has a subsequence of starting triangles converging to a genuine triangle. Continuity gives the desired limiting record. Thus the attainable distances are [closed in the band](../ThreeBody/BinaryRay.lean#L21) as well as [open in it](../ThreeBody/BinaryRay.lean#L33). An interval cannot split into two disjoint nonempty open pieces. Choose a band joining a known small distance to any desired positive distance. [Every point of that band is attained](../ThreeBody/BinaryRay.lean#L50). Cycling the body labels handles the other two pairs.

## What if the time is known instead?

[Every positive duration works](../ThreeBody/DatedCollision.lean#L47) for the specified collision. A change of length scale changes the duration and energy together. Along a binary ray, the fixed-energy inverse is continuous and the first-lineup time has positive lower and finite upper bounds. Rescaling back to the requested distances therefore gives all positive times. The [time and energy comparison](../ThreeBody/TimeEnergy.lean#L56) pairs each time with exactly one negative energy.

For three distinct points on the line, [each time above a positive limit works](ArrivalTimes.md). As two bodies come together this limit tends to zero. Every collision target lies inside the attainable set at fixed negative energy. The [boundary curves](LineupBoundary.md) contain only lineups with three positive distances. The [snapshot guide](Snapshots.md) compares the three cases.

The argument ends at first contact. No rule for continuing a collision or prescribing velocities afterward enters the proof.
