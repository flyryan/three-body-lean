# Two nearly identical triangles and a factor of 49

[Project](../README.md) · [Main theorem](../ThreeBody/TiltAll.lean#L41) · [Factor of 49](../ThreeBody/TiltComparison.lean#L76) · [Proof index](ProofIndex.md#27-a-falling-triangle-with-one-distant-body) · [Run the examples](../checks/README.md#changing-the-starting-angle)

Hold two bodies one unit apart. Give them masses 1 and 2. Put a third body of mass 5 four units from the pair’s center of mass. Release all three from rest and stop the first time they lie on a line.

Where should the distant body start? Try two directions about 2.39° apart.

* **Perpendicular.** Draw a line through the pair’s center of mass at right angles to the pair. Put mass 5 on that line.
* **Equal distances.** Move mass 5 along its circle until it is equally far from masses 1 and 2. The perpendicular now meets the pair at its midpoint.

![The distant body starts across from the center of mass in the top triangle and across from the midpoint in the bottom triangle. The two close masses switch places in the final lineup.](data/angle-comparison.svg)

The [interval calculation](../checks/verify_angles.py) puts mass 2 in the middle in the first experiment and mass 1 in the second. The gap between them is about **46.64 times larger** in the first experiment.

Move the distant body farther away and repeat both experiments. The two directions get closer together. The ratio of the final gaps approaches **49**. [Lean proves this limit](../ThreeBody/TiltComparison.lean#L76) for every unequal pair of positive masses and every positive third mass. In the perpendicular experiment the heavier member ends up in the middle. In the equal-distance experiment it’s the lighter one, once the third body is sufficiently far away.

| Initial distance from the pair’s center of mass | Perpendicular gap divided by equal-distance gap |
|---:|---:|
| 4 | 46.63831832 |
| 16 | 48.40170291 |
| 64 | 48.86579096 |
| 256 | 48.96766865 |
| 1,024 | 48.99199757 |
| 4,096 | 48.99800448 |

The table gives rounded values for the masses in the picture. Both gaps are tiny. In the last row their sizes are about $`3.23\times10^{-30}`$ and $`6.60\times10^{-32}`$ of the starting gap.

## Why 49?

The two starts lie on opposite sides of a direction that makes the nearby bodies collide. Take the angle between the line along the pair and the line from its center of mass to the distant body. Use the cosine of this angle as the scale, so perpendicular gives zero. On this scale, as the third body recedes, the collision direction lies **seven eighths of the way** from perpendicular to equal distances.

The gap grows like the **square** of the distance from that dividing value on the scale of these two experiments. The two offsets are in the ratio seven to one. Squaring gives 49.

For equal masses the midpoint and the center of mass coincide. There is only one experiment. For a sufficiently distant third body, [the nearby pair collides at first alignment exactly when the starting angle is a right angle](../ThreeBody/TiltSymmetry.lean#L80). The ratio of two zero gaps is undefined.

## What Lean proves

Let the near masses be $`l,m`$ and the distant one $`n`$. The inner vector points from $`l`$ to $`m`$. The outer vector points from their center of mass to $`n`$. Write $`a_0,R_0`$ for their starting lengths and $`c`$ for the cosine of the angle between them. In the [Lean coordinates](../ThreeBody/TiltGeometry.lean#L20), the mass order is $`(n,l,m)`$ and $`G>0`$ is Newton’s gravitational constant. Put

```math
\varepsilon=\frac{a_0}{R_0},\qquad
M=\frac{m-l}{m+l},\qquad
s=G(l+m),\qquad \lambda=Gn,\qquad K=\frac{15\pi\lambda}{16s}.
```

Write $`T`$ for the first alignment time. Let $`q=a(T)/a_0`$ be the fraction of the inner gap remaining. At this alignment the distant body is still separate and the inner gap is shorter than either outer distance, for all sufficiently small $`\varepsilon`$. Use the sign $`\sigma=+1`$ when $`m`$ is in the middle, $`-1`$ when $`l`$ is in the middle, and zero at a pair collision.

### All noncollinear starts

[One estimate](../ThreeBody/TiltAll.lean#L41) applies uniformly over $`-1<c<1`$, even if the angle changes with the distance. The masses and gravity are fixed.

```math
\frac{\sigma\sqrt q}{\varepsilon^3}
=K\sqrt{\frac{1+|c|}{2}}
\left[c+\frac{7M}{16}(1-5c^2)\varepsilon\right]+o(\varepsilon).
```

Here [uniform](../ThreeBody/TiltAll.lean#L67) means that the error divided by $`\varepsilon`$ becomes as small as desired for **every** starting angle once the ratio is sufficiently small. The proof gives no numerical threshold. The start must be a triangle. An exactly collinear start would already be aligned at time zero.

* For [a fixed nonzero cosine](../ThreeBody/TiltClock.lean#L22), $`q/\varepsilon^6\to K^2 c^2(1+|c|)/2`$. The sign of $`c`$ eventually determines the middle body.
* For [starts near a right angle](../ThreeBody/TiltCritical.lean#L57) with $`c/\varepsilon\to v`$, the smaller scale is
  $`q/\varepsilon^8\to K^2(v+7M/16)^2/2`$.
  The sign of $`v+7M/16`$ gives the eventual middle body when that number is nonzero. A zero coefficient only says the gap is smaller still.
* For the two experiments, $`v=0`$ and [the equal-distance value](../ThreeBody/TiltSymmetry.lean#L55) $`v=-M/2`$. The two offsets are $`7M/16`$ and $`-M/16`$. This gives the [opposite outcomes](../ThreeBody/TiltComparison.lean#L37) and their [ratio](../ThreeBody/TiltComparison.lean#L76).

The [seventh power in the boundary calculation](ClosePair.md) uses a different measurement. It divides the final gap by the whole span of the lineup and takes a flat limit first.

### Actual collisions

[For every sufficiently small positive ratio](../ThreeBody/TiltExistence.lean#L53) there is a starting angle that gives a collision at the first lineup. [Every such angle](../ThreeBody/TiltCritical.lean#L44) satisfies

```math
c_{\rm collision}=-\frac{7M}{16}\varepsilon+o(\varepsilon).
```

The argument brackets the collision. At either margin of a narrow interval around this slope, a different member of the pair ends up in the middle. So the difference of the two final outer distances changes sign. [It varies continuously](../ThreeBody/TiltExistence.lean#L25). Where it vanishes, the close pair must coincide since either outer distance exceeds the inner gap. This proves existence. The argument by itself leaves open whether unequal masses could give more than one collision angle at the same initial ratio.

### The clock

If the pair fell alone, it would collide after $`T_0=a_0^{3/2}\pi/(2\sqrt{2s})`$. The [leading change in time](../ThreeBody/TiltClock.lean#L37) is

```math
\frac{T-T_0}{T_0}=
\frac{11\lambda}{32s}(3c^2-1)\varepsilon^3+o(\varepsilon^3).
```

For a fixed angle, the third body advances the first lineup if $`3c^2<1`$ and delays it if $`3c^2>1`$. At equality the cubic term vanishes. The formula gives no sign there.

## How the proof handles a near miss

1. [Change the length unit](../ThreeBody/TiltScale.lean#L57) to make the starting gap one. [Newton’s laws](../ThreeBody/TiltLaw.lean#L30) then give equations for the gap, closing speed, angular momentum and the sine and cosine of the angle. The strong attraction inside the pair [cancels out of the equation for its center of mass](../ThreeBody/TiltOuter.lean#L25).
2. The distant body pulls on both members of the pair. The small difference between those pulls turns the pair. The [first correction to that turning force](../ThreeBody/TiltSeries.lean) contains the mass difference. Integrating the torque accounts for the shift away from a right angle.
3. Near a collision the speed can grow without bound. [Two components of the eccentricity vector](../ThreeBody/ObliqueLenz.lean) control the turn. The [signed square root](../ThreeBody/ObliqueAll.lean#L76) keeps track of which member comes out in the middle, even when the remaining distance is extraordinarily small. At a collision the proof uses one-sided limits and assigns no physical velocity at impact.

## What the computer checks separately

[The numerical check](../checks/verify_angles.py) uses the planar Levi-Civita change of coordinates. The inner vector is the complex square of a vector $`u`$. The physical clock advances at rate $`|u|^2`$ in the new time variable. Two scalar factors multiply to the signed triangle area times a positive factor. The code establishes a first zero of one factor while the other is still positive. If it cannot separate the zeros, it reports an unresolved case. That is why the exact collision argument matters.

The checks cover 18 pairs of starts for three mass triples. Six cases repeat at higher precision and smaller steps. Fourteen runs check the angle and timing formulas, including almost straight triangles, and four more exchange the two masses and change gravity. Five examples agree with the ordinary equations for the gap, time and identity of the middle body. Both numerical methods use the same interval integration library. The Lean proof uses neither calculation.

## Context and limits

In [*From Brake to Syzygy*, p. 13](https://arxiv.org/pdf/1109.1089#page=13), Moeckel, Montgomery and Venturelli describe a concentration of first alignments near binary collision in their equal-mass examples. The estimates here quantify what happens in a specific family with one distant body. They give no frequency for randomly chosen triangles. Independent review of the statements and their relation to the literature remains open.

All three bodies start from rest. The result stops at the first alignment. It leaves the general problem of arbitrary starting velocities and later encounters open.
