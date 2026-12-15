# Where the two heavier bodies go

[The starting triangle](Burrau.md) · [Two-unit theorem](../BurrauTiming.lean#L16) · [Verification](Kernel.md#the-escape-speed-and-two-unit-windows) · [Ellipse proof](AuditEllipse.md) · [Time estimates](AuditDeparture.md)

Follow mass 4 and draw the position of mass 5 relative to it. After mass 3 escapes, **the drawing approaches a single ellipse** with mass 4 at one focus. Every part of the ellipse gets traced again and again.

Staying close to an ellipse could mean hovering near one end. The proof shows that the pair goes all the way around. Start at any time $`s\ge72`$ and look at the next **two units of time**.

* Every position of the pair’s relative motion during that interval lies within $`d(s)`$ of the ellipse.
* For every point of the ellipse, the interval contains a time when the pair’s relative position comes within $`d(s)`$ of that point.

```math
d(s)=\frac{194400}{(28+s-72)^2}.
```

For example, 10,000 time units after time 72, the distance in both statements is below 0.002. The starting triangle has sides 3, 4 and 5. The estimate is loose early on. Two units is an upper bound on the wait to see every direction. The actual orbital period could be shorter.

[Lean proves both statements](../ThreeBody/SpatialBurrauTwoUnits.lean) from the [escape conditions](Burrau.md#what-the-theorem-says). The [final proof](../BurrauTiming.lean) applies them to the exact release and a [small spatial neighborhood](Burrau.md#what-changes-if-the-launch-is-imperfect). Each launch can have its own ellipse.

## How a fixed ellipse emerges

Write $`x=q_5-q_4`$ and $`v=\dot x`$. The subscripts here identify the bodies by **mass**. Compute two vectors from their relative position and velocity.

```math
h=x\times v,\qquad
e=\left(\frac{\lVert v\rVert^2}{9}-\frac1{\lVert x\rVert}\right)x
   -\frac{x\cdot v}{9}v.
```

The first gives the normal to the instantaneous orbital plane. The second describes the shape and orientation of the ellipse that the pair would follow if mass 3 vanished at that instant. Both change because mass 3 pulls on the two bodies with slightly different forces.

[The difference in those forces](../ThreeBody/SpatialBurrauConicBounds.lean) gives a bound on each vector’s rate of change. Put $`u=28+t-72`$. The two rates are at most $`48/u^3`$. Integrating from time $`t`$ to infinity gives limits $`A,B`$ with

```math
\lVert h(t)-A\rVert\le\frac{24}{u^2},\qquad
\lVert e(t)-B\rVert\le\frac{24}{u^2}.
```

[Lean checks](../ThreeBody/SpatialBurrauElliptic.lean) that $`|A_z|>1/5`$, $`A\cdot B=0`$ and $`\lVert B\rVert<997/1000`$. The limiting curve consists of all $`X`$ satisfying

```math
A\cdot X=0,\qquad
\lVert X\rVert+B\cdot X=\frac{\lVert A\rVert^2}{9}.
```

This is the focus equation of an ellipse, allowing a circle if $`B=0`$. For any unit direction $`n`$ in the plane, the required radius is $`\lVert A\rVert^2/(9(1+B\cdot n))`$. Its denominator is positive in every direction.

## Why the pair visits every part

[Project vertically](../ThreeBody/SpatialBurrauProjection.lean) onto the plane perpendicular to $`A`$. This works even for a tilted plane because $`A_z`$ stays away from zero. Rescale along the ray from the focus to reach the limiting curve. [The two corrections together](../ThreeBody/SpatialBurrauTracking.lean) cost at most $`d(t)`$ in distance.

One quick argument uses the slowest possible angular speed. The signed area rate $`x_1v_2-x_2v_1`$ keeps its sign and has magnitude at least $`1/6`$. The squared horizontal radius is less than 4. Their ratio gives an angular speed of at least $`1/24`$. This gives a first bound of 151 time units for a full turn.

To avoid choosing an angle discontinuously, [the proof](../ThreeBody/SpatialBurrauSweep.lean) assumes that a chosen ray is missed. On its complement a continuous half-angle takes values between $`-\pi/2`$ and $`\pi/2`$. The speed bound would force a change larger than $`\pi`$, a contradiction. Hitting the chosen ray [picks out the desired point](../ThreeBody/SpatialBurrauOrientedRay.lean).

## Why two units suffice

The pair moves slowly near the far end of its ellipse and rapidly at the near end. A bound that treats the entire orbit as if the bodies were moving at their slowest loses most of that information.

The [sharper calculation](../ThreeBody/SpatialBurrauAnomaly.lean) uses the clock of the ellipse the pair would follow if the escaping body vanished at that instant. Put $`k=\sqrt{18/\lVert x\rVert-\lVert v\rVert^2}`$. The mean angular rate of this clock is $`k^3/9\ge9/2`$.

Pick any direction that the pair might miss. [Track the angle to that direction](../ThreeBody/SpatialBurrauMarkRates.lean) in coordinates that stay defined even for a circular orbit. Subtract the [time correction](../ThreeBody/SpatialBurrauAnomalyMotion.lean) $`k(x\cdot v)/9`$, which has magnitude at most 1. While the direction is missed, the corrected reading must stay between $`-(\pi+1)`$ and $`\pi+1`$. The [rate estimate](../ThreeBody/SpatialBurrauReading.lean) accounts for the third body’s attraction. Its effect is small enough that the reading increases by at least $`21/5`$ per unit of time.

In two units the reading would increase by at least 8.4. Its entire allowed range has width $`2(\pi+1)<8.4`$. [That contradiction](../ThreeBody/SpatialBurrauShortSweep.lean) proves that every direction occurs.

The result [identifies exactly the set of positions approached arbitrarily late](../ThreeBody/SpatialBurrauRevisited.lean). A [separate argument](Kepler.md#restoring-physical-time) also identifies a unique periodic motion at the same physical time, with errors in position and velocity of order $`t^{-2}`$. An [earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/285602) discusses the timing question for the exact release.
