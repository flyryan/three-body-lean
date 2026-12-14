# Where the two heavier bodies go

[The starting triangle](Burrau.md) · [Lean statements](../ThreeBody/SpatialBurrauFinalEllipse.lean) · [Axiom audit](AuditEllipse.md) · [Related calculations](References.md#burraus-pythagorean-triangle)

Follow mass 4 and draw the position of mass 5 relative to it. After mass 3 escapes, **the drawing approaches a single ellipse** with mass 4 at one focus. Every part of the ellipse gets traced again and again.

There are two different questions here. A moving point could stay close to an ellipse by hovering near one end. The proof also shows that it goes all the way around. Starting at any time $`s\ge72`$, look at the next 151 units of time.

* Every position of the pair’s relative motion during that interval lies within $`d(s)`$ of the ellipse.
* For every point of the ellipse, the interval contains a time when the pair’s relative position comes within $`d(s)`$ of that point.

```math
d(s)=\frac{194400}{(28+s-72)^2}.
```

For example, 10,000 time units after time 72, the distance in both statements is below 0.002. The starting triangle has sides 3, 4 and 5. The estimate is loose early on. **151 is an upper bound on the waiting time to see every direction.** It gives no precise orbital period.

[Lean proves both statements](../ThreeBody/SpatialBurrauWindows.lean) from the same escape conditions as the [all-time separation theorem](Burrau.md#what-the-theorem-says). The [application to the initial data](../ThreeBody/SpatialBurrauFinalEllipse.lean) uses the same finite test, including the [small three-dimensional changes of the launch](Burrau.md#what-changes-if-the-launch-is-imperfect). Each launch can have its own ellipse.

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

It remains to show that every ray actually occurs. The signed area rate $`x_1v_2-x_2v_1`$ keeps its sign and has magnitude at least $`1/6`$. The squared horizontal radius is less than 4. Their ratio gives an angular speed of at least $`1/24`$. In 151 units, that sweeps more than $`2\pi`$ radians.

To avoid choosing an angle discontinuously, [the proof](../ThreeBody/SpatialBurrauSweep.lean) assumes that a chosen ray is missed. On its complement a continuous half-angle takes values between $`-\pi/2`$ and $`\pi/2`$. The speed bound would force a change larger than $`\pi`$, a contradiction. Hitting the chosen ray [picks out the desired point](../ThreeBody/SpatialBurrauOrientedRay.lean).

The result [identifies exactly the set of positions approached arbitrarily late](../ThreeBody/SpatialBurrauRevisited.lean). It leaves open here which position the pair reaches at a prescribed future time on a limiting Kepler orbit. An [earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/285602) discusses that additional timing question for the exact release.
