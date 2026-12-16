# How a collision turns into a near miss

[The family](../ThreeBody/SpatialAxisLaunch.lean#L29) · [Distance bounds](../ThreeBody/SpatialAxisThreshold.lean#L50) · [Exact prediction from an interval program](Names.md) · [Proof index](AuditAxis.md)

Start two bodies one unit apart. Give them opposite sideways velocities. A third body is leaving but still pulls on both. **At zero sideways speed, the pair collides over and over. At every nonzero speed in this family, they never touch.** For small speeds the closest distance is very nearly a quarter of the squared relative speed.

For example, at a relative speed of $`1/100`$ the closest separation in **any** six consecutive units of future time lies between $`0.00002500046875`$ and $`0.000025000834`$. These are rounded outward from the formula below. The estimate applies just as well a million cycles later.

## The launch

All three masses and the gravitational constant equal one. Choose $`|u|\le 1/2`$. Only two velocity components vary.

| Body | Position | Velocity |
| --- | --- | --- |
| A | $`(24,0,0)`$ | $`(1,0,0)`$ |
| B | $`(0,-1/2,0)`$ | $`(0,0,-u/2)`$ |
| C | $`(0,1/2,0)`$ | $`(0,0,u/2)`$ |

Write $`r(t)`$ for the distance from B to C. [All three bodies have positions for every future time](../ThreeBody/SpatialAxisControl.lean#L55), with the usual [continuation at binary contacts](Spatial.md). A stays at least $`22+4t/5`$ from each other body and $`r(t)<9/8`$ for all $`t\ge0`$. The [total energy](../ThreeBody/SpatialAxisLaunch.lean) is negative throughout the family.

## The turning point

For **every** $`s\ge0`$ the [minimum over a six-unit interval](../ThreeBody/SpatialAxisThreshold.lean#L50) satisfies

```math
\frac{u^2}{4}+\frac{3u^4}{64}
\ \le\ \min_{s\le t\le s+6}r(t)
\le\ \frac{u^2}{4}+\frac{u^4}{12}.
```

There is also a [local minimum strictly inside the interval](../ThreeBody/SpatialAxisPericenter.lean#L63) satisfying the same bounds. The leading coefficient $`1/4`$ is forced by these inequalities as $`u\to0`$. The two fourth-order constants bound the error. No claim of optimality is made for those constants or the length of the interval.

* If $`u=0`$, there is [an actual collision](../ThreeBody/SpatialAxisThreshold.lean#L41) in every open interval $`(s,s+4)`$.
* If $`u\ne0`$, the lower bound is strictly positive. In fact [every point in the maximal domain is free of collisions](../ThreeBody/SpatialAxisControl.lean#L90), including before the start.

## Why the estimate holds

Rotating the configuration half a turn about the first coordinate axis swaps B and C. Uniqueness [preserves this symmetry](../ThreeBody/SpatialAxisSymmetry.lean#L53). The two distances to A stay equal. A changes the motion of the pair, but its differential pull lies along the line from B to C, so it applies [zero torque](../ThreeBody/SpatialAxisConservation.lean#L35) to their relative motion. The specific angular momentum stays exactly $`(u,0,0)`$. At collision that quantity is zero.

When the pair is apart, let $`x=q_C-q_B`$. [Energy and angular momentum](../ThreeBody/SpatialAxisMinimum.lean#L54) give

```math
\begin{gathered}
-\frac{13}{3}\le \lVert x'\rVert^2-\frac4r\le-3,\\[5pt]
u^2=r^2\lVert x'\rVert^2-(x\cdot x')^2.
\end{gathered}
```

Consequently $`u^2\le4r-3r^2`$. First use $`r\ge u^2/4`$, then substitute it in the squared term to obtain the [lower bound](../ThreeBody/SpatialAxisMinimum.lean#L83).

For the other direction, if $`r\ge u^2`$ and there is no collision, the [second derivative of the distance](../ThreeBody/SpatialAxisVisits.lean#L33) is at most $`-3/4`$. That much downward curvature for four units of time contradicts the upper bound on $`r`$. For nonzero $`u`$, the pair must also [separate beyond a quarter unit](../ThreeBody/SpatialAxisExpansion.lean#L71) in every unit interval. Together these facts put a small minimum strictly between two larger values. At that minimum $`x\cdot x'=0`$, so $`4r-(13/3)r^2\le u^2`$. [Solving the two inequalities](../ThreeBody/SpatialAxisPericenter.lean#L32) gives the upper estimate.

## What if the energy and momenta have to stay fixed?

[Another launch family](VelocitySphere.md) preserves both, along with the initial expansion rate. The proof identifies every velocity that gives even one collision and bounds every close approach for the remaining velocities.

## Which search succeeds?

For an [explicit fraction](../ThreeBody/SpatialAxisRational.lean) in the stated range, the [three search results](../ThreeBody/SpatialAxisSearch.lean#L33) are exact. The negative-energy escape search and the bounded-pair search both succeed at finite stages. The search requiring a positive lower separation succeeds exactly when the numerator is nonzero.

The same velocities can be given by programs that supply better and better approximations. Then a finite computation may have no way to certify an exact zero. [Here is what Lean proves for that input format](Names.md).

## Reproduction

```sh
lake build ThreeBody.SpatialAxisSearch
lake env leanchecker --fresh ThreeBody.SpatialAxisSearch
```

[General limiting motion](Radial.md) · [A family with repeated collisions at three energy signs](Bounded.md) · [All checks](Verification.md)
