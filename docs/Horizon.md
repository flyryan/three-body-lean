# How far must the solver’s clock run?

[Project](../README.md) · [Motion in space](Spatial.md) · [Short steps](Steps.md) · [Proof index](ProofIndex.md#33-from-physical-time-to-the-solvers-clock) · [All audited steps](AuditHorizon.md)

A close pair can make a calculation take much longer. Near a collision the solver slows down its view of the motion. Its clock keeps ticking while ordinary time barely changes. At the exact instant of a two-body collision the rate of ordinary time drops to zero.

**When the system has nonzero angular momentum, the starting data alone give an upper bound on how far this second clock must run.** Choose any finite time, forward or backward. You need no estimate of the closest approach, which pair will meet or how many encounters there will be. [Lean checks the bound](../ThreeBody/SpatialHours.lean#L59).

Angular momentum here measures the net rotation of the three masses about their common center of mass. Two bodies can collide even when it is nonzero. All three cannot meet.

Once we have this time bound, we can [count how many series terms suffice](Plan.md) for a position forecast at a given accuracy.

## A severe test

Consider the [three-dimensional example with seven close passes](Seven.md). The masses are 3, 4 and 5. The requested time is 12. The system has very little angular momentum. A [calculation from the starting values](../checks/series/horizon.py) gives these rounded numbers.

| Quantity | Value |
| --- | ---: |
| Initial perimeter | 12 |
| A lower bound on the perimeter over the whole time interval | $`9.19\times10^{-14}`$ |
| Lower bound used to control the clock | $`6.08\times10^{-203}`$ |
| Upper bound on time in the solver’s clock | $`5.42\times10^{4674}`$ |

The last number is much too large for a practical forecast. It shows where the estimates lose accuracy. We first allow the system to shrink to a tiny fraction of its starting size. We then allow extreme motion within a close pair, and apply a worst-case clock rate over the entire interval. The actual motion may spend very little time in any of those conditions.

The [script](../checks/README.md#bounding-the-second-clock) reads no trajectory. The seven reported encounters come from [a different calculation](EncounterBudget.md). A guarantee about time or position does not count local minima of pair distances.

## Why the whole system cannot become too small

Let $`I`$ be the sum of each mass times its squared distance from the center of mass. At an ordinary instant $`r=I'/2`$ measures expansion or contraction. Let $`K`$ be twice the kinetic energy relative to that center, and $`E`$ the internal energy. Write $`J`$ for a nonzero component of angular momentum measured in directions $`x,y`$. Choose two perpendicular unit vectors, for example, and take

```math
j=\frac{J^2}{2(1+8\|x\|^2\|y\|^2)}.
```

[Remove the radial part of the velocity](../ThreeBody/SpatialSpinGap.lean#L24). This leaves the angular momentum unchanged. The remaining motion needs kinetic energy. The [resulting inequality](../ThreeBody/SpatialReserve.lean#L44) is $`r^2+2j\le IK`$. The proof uses a continuous expression for angular momentum that [survives every binary collision](../ThreeBody/SpatialReserve.lean#L25).

Set a time limit $`T\ge0`$ and define

```math
\begin{gathered}
a=\min\!\left(I_0,\frac{j}{2(1+|E|)}\right),\\[5pt]
C=|r_0|+|E|T.
\end{gathered}
```

At ordinary times $`r'=K/2+E`$. That bounds the [inward motion](../ThreeBody/SpatialRatio.lean#L42) by $`r\ge-C`$. Whenever $`I\le a`$, the ratio

```math
\frac{I}{\big(j+\min(r,0)^2\big)^2}
```

[can only increase or stay constant](../ThreeBody/SpatialRatio.lean#L28). During contraction, the sign follows from $`I(K+2E)\ge r^2+j`$. During expansion the denominator is constant. The ratio is continuous at a collision, so the same comparison works across one.

Start the comparison at [the last time the system entered this size range](../ThreeBody/SpatialRatio.lean#L52). This gives the [explicit bound](../ThreeBody/SpatialHorizonFloor.lean#L43)

```math
I(t)\ge a\left(\frac{j}{j+C^2}\right)^2.
```

The same argument works in reverse time. This controls the perimeter, the sum of the three distances. **Any one of those distances can still be zero.**

## Why a close pair cannot hold up the clock indefinitely

1. **Watch the third body.** Whenever two bodies are close, the perimeter bound keeps the third far enough from both. [Its acceleration stays bounded](../ThreeBody/SpatialMomentum.lean#L32). On the last entry into such a visit, energy bounds the starting momentum. If the visit began before the calculation, use the given momentum instead. The [change in momentum](../ThreeBody/SpatialWindow.lean#L16) depends on the time spent there. There is no sum of penalties for previous visits.
2. **Control the size of the state.** This gives [a linear upper estimate for the square root of one plus the inertia](../ThreeBody/SpatialCeiling.lean#L53) with coefficients fixed for the chosen horizon. From it we get [bounds on the regularized coordinates](../ThreeBody/SpatialCap.lean#L35), including at contact.
3. **Bound the clock.** The solver stores a normalized state with a positive final coordinate $`h`$. With $`R`$ the physical perimeter, the [previous estimates](../ThreeBody/SpatialProtection.lean#L41) give a common positive lower bound $`b`$ for $`h`$ and $`h^3R`$.

The last step needs more than a bound on the instantaneous rate. In the regularized variables each edge length is a squared norm. If one root is tiny, [its derivative must be large enough](../ThreeBody/SpaceMeterFlow.lean#L16). Two other edges stay away from zero. A [quarter of each sufficiently short interval](../ThreeBody/SpaceMeterCubic.lean#L34) therefore has a definite minimum rate of advance. With $`s`$ the solver’s clock and $`t(s)`$ ordinary time, Lean proves

```math
t(s+u)-t(s)\ge g\,u^3,\qquad 0 < u\le \rho.
```

Both [constants](../ThreeBody/SpaceMeterData.lean#L17) are explicit functions of the masses, gravitational constant, energy and $`b`$. A constant positive lower bound on the rate would fail at contact. The [cubic estimate](../ThreeBody/SpaceMeterCubic.lean#L52) works there too.

[Adding up short intervals](../ThreeBody/SpaceMeterLong.lean#L78) gives a limit on the amount of auxiliary time required to reach any requested time between $`-T`$ and $`T`$,

```math
|s|\le \max\!\left(\rho,\frac{2T}{g\rho^2}\right).
```

Every step of the argument uses the numerical units supplied at the start. Changing units changes these conservative bounds. When angular momentum is zero, this particular size estimate gives no positive guarantee. The [series itself](Series.md) still describes the motion up to a possible total collision.
