# Which way did we miss the velocity?

[Starting data](Collisions.md#an-example-with-exact-starting-data) · [Main theorem](../ThreeBody/SpatialSpacingResults.lean#L26) · [All 76 proofs](AuditSpacing.md)

**Imagine two launches with the same tiny error in opposite directions.** The intended sideways velocity makes two bodies pass closer and closer forever, without touching. Set the velocity a little too low and the closest distance is approximately proportional to the square of the error. Set it a little too high and the bodies come much closer. They can even collide.

Here “higher” means a larger signed velocity. The intended velocity is negative. Both errors can leave the pair moving in the same direction at launch.

## How far apart are the collision velocities?

In [this family](Collisions.md#the-collision-sequence), A escapes while B and C stay together. Let $`k`$ be the sideways velocity of C relative to B, with $`-0.01\le k\le0.01`$. We can fix the outward speed $`p\ge1`$ of A or the total energy $`E\ge-2/3`$. In the second case, the outward speed adjusts as we vary $`k`$.

Count passes from zero. The unique velocity for contact on pass $`n`$ is $`k_n`$. These velocities decrease to the intended velocity $`k_{\ast}`$. The [two limits](../ThreeBody/SpatialSpacingLaws.lean#L29) use the **same** positive constant.

```math
\begin{gathered}
\lim_{n\to\infty}(n+1)^2(k_n-k_{\ast})=c,\\[5pt]
\lim_{n\to\infty}(n+1)^3(k_n-k_{n+1})=2c.
\end{gathered}
```

For large pass numbers, doubling the number leaves about a quarter of the distance to the limit and an eighth of the space between adjacent collision velocities.

On the intended launch let $`t_n`$ be the time of pass $`n`$, $`P`$ the limiting period and $`D=\lim t_n^4 r(t_n;k_{\ast})`$, where $`r`$ is the B–C distance. Let $`s`$ be the [slope of the final signed angular momentum](Sensitivity.md#one-multiplier-for-all-three) per unit of reduced mass at $`k_{\ast}`$. The [constants in launch units](../ThreeBody/SpatialSpacingLaws.lean#L35) are

```math
c=\frac{2\sqrt{D}}{P^2s},\qquad Q=\frac{s^2}{4}.
```

## What happens after a small error?

Write $`M(k)=\inf_{t\ge0}r(t;k)`$ for the [greatest lower bound on separation](../ThreeBody/SpatialSmoothClosest.lean#L26). The pair can get arbitrarily close to that bound even when it never reaches it. In particular $`M(k_{\ast})=0`$.

For a positive error size $`h`$ tending to zero, Lean proves

```math
\frac{M(k_{\ast}-h)}{h^2}\longrightarrow Q,\qquad
\frac{M(k_{\ast}+h)}{h^2}\longrightarrow 0.
```

On the higher side, [the sharp upper limit](../ThreeBody/SpatialSpacingResults.lean#L34) of $`M(k_{\ast}+h)/h^3`$ is $`Q/c`$. There is no single multiplier for the cube. **Every value from zero through $`Q/c`$ occurs as a limit**, even if we insist on [rational sideways velocities that avoid every collision](../ThreeBody/SpatialSpacingCluster.lean#L53). This is an existence result for sequences of velocities. It gives no algorithm for producing their digits. At fixed energy the corresponding outward speeds need not be rational.

The reason is simple. Above the intended velocity there are infinitely many settings at which the bodies collide. For a given setting, the closest approach depends on how near it is to either end of the interval between two of those settings.

## Between two successive collisions

Within each interval, [the best clearance occurs at exactly one velocity](Closest.md#how-much-room-is-there-between-collisions). The two passes tie there. This gives a bound even for the first interval.

Choose a fraction $`x_n`$ of the way from $`k_{n+1}`$ to $`k_n`$, giving a velocity $`u_n`$. If $`x_n\to x`$ with each $`x_n\in[0,1]`$, [the exact limit](../ThreeBody/SpatialSpacingProfile.lean#L47) is

```math
\lim_{n\to\infty}\frac{M(u_n)}{(u_n-k_{\ast})^3}
=\frac{Q}{c}\big(2\min(x,1-x)\big)^2.
```

| Position in the interval | Limit as a fraction of the upper limit |
| --- | --- |
| Either endpoint | 0 |
| One quarter or three quarters | 1/4 |
| Halfway | 1 |

At the midpoint, [the closest distance over the entire flight](../ThreeBody/SpatialSpacingResults.lean#L39) is about $`1/(n+1)^2`$ times the [limiting distance on late passes](../ThreeBody/SpatialSpacingRelative.lean#L27). That distinction matters when using a calculator that targets the late passes. These formulas describe limits. They give no particular pass number at which a chosen percentage accuracy begins.

## Why the second limit needs a proof

Two small errors in the estimates for $`k_n`$ and $`k_{n+1}`$ could exceed the entire difference between them. Subtracting the first limit from a shifted copy would lose the information we need.

1. On the intended trajectory, measure the change in signed angular momentum between consecutive close passes. [Sampling the periodic part at matching phases](../ThreeBody/SpatialSpacingCalendar.lean#L60) and [integrating the torque](../ThreeBody/SpatialSpacingGain.lean#L39) give the leading change over one orbit.
2. Compare this with the launch that collides on pass $`n`$. A [bound on the timing error](../ThreeBody/SpatialSpacingError.lean#L51) controls both endpoints. The [difference between the two changes](../ThreeBody/SpatialSpacingTransfer.lean#L53) vanishes even after [multiplication by the cube of the pass count](../ThreeBody/SpatialSpacingCycle.lean#L62).
3. At the collision the signed angular momentum is zero. [Dividing the change by the slope with respect to launch velocity](../ThreeBody/SpatialSpacingAdjacent.lean#L53) gives the spacing. The [distance law](Sensitivity.md#the-three-distances) then converts the nearest velocity error into a physical separation.

The argument uses the stated continuation through a binary collision. A first collision or the absence of one can be read before any choice about what happens afterward.

## When is the closest pass?

[The timing formula](Windows.md#predicting-the-times) uses the same offset constant and the period of the limiting orbit. It works even when two passes tie for closest.

## How often do close approaches occur?

If the velocity is chosen uniformly, [the spacing gives a probability](Chance.md) for the pair to pass within a chosen distance at some finite time. This question counts a launch once even if the pair returns many times.

## Check the statements

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialSpacingResults
lake env leanchecker --fresh ThreeBody.SpatialSpacingResults
```

[Fixed speed](../ThreeBody/SpatialSpacingResults.lean#L61) and [fixed energy](../ThreeBody/SpatialSpacingResults.lean#L64) are both instances of [the same theorem](../ThreeBody/SpatialSpacingResults.lean#L57). For a reader checking the scope, the rational condition is on $`k`$, each launch in the sequence has positive clearance, and the zero limit of a ratio need not mean that any of those launches collides.
