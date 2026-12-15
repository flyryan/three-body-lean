# How the angle of escape controls the closest passes

[The angle test](../ThreeBody/SpatialAverageGeometry.lean#L38) · [A launch that passes it](NearMisses.md) · [Proof index](AuditTorque.md)

Suppose A escapes from B and C at least linearly in time, B and C stay a bounded distance apart and the solution continues for all future times, with [continuation through isolated binary collisions](Bounded.md) allowed. All masses and the gravitational constant are positive. The motion can use three dimensions.

The [limiting motion of the pair](Radial.md) is periodic. If it follows an ordinary ellipse, the pair eventually stays a positive distance apart. If the ellipse flattens to a line, two directions matter.

* The escaping body's velocity relative to the pair tends to a nonzero vector $`W`$.
* The limiting motion of C relative to B runs along a ray of unit direction $`d`$.

**If this ray is neither parallel nor perpendicular to the escape direction, all sufficiently late encounters are near misses.** Their distances shrink like the inverse fourth power of elapsed time. The angle test by itself says nothing about earlier collisions. The [example with a proof starting at time zero](NearMisses.md) uses an additional argument.

## The distance formula

Write $`x=C-B`$ for the relative position, $`r=\|x\|`$, $`\kappa=G(m_B+m_C)`$ and $`a`$ for the semimajor axis of the limiting motion. The specific angular momentum $`J=x\times x'`$ extends by zero at a collision. In the case of a limiting line, define

```math
L=-\frac{15Gm_Aa^2}{4\|W\|^5}(W\cdot d)(d\times W),
\qquad D=\frac{\|L\|^2}{2\kappa}.
```

[The sharp limit theorem](../ThreeBody/SpatialAverageSharp.lean#L33) proves three statements.

1. $`t^2 J(t)\to L`$ as $`t\to\infty`$.
2. The times of local minimum distance are unbounded. Along them, $`t^4 r(t)\to D`$.
3. Over **all** times, $`\liminf_{t\to\infty}t^4 r(t)=D`$.

The number $`D`$ is positive [exactly when both angular factors are nonzero](../ThreeBody/SpatialAverageSharp.lean#L23). Then $`J`$ cannot vanish at late times. [Arbitrarily late collisions](../ThreeBody/SpatialAverageGeometry.lean#L24) require a parallel or perpendicular direction. When $`D=0`$ this calculation gives $`t^4r(t)\to0`$ along the minima. That alone leaves open whether the distances reach zero.

## Where the factor 15/4 comes from

Let $`Y`$ be A's position relative to the center of mass of B and C. Then $`Y/t\to W`$. Write $`X(t)`$ for the unique periodic approximation to $`x(t)`$ with $`\|x(t)-X(t)\|\to0`$. Define

```math
F(X)=\frac{3Gm_A}{\|W\|^5}(W\cdot X)(X\times W).
```

**1. Keep the leading torque.** Put $`u=(B-A)/t`$ and $`v=(C-A)/t`$. Both tend to $`-W`$. For positive $`b,c`$ let

```math
q(b,c)=\frac{b^2+bc+c^2}{(b+c)b^3c^3}.
```

The [exact identity](../ThreeBody/SpatialAverageTorque.lean#L32) for all sufficiently late times is

```math
t^3J'=Gm_A q(\|u\|,\|v\|)\big((u+v)\cdot x\big)(x\times u).
```

This expression stays defined at equal outer distances and [the derivative holds at an inner collision](../ThreeBody/SpaceFlyoutTorques.lean). As $`q(b,b)=3/(2b^5)`$ and $`X`$ ranges over a compact set, the [error in replacing the right side by](../ThreeBody/SpatialAverageExpansion.lean#L58) $`F(X(t))`$ tends to zero.

**2. Integrate in physical time.** For any positive period $`P`$ of $`X`$, write $`\bar F`$ for the time average of $`F(X)`$ over one period. The function $`F(X)-\bar F`$ has a bounded primitive. Its contribution to the integral from $`t`$ to infinity, weighted by $`s^{-3}`$, is $`O(t^{-3})`$. The remaining error contributes $`o(t^{-2})`$. [Lean proves the resulting average formula](../ThreeBody/SpatialAveragePeriodic.lean#L40) for both ordinary and radial limiting orbits.

```math
t^2(J_\infty-J(t))\longrightarrow
\frac{\bar F}{2}
=\frac1{2P}\int_0^P F(X(s))\,ds .
```

**3. Evaluate the radial average.** In the line case $`J_\infty=0`$ and $`X=a(1-\cos\psi)d`$, where $`\psi-\sin\psi=nt+\theta`$ and $`n=\sqrt{\kappa/a^3}`$. Physical time gives the extra weight $`1-\cos\psi`$.

```math
\frac1P\int_0^P\|X(s)\|^2\,ds
=\frac{a^2}{2\pi}\int_0^{2\pi}(1-\cos\psi)^3\,d\psi
=\frac52 a^2 .
```

The [antiderivative proof](../ThreeBody/SpatialAverageSquare.lean#L43) avoids dividing by the weight where it vanishes. Multiplying the torque factor 3, the integral factor 1/2 and this average gives [the coefficient above](../ThreeBody/SpatialAverageCoefficient.lean#L24).

**4. Evaluate actual minima.** With instantaneous specific energy $`h`$ of the pair, each late minimum satisfies $`\|J\|^2=r(2\kappa+2hr)`$. The energy tends to a finite negative limit and the minimum distances tend to zero. This proves [the limit at closest approach](../ThreeBody/SpatialAverageDistance.lean#L31). The late inequality $`\|J\|^2\le2\kappa r`$ gives [the lower limit over all times](../ThreeBody/SpatialAverageDistance.lean#L42).

## Scope and review

When the fourth-power coefficient is zero, [the next two distance estimates](LongRange.md#how-close-are-the-near-misses) distinguish exceptional near misses from [an exact symmetry that forces collisions](Recurrence.md).

The hypotheses already specify an escaping body and a bounded pair. The angle test uses their **limiting** directions. [The separate launch construction](NearMisses.md) bounds these directions from the initial data for a particular family. The proof gives no universal time at which a specified error tolerance is reached. The [arbitrary-mass construction](Integrals.md) also works in three dimensions. It gives [quantitative bounds](GapScale.md) even when the energy and angular momentum magnitude are prescribed.

[Chazy and Lévy](NearMisses.md#historical-scope) studied the small angular momentum and near-collision regime. Tidal forcing and averaging over a Kepler orbit are familiar tools in [distant encounters](https://arxiv.org/pdf/astro-ph/9506082#page=3). Here the error estimate comes directly from the Newtonian solution and allows the limiting orbit to pass through zero separation. The coefficient for actual minima and the exact hypotheses are the points to compare.

```sh
lake build ThreeBody.SpatialAverageGeometry
lake env leanchecker --fresh ThreeBody.SpatialAverageGeometry
```
