# How a small change in launch velocity changes the closest approach

[The classification](Collisions.md) · [Main theorem](../ThreeBody/SpatialSmoothResults.lean#L28) · [The statement in physical time](../ThreeBody/SpatialSmoothPhysical.lean#L28) · [Proof index](AuditSensitivity.md)

**Aiming for a collision on a late pass?** If you halve the error in the starting velocity, the gap on that pass shrinks to about a quarter. To estimate how close the pair will ever get, you have to measure the error from the nearest of all the collision velocities, including their limit. The same multiplier works for both questions.

[Choosing a launch for a particular gap](Aiming.md) gives the inverse calculation, including a whole range of velocities that avoid contact.

## The three distances

Use [these starting data](Collisions.md#the-collision-sequence). B and C start one unit apart. Their relative sideways velocity is $`k`$. The distant body A moves outward. We may hold its speed $`p\ge1`$ fixed or hold the total energy $`E\ge-2/3`$ fixed. More generally, we may set $`p=\varphi(k)\ge1`$ with $`|\varphi(k)-\varphi(l)|\le3|k-l|`$ on $`[-0.01,0.01]`$ and require $`\varphi`$ to be continuously differentiable in the interior.

Count the first close pass as $`n=0`$. For each $`n`$ there is one velocity $`k_n`$ that causes contact on that pass. These velocities decrease to $`k_{\ast}`$, the unique launch with infinitely many shrinking gaps and no collision.

| Question | Distance | Velocity error |
| --- | --- | --- |
| How close on [pass number n](../ThreeBody/SpatialSmoothParabola.lean#L29)? | $`r_n(k)`$ | $`\vert k-k_n\vert`$ |
| What do the [successive minimum distances tend to](../ThreeBody/SpatialSmoothLate.lean#L29)? | $`\liminf_{t\to\infty}r(t;k)`$ | $`\vert k-k_{\ast}\vert`$ |
| How close [at any time from launch onward](../ThreeBody/SpatialSmoothPrice.lean#L39)? | $`\inf_{t\ge0}r(t;k)`$ | $`\mathop{\mathrm{dist}}\nolimits(k,\{k_{\ast},k_0,k_1,\ldots\})`$ |

The distinction matters. At $`k_n`$ the first and third distances vanish. The second is positive because a collision occurs only once on that launch. At $`k_{\ast}`$ the second and third vanish, yet every individual gap is positive. In a trajectory with a collision the later passes refer to the [regularized continuation](Collisions.md#the-collision-sequence).

## One multiplier for all three

Let $`F(k)`$ denote the final signed angular momentum of the inner pair per unit of reduced mass. It measures the limiting strength and direction of the pair’s rotation. The [derivative exists](../ThreeBody/SpatialSmoothDerivative.lean#L27) and is [continuous](../ThreeBody/SpatialSmoothContinuity.lean#L42) throughout the open interval, including at the collision velocities. [Lean checks the bounds](../ThreeBody/SpatialSmoothDerivative.lean#L55)

```math
\frac{159}{160}\le F'(k)\le\frac{161}{160}.
```

Write $`s=F'(k_{\ast})`$. As $`k\to k_{\ast}`$, each distance in the table divided by the square of its own nonzero velocity error tends to **the same number** $`s^2/4`$. For the first row, let $`n\to\infty`$ as well. The velocity may change with every pass and the error may shrink arbitrarily fast.

The [uniform formulation](../ThreeBody/SpatialSmoothPhysical.lean#L28) includes zero errors. Given any $`\varepsilon>0`$, for all sufficiently close launches and all sufficiently late passes the first and third rows satisfy

```math
\left(\frac{s^2}{4}-\varepsilon\right)d^2
\quad\le\quad \text{distance}\quad\le\quad
\left(\frac{s^2}{4}+\varepsilon\right)d^2
```

with $`d`$ taken from the corresponding row. For a specific finite pass or velocity, use the [explicit bounds](Collisions.md#how-close-can-they-ever-get). This limit theorem gives no numerical threshold for a chosen $`\varepsilon`$.

## Where the collision velocities accumulate

On the launch $`k_{\ast}`$, let $`t_n`$ be the time of pass $`n`$, $`P`$ the limiting period, and $`D=\lim t_n^4 r_n(k_{\ast})>0`$. The [exact coefficient for the starting velocity](../ThreeBody/SpatialSmoothPhysical.lean#L52) is

```math
\lim_{n\to\infty}(n+1)^2(k_n-k_{\ast})=c,\qquad
c=\frac{2\sqrt D}{P^2s}>0.
```

This measures how far a collision velocity is from the limit. To get [the distance between consecutive collision velocities](Spacing.md#how-far-apart-are-the-collision-velocities), we also need to know how much angular momentum changes over one orbit.

## A parabola for late passes

Imagine repeating the experiment with a slightly different launch $`u_n`$ for each pass number. If $`(n+1)^2(u_n-k_{\ast})\to a`$, then [the scaled gap approaches a parabola](../ThreeBody/SpatialSmoothParabola.lean#L43).

```math
(n+1)^4 r_n(u_n)\ \longrightarrow\ \frac{s^2}{4}(a-c)^2.
```

Taking $`u_n=k_{\ast}`$ gives the fourth-power decay $`D/P^4`$ in pass number. Taking $`u_n=k_n`$ gives an exact collision every time we repeat the experiment. Other sequences with $`a=c`$ can have strictly positive gaps that shrink faster than $`(n+1)^{-4}`$. A zero limit alone cannot establish contact.

## Why the derivative exists

1. [Change the clock and coordinates](../ThreeBody/SpatialSmoothData.lean#L25). The equations track the separation and its radial motion as separate variables. The only divisions by a distance in the force field involve the faraway body. [These distances stay positive](../ThreeBody/SpatialSmoothField.lean#L39) even as the pair touches.
2. [Compare two nearby launches](../ThreeBody/SpatialSmoothFamily.lean#L49) over any finite interval in that clock. The proof controls the difference quotients directly, allowing either trajectory to collide. It proves differentiability of the signed angular momentum. Physical velocities can diverge at contact.
3. [Control everything after a finite time](../ThreeBody/SpatialSmoothTail.lean#L51). At regular time $`u`$, the error in the slope between any two different launches is at most $`3/(480+9u/20)`$. Crucially, this bound holds no matter how close the launches are. The same idea [controls the slope on a numbered pass](../ThreeBody/SpatialSmoothFactor.lean#L47).
4. At a close pass with signed angular momentum $`j`$, [the error in using the quadratic formula](../ThreeBody/SpatialTuneFormula.lean#L61) $`j^2/4`$ for the gap is at most $`j^4/15`$. [Any fixed number of early passes](../ThreeBody/SpatialSmoothClosest.lean#L44) stays away from contact near the tuned launch. This lets us take the infimum over the entire future.

## Scope and review

[Jacques Lévy’s 1943 thesis, sections 15–19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=37) uses continuity in the initial conditions to study arbitrarily close passes and changes in the limiting sense of rotation. The specific questions for comparison here are the derivative bound across collision launches, the coefficient in the starting velocity, and the uniform gap estimates. This account makes no priority claim.

The [fixed-speed](../ThreeBody/SpatialSmoothResults.lean#L47) and [fixed-energy](../ThreeBody/SpatialSmoothResults.lean#L50) statements use the same equal masses and geometry throughout. [Calculating a velocity](Wave.md) and deciding an exact equality from [approximate data](Names.md) are separate problems.

## Reproduction

From the repository root with [Lean installed](Verification.md), run

```sh
lake build ThreeBody.SpatialSmoothResults
lake env leanchecker --fresh ThreeBody.SpatialSmoothResults
```

The [75 declarations](AuditSensitivity.md) are also in the [project audit](../Audit.lean). All conclusions on this page are theorems or consequences of the displayed limits. They require no numerical trajectory data.
