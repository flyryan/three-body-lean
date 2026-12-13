# Can the solver promise an answer before it starts?

[Project](../README.md) · [Run the test](../checks/README.md#checking-a-time-before-running-the-forecast) · [Proof index](ProofIndex.md#40-checking-a-time-before-running-the-forecast) · [All audited steps](AuditSafety.md)

A pair of bodies can collide and keep going under the [continuation rules](Spatial.md). The forecast has to stop if all three meet. With zero angular momentum, how can we tell if the system lasts long enough to answer a question about a particular time?

**A simple curve gives a lower bound on how spread out the bodies will be.** The [program](../RunPositions.lean) checks whether the curve stays above zero all the way to the requested time. If it does, [Lean proves](../ThreeBody/SpatialExactWindow.lean#L75) the motion lasts at least that long. The test works forward and backward. It needs just the original masses, positions, velocities, gravity and time.

## An example at the boundary

Put three unit masses at rest on a line at −1, 0 and 1, and set the gravitational constant to 4/5. The center of mass is at 0. The sum of mass times squared distance from that center starts at 2. It would have to fall to zero for all three bodies to meet.

In this example the lower bound is $`2-2t^2`$. At time 0.99 the bodies still have a combined spread of at least 0.0398. The bound first touches zero at time 1.

* Lean checks that the test [passes at 0.99](../ThreeBody/SpatialWindowExample.lean#L25) and that one table can [answer every rational query from 0 to 0.99](../ThreeBody/SpatialWindowExample.lean#L30) to any chosen positive rational tolerance.
* Lean also checks that the test [declines to certify time 1](../ThreeBody/SpatialWindowExample.lean#L28). That tells us where this estimate runs out. It leaves the actual collision time open.

At negative energy we can [go further](RadialTime.md#a-case-where-the-extra-time-matters). For this example the new estimate reaches the exact collapse time, about 1.11072. The quadratic test is the one implemented by `RunPositions.lean screen`.

## Why the curve works

Write $`I`$ for the moment of inertia about the center of mass. Let $`r=I'/2`$ and let $`E`$ be the total energy after removing the motion of that center. Write $`K`$ for the corresponding kinetic energy and $`U`$ for the positive magnitude of the gravitational potential energy, so $`E=K-U`$.

At every ordinary instant the [radial identity](../ThreeBody/SpatialReserve.lean#L50) gives

```math
r'=K+E=2E+U \ \ge\ \max(E,2E).
```

The individual speeds can diverge at a two-body collision. The [proof](../ThreeBody/SpatialInertiaParabola.lean#L33) compares the continuous quantities on either side of each contact using the solver’s clock. Integrating the comparison twice, with time reversal for a past query, gives

```math
I(t)\ \ge\ Q(t)=I(0)+2r(0)t+\max(E,2E)t^2 .
```

The test takes the [minimum of this quadratic](../ThreeBody/SpatialInertiaMinimum.lean#L74) on the whole interval between 0 and the requested time $`T`$. Checking the endpoint alone could miss a dip to zero in the middle.

**Why does a bound along a motion prove the motion actually reaches the target?** A positive lower bound on $`I`$ keeps the [regularized coordinates and clock](../ThreeBody/SpatialSizeDeadline.lean#L18) under control at every intervening time. If the clock stayed short of the target forever, this control would put a finite bound on an arbitrarily long interval of the auxiliary time. The [clock proof](../ThreeBody/SpatialClockWindow.lean#L31) rules this out. Only the direction of the requested time needs protection.

## How the exact test works

Even if every input is a fraction, the distances can contain square roots. The [program](../ThreeBody/SpatialExactWindow.lean#L43) uses an [exact comparison of sums of radicals](../ThreeBody/SpatialEnergyComparison.lean#L19). It does not need a rounding tolerance to decide the sign.

For $`T\ne0`$, put $`a=r(0)T`$, $`I_0=I(0)`$ and write $`t=sT`$. On $`0\le s\le1`$, positivity of $`I_0+2as+bs^2`$ is [equivalent](../ThreeBody/SpatialQuadraticTest.lean#L52) to

```math
b>c,\qquad
c=\begin{cases}
a^2/I_0 & I_0+a<0,\\[3pt]
-I_0-2a & I_0+a\ge0.
\end{cases}
```

Here $`b=\max(E,2E)T^2`$. The program [compares](../ThreeBody/SpatialQuadraticTest.lean#L72) $`2E`$ with $`\min(2c/T^2,c/T^2)`$. It requires a strict inequality and handles $`T=0`$ separately. Collinear positions are allowed as long as the three bodies start at distinct points.

## What passing buys you

* **Eventual success.** If angular momentum is nonzero or the quadratic passes, the [certified mode](../ThreeBody/SpatialCertifiedTime.lean#L36) will finish and return positions with [the requested accuracy](../ThreeBody/SpatialCertifiedTime.lean#L49). Otherwise it returns `inconclusive` without starting a trajectory.
* **A bound for a whole interval.** When the quadratic passes, [one finite plan](../ThreeBody/SpatialExactWindow.lean#L79) suffices for the [shared table program](Reuse.md) on the interval from 0 to $`T`$. The proof gives a formula in real arithmetic for the plan. The command-line test decides whether the guarantee applies. It does not allocate the potentially enormous table.
* **A clear limit.** A failed test cannot establish a triple collision. [Bounded search](Cartesian.md) remains available. We still lack a general decision procedure for arbitrary times and a practical bound on running time.

In a [separate comparison](../checks/series/screen.py), direct minimization using fractions agreed with the Lean program on all 274 queries. The test certified 67 cases with zero angular momentum. Four cases had minimum exactly zero. The comparison included rational inputs differing by $`10^{-40}`$ near a threshold.
