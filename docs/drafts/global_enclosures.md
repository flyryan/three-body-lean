# Following the changed equations

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [N · Deciding collapse by a deadline](finite_clock.md)
* [A common set of equations for all three pairs](global_flow.md)

</details>

This section specifies the fast verification algorithm for the polynomial flow. The derivative bounds below are local to an attempted calculation. The separate work bound uses a conservative algorithm with predetermined parameters. The two calculations have different guarantees.

## A polynomial certificate for each step

Use the 29-variable form with the unbounded scale and clock. Fix a rational signed step $`w`$ of the parameter and write $`z\in[0,1]`$ for the fraction of this step. The equation becomes $`Y_z=w\Phi(Y)`$. A trial polynomial $`P(z)`$ of degree $`n`$ has dyadic coefficients. With $`b`$ fractional bits use integer units $`u=2^{-b}`$. The starting interval supplies a radius $`r_i`$ about $`P_i(0)`$. The coefficients may be obtained in any way. We check all of the following inequalities on them.

First bound the residual, including its tail above degree $`n`$, by

```math
 |P_i'(z)-w\Phi_i(P(z))|\le R_i,\qquad 0\le z\le1.
```

All constants in the field may be enclosed in dyadic intervals. A node in the field's arithmetic graph holds a polynomial $`p`$ of degree at most $`n`$ and an error $`e`$ bounding the absolute coefficient sum of the difference from its exact value on $`P`$. The state nodes have error zero and a constant node uses the radius about its chosen midpoint. Additions add errors. For $`p,q`$ with errors $`e,f`$ the product can use the sum of

* $`\|p\|_1 f + e(\|q\|_1+f)`$, to include both input errors,
* $`\sum_{i+j>n}|p_i q_j|`$, to include the omitted product tail,
* $`(n+1)u`$, for one downward rounding of each exact retained convolution coefficient.

A multiplication by an enclosed constant uses the same estimate with no tail. At the output take the absolute coefficient sum of $`P_i'-w p_i`$ plus $`|w|e_i`$, rounded up. In particular the coefficient of degree $`n`$ in the field is included even though the derivative of $`P`$ stops one degree earlier.

For the second check, split $`[0,1]`$ into $`m`$ equal parts. Surround $`P`$ on each part by a coordinate guard of radius $`g`$ and enclose all values and first derivatives of the field by interval arithmetic there. Interval Horner evaluation encloses the trial polynomial. Let $`A`$ be a nonnegative matrix dominating $`|w|\,|D\Phi|/m`$ entry by entry on this guard. The error at the start of the part is bounded by a vector $`r`$. The positive integral inequality for the absolute errors gives the uniform bound

```math
              \exp(A)\left(r+\frac{R}{m}\right)
 \tag{V1}
```

throughout the part, as long as the solution stays inside the guard. This follows by iterating the integral inequality, or by comparison with the inhomogeneous linear system. **Every** component must be strictly smaller than $`g`$. A first contact with the guard would contradict (V1), so the bound is valid on the whole part. Use this bound as the starting radius for the next part. The vectors are nondecreasing, so the final vector bounds the error everywhere on the step. Its box about $`P(1)`$ initializes the next step. This verification proves enclosures for the full input intervals, with constants allowed to range independently. The physical projection uses the true data among those values.

To apply the exponential to a nonnegative vector $`x`$, form $`v_0=x`$, $`v_j=A v_{j-1}/j`$, rounding upward. Write $`M=\|A\|_\infty`$. After index $`k`$ the tail in every coordinate is at most $`\|v_k\|_\infty M/(k+1-M)`$ when $`M<k+1`$. Another sufficient check is $`w_*\ge v_k`$, $`2Aw_*\le(k+1)w_*`$. Then the omitted tail is bounded componentwise by $`w_*`$, by summing a geometric majorant. This second test handles large differences in scale between coordinates. Failing to find an adequate bound rejects the step.

The [integer backend](../../checks/src/global_taylor.cpp) and [interface](../../checks/src/global_taylor.py) use this argument. The independent replay (`audit_global_flow.py`) takes the returned dyadic polynomial as a proposal. Python integers compute signed full convolutions by packing the coefficients in a radix exceeding twice the largest possible absolute product coefficient. The script includes the sum of the absolute omitted coefficients after cancellation, and the actual discarded low bits of retained products. It recomputes derivative bounds and sums 84 terms at 80 extra fractional bits, keeping the rational step exact. For $`M_*=A/85`$ it checks a vector $`z_*\ge M_*(v_{84}+z_*)`$, sufficient for the omitted tail by induction. The check includes the proposed incoming box of **each** cell. Deliberately changing the starting data, the polynomial, a residual or a radius supplies rejection controls. The two implementations share the arithmetic graph. A separate test (`verify_projection.py`) differentiates the physical readout and compares with Cartesian velocities and Newton accelerations, as well as the event observable and its derivative, at 96 rational initial states with independent changes of Hopf phase.

## Inverting the clock

For a requested physical time, first prove coverage by enclosing the clock at both ends of the chain. In reverse time use the negative of the clock. Keep all cells that could contain the target. In each, bisect for a left bound, advancing it only when the clock upper bound is below the target. Independently bisect for a right bound, retreating it only when the clock lower bound exceeds the target. Enclose the state on the remaining interval and take the hull across all candidate cells. No derivative of the inverse clock is used. As the state errors vanish and bisection depths increase, strict monotonicity gives convergence on a compact prefix, including the cubic stall at a binary. Evaluate velocities only with certified positive denominators.

The [bounded automatic solver](../../checks/src/orbit.py) tries a finite schedule of precisions, orders and step lengths. When one block fails it retries shorter prefixes from the last verified state. It returns position boxes meeting the requested width or an explicit failure. The mathematical algorithm allows unbounded refinement. For example one may use the bounded series (`global_series.py`) at successively larger finite parameter intervals and increasing precision until all strict coverage and width tests pass. For a target strictly inside the physical interval, the compact prefix and uniform power series bounds guarantee eventual success. With a separate collapse promise the [period test](../../checks/src/period_clock.py) gives a final tube in the regimes of Theorem N. When a requested time lies inside the sample's clock interval, also include every possible prefix position after that time. This enables evaluation at the lesser of the requested time and the collapse time.

## Counting all minima within a distance threshold

On a forward chain from time zero to strictly past the requested horizon, the [event test](../../checks/src/global_events.py) examines every edge of every cell. For $`r_i=a^2\rho_i`$,

```math
 r_i'=2a^2d_i\,g_i,\qquad
 g_i=2\rho_j\rho_k\, U_i\cdot V_i+ Q(U_i)\cdot B_i .
```

Here $`B_i`$ is the cross term of the polynomial field. Since the clock preserves order, strict local minima in either variable agree, including a quadratic zero of $`r_i`$ at a binary. A strict lower bound beyond the horizon or above the cutoff discards an interval. A strict sign of $`g_i`$ or a strictly negative $`g_i'`$ also rules out a minimum. If $`g_i'>0`$ throughout, strict endpoint signs either exclude the root or isolate exactly one minimum. Refine this bracket by strict comparisons and check its time and distance. Otherwise subdivide. The sign tests must cover all intervals and the resulting time boxes must be disjoint. An unresolved boundary, stationary degeneracy, ordering or cutoff causes a failure. A very small certified distance by itself cannot decide equality to zero.

## Reproduction cases

The physical comparisons (`verify_global_flow.py`) and automatic tests (`verify_orbit.py`) use the following ordinary starting data. All decimal bounds are weakened outward. Reported widths are upper endpoint minus lower endpoint.

* A spatial binary at $`1/4096`$ is tested in all six label orders, also integrating backward from the other side in the original labelling. The known exact position is enclosed at the collision. Velocities are checked on the two ordinary sides. The automatic position width at the collision is below $`3.0\times10^{-13}`$.
* The unequal-mass changing triangle has a separate convergent-series proof that the collision time is 1. At eight times with time remaining from $`2^{-1}`$ to $`2^{-80}`$, all 144 reference position and velocity intervals lie inside the spatial enclosures. With a deadline of 2 and the occurrence promise, the automatic clock width is below $`7.7\times10^{-16}`$ and its position widths at time 1 are below $`2.1\times10^{-10}`$. The solver is given only the initial-state oracle, masses, gravity and these promises.
* A drifting equilateral triangle at relative rest with $`G=m_i=1`$ and side $`\sqrt2`$ has time $`\pi 2^{1/4}/(2\sqrt3)`$. Deadline 3 gives width below $`7.5\times10^{-11}`$. A deadline of 4 fails the delay comparison at the same sample. An Euler release at $`(-1,0,1)`$ on the line with unit masses and $`G=8/5`$ has exact time $`\pi/4`$. Deadline 2 works also with the switched solver. The secant-only condition cannot succeed on that example.
* The interacting spatial test at masses $`(3,4,5)`$ uses $`0<t<12`$ and cutoff $`3/5`$. A 72-cell chain with degree 130, 288 fractional bits and four guard parts finds exactly seven minima. Time widths are below $`3\times10^{-20}`$ and distance widths below $`1.6\times10^{-19}`$. A 144-cell chain at degree 78 and 240 bits independently encloses the same seven events. Both are compared against two Cartesian controls and a switched single-pair proof. The automatic schedule also finds the seven. The observed work uses a posteriori tests.

The stored enclosures (`global_flow_checks.json`) retain integer endpoints. The single-disk and recentered series are also compared with residual enclosures at seven positive, negative and zero parameters. The experiments validate the implementation on these data. They do not establish that the fast schedule always succeeds.
