# A prediction nearly 20,000 passes ahead

[One exact launch](../ThreeBody/WaveFiveDates.lean#L40) · [The whole interval](../ThreeBody/WaveFiveDates.lean#L30) · [Collision count](../ThreeBody/WaveFiveCount.lean#L31) · [Probability after rounding](../ThreeBody/WaveFiveResults.lean#L24) · [Reproduction](../checks/wavekernel/README.md)

**The [order-seven proof](Precision.md) settles the right-hand interval.** It gives exactly 22 collision velocities, 21 ties and a unique closest pass for the midpoint launch. This page explains the order-five bounds for both intervals.

**The pair will come closest between times 30,729 and 30,978.** The proof starts with the positions and velocities. It accounts for every later pass, including the infinitely many still to come after that time window.

At the closest pass the separation is less than $`1.601\times10^{-28}`$ times the starting distance. This upper bound includes zero. A second result shows how often a launch selected from a small interval leads to a much closer pass.

## A launch you can specify exactly

Use [three unit point masses](Collisions.md#an-example-with-exact-starting-data) and set the gravitational constant to one. B and C start one unit apart. A starts 500 units from their center and moves away.

| Body | Initial position | Initial velocity |
| --- | --- | --- |
| A | $`(300,400)`$ | $`p(3/5,4/5)`$ |
| B | $`(-1/2,0)`$ | $`(0,-k/2)`$ |
| C | $`(1/2,0)`$ | $`(0,k/2)`$ |

Take **$`p=1`$ and $`k=-0.0000018031521`$** exactly. This is the [rational example](../ThreeBody/WaveFiveDates.lean#L40). The following bounds cover it and every other launch in the right interval below. The order-five calculation leaves open whether that particular rational launch collides. The [sharper distance bound](../ThreeBody/SpatialNoiseResults.lean#L43) excludes a collision for this launch.

## What the two launch intervals predict

Both intervals allow $`1\le p\le1.0000000003`$. Endpoints are included. Hold any such speed fixed while varying $`k`$.

| Side | Range of $`k`$ | Closest approach |
| --- | --- | --- |
| [Left](../ThreeBody/WaveFiveBoxes.lean#L29) | −0.000001804084 through −0.000001804083 | Every pass comes closer. The pair always stays above a positive limit it never reaches. |
| [Right](../ThreeBody/WaveFiveBoxes.lean#L38) | −0.0000018031526 through −0.0000018031516 | There is a closest pass. A collision is possible. |

In **both** intervals the gaps at successive local minima settle within 4% of $`2^{-64}`$, about $`5.42\times10^{-20}`$. [Every local minimum after time 68,919,444](../ThreeBody/WaveFiveBoxes.lean#L47) lies in that band. The distance between passes can be much greater.

In the right interval, [the full prediction](../ThreeBody/SpaceFlyoutMomentsForecast.lean#L40) gives four more facts.

* Every closest instant lies strictly between 30,729 and 30,978. The pass index is between 19,563 and 19,720 inclusive. The first pass has index zero.
* Write $`M`$ for the all-time minimum and $`L`$ for the limit of the gaps on late passes. Then $`M<1.601\times10^{-28}`$ and $`325{,}000{,}000\,M<L`$. The inequality also covers $`M=0`$.
* If two passes tie for closest, they are consecutive and $`M>1.18\times10^{-28}`$.
* For each fixed $`p`$, [exactly 21 or 22 different starting velocities](../ThreeBody/WaveFiveCount.lean#L31) in this interval produce a future collision. [Each such launch has just one contact](../ThreeBody/SpaceFlyoutMomentsPhysical.lean#L57). The collision velocities correspond to [consecutive pass indices](../ThreeBody/SpaceFlyoutMomentsConsecutive.lean#L32).

## The chance of a pass within a fixed distance

Pick $`k`$ uniformly in the **right** interval. This interval is one trillionth wide. The question is whether B and C ever come **strictly closer than $`10^{-34}`$**. Count each launch once.

**[At least 0.07106% and less than 0.1%](../ThreeBody/WaveFiveResults.lean#L24) of the launches succeed.** This is a bound at the stated distance. The [cube root law](Chance.md) concerns a different, much wider sampling interval and a limit as the distance shrinks.

The bound allows both inputs to be changed after the draw. The sideways velocity may shift by up to $`10^{-18}`$. A’s initial outward speed may shift by up to $`3\times10^{-17}`$ while staying in its stated interval. The [two rounding rules](../ThreeBody/WaveFiveFinite.lean#L24) can depend on the same draw. [Lean proves measurability](../ThreeBody/WaveFiveMeasurable.lean#L53) whenever both rules are measurable.

With **unrounded** inputs, [removing every collision setting](../ThreeBody/WaveFiveResults.lean#L35) leaves the answer unchanged. A rounding rule could send a whole interval to a single collision velocity. The proof keeps that possibility in the rounded result.

### How the finite bound works

1. The [21 or 22 collision velocities](../ThreeBody/SpaceFlyoutMomentsConsecutive.lean#L92) are at least $`4.571\times10^{-14}`$ apart. [Changing A’s initial outward speed](../ThreeBody/WaveFiveMotion.lean#L21) by $`\Delta p`$ moves any one of those velocities by at most $`|\Delta p|/384`$.
2. Center [19 disjoint intervals](../ThreeBody/WaveFiveLengths.lean#L44) of radius $`1.87\times10^{-17}`$ on interior collision settings. All launches in them succeed, even with the full input errors. Their length is exactly 0.07106% of the original interval.
3. Trim $`2.13\times10^{-17}`$ off each end and exclude that radius around at most 22 collision settings. [More than 99.9% remains](../ThreeBody/WaveFiveLengths.lean#L30). Each of those launches stays farther than $`10^{-34}`$ from contact throughout the future, even with both errors.
4. The two margins follow from [the squared velocity error on each pass](../ThreeBody/SpatialTuneClosest.lean#L27). After rounding, the inner intervals leave at most $`1.98\times10^{-17}`$ of error from a collision velocity. Outside the exclusions, every error is at least $`2.02\times10^{-17}`$. [The formal proof](../ThreeBody/WaveFiveMargins.lean) applies these bounds to the actual minimum.

For the wider launch interval and a shrinking target, [biased sampling](Sampling.md) can change even the exponent of the probability law. The finite calculation above uses a uniform nominal draw on the right interval.

The [limiting timing law](Windows.md) explains why the wait grows as the sideways velocity approaches the critical value from above. The bounds in this note hold at the specified inputs and include numerical error.

## How the date is predicted

On each pass, record the signed relative angular momentum of B and C. Let $`J_n`$ be its value at time $`t_n`$ and $`J_{\infty}`$ its limit. [The torque estimate](../ThreeBody/SpaceFlyoutMomentsScaled.lean#L76) gives

```math
0.4498\ \le\ p(500+pt_n)^2(J_{\infty}-J_n)\ \le\ 0.4585.
```

This holds for $`|k|\le10^{-5}`$, on every pass for $`1\le p\le2.5`$ and from pass 129 onward at higher speeds. [The time of each pass](../ThreeBody/SpaceFlyoutMomentsDates.lean#L36) with index $`n`$ lies between $`1.570785(n+1/2)`$ and $`1.570808(n+1/2)`$.

For the right interval the [calculation at launch](../ThreeBody/WaveFiveForward.lean#L37) puts $`J_{\infty}`$ between $`4.622\times10^{-10}`$ and $`4.691\times10^{-10}`$. The preceding bounds locate the change of sign, allowing equality at a pass. [Only the two passes at that change](../ThreeBody/SpaceFlyoutMomentsCubic.lean#L55) can be closest.

There is also a [general bound on this side of the limiting velocity](../ThreeBody/SpaceFlyoutMomentsCubic.lean#L83). Put $`d=k-k_{\ast}`$. For $`d>0`$ with $`p^3d\le1/1{,}200{,}000`$,

```math
M\le\frac{31}{20}(pd)^3,\qquad
M\ge\frac65(pd)^3\quad\text{if two passes tie.}
```

## What the kernel checks

At speed one, [the order-five certificate](../ThreeBody/WaveFiveLaunch.lean#L20) proves

```math
-0.0000018036201 < k_{\ast}<-0.0000018036154.
```

The interval is wider than the [order-twelve calculation](Wave.md#how-narrow-are-the-intervals). Lean’s kernel reduces the numerical tests for this order-five result, including the [direct calculation of final angular momentum](../ThreeBody/WaveFiveForward.lean#L19). The higher-order decimal examples still depend on running the evaluator.

[Reproduce the checks](../checks/wavekernel/README.md) · [All 309 declarations](AuditBoxes.md) · [How to check the project](Verification.md)
