# Finding the launch speed from close passes

[The seven visits](Ribbon.md) · [Try the calculator](../checks/README.md#checking-the-full-speed-range) · [Lean proofs](AuditRibbon.md) · [Other inverse problems](Measurements.md)

Three bodies start at known positions. We know their masses and the pattern of their velocities. Someone has multiplied all the velocities by the same unknown number between −2 and 2. A negative number reverses the motion.

Suppose we missed the start. We can still measure the time and distance at each of [seven close passes](Ribbon.md#what-the-calculation-establishes). **How much of that information do we need to recover the multiplier?**

With the [other inputs fixed](Secants.md#what-stays-fixed), two exact readings uniquely determine the answer. Here we estimate it with rounding and small unknown changes in the initial data.

## A clock that gives the same answer twice

Here are two predictions from the [fourteen formulas](Seven.md#reading-the-exact-data), rounded to ten decimal places.

| Multiplier | Time of first pass | Time of fourth pass |
| ---: | ---: | ---: |
| −1 | 1.8793464531 | 6.8976789824 |
| 0.821637 | 1.8793464531 | 6.8976990967 |

![The first time takes the same rounded value at two different multipliers. The fourth time separates them.](data/two-times.svg)

Feeding the rounded times back into the program with a tolerance of half a unit in the last place gives two disjoint intervals. The first is within 0.00376 of −1. The second is within 0.00376 of 0.821637.

**Even an ideal clock can be ambiguous.** For each of the fourteen measurements, [there exist](../ThreeBody/SpatialRibbonResult.lean) two launches with exactly the same reading. One multiplier is below −0.5 and the other is above 0.5. This is a statement about the real motion. The two examples in the table illustrate rounding and need only agree to ten places. The exact pair can depend on which measurement we choose.

## Any two trusted readings give an estimate

Number the measurements from 0 to 13, alternating time and distance in chronological order. We can use two times, two distances or one of each, even for the same pass. Their labels must be known.

[Lean checks all 91 choices](../ThreeBody/SpaceNewtonDecodePair.lean). The algorithm multiplies one formula by the quadratic coefficient of the other and subtracts in the opposite order. This cancels the quadratic terms. The remaining linear term is large enough to outweigh the higher powers on the entire interval. The resulting function is strictly monotone.

The [program](../RunMeasurements.lean) uses 72 rounds of [bisection](../ThreeBody/SpaceNewtonDecodeSearch.lean). Given two readings each within $`\eta`$ of its true value in the model units, the [error bound](../ThreeBody/SpatialRibbonRecovery.lean) is

```math
|\widehat{\lambda}-\lambda|
\le 7\times10^{-19}+75{,}012{,}000\,\eta.
```

The first term includes the errors in the formulas and the finite search. The large second coefficient matters. An instrument accurate to only six decimal places can leave the entire range possible under this worst-case bound.

## What if we do not know which readings to trust?

If at least eight of the fourteen readings are accurate to within $`\eta`$, the [same bound still holds](../ThreeBody/SpaceNewtonDecodeOutliers.lean). The other six can contain arbitrary numbers.

1. Take one reading and pair it with each of the other thirteen. Keep the seventh smallest estimate.
2. Repeat this for each reading. Keep the seventh smallest of the fourteen results.

The code includes a spare value of 2 in each row. This cannot change the seventh smallest value because the estimates all lie in the allowed interval. A good reading has at least seven good partners. Its row gives a good estimate. At least eight rows therefore give good estimates, enough to put the final choice inside the error bound.

With **seven** untrusted readings the guarantee fails. Half of a report can describe a launch with multiplier −2 and half a launch with multiplier 2. For any positive rounding tolerance [one rational report can fit both](../ThreeBody/SpatialRibbonLimits.lean). Any single estimate then misses at least one of them by 2 or more.

When some entries are missing, their labels tell us which ones to ignore. The [`mixed` command](../checks/README.md#checking-changes-in-the-errors) keeps the same error bound whenever there are at least $`2k+2`$ readings left and at most $`k`$ of them are wrong. [Why this is the limit](Secants.md#missing-readings-and-mistakes).

## Can the estimate be improved?

[Two more calculations](Refine.md) separated two multipliers about $`8\times10^{-28}`$ apart. At the current estimate, compute how far the polynomial predictions are from the physical trajectories. Correct the observations by that difference and run the inverse calculation again. Each successful round improves the numerical error bound by 21 bits, leaving the contribution from measurement uncertainty unchanged.

## What else has to be known?

The calculation uses a particular triangle and a particular one-parameter change of velocity. The [full check](Ribbon.md#what-lean-checked) permits independent errors up to $`\varepsilon=2^{-256}`$ in each starting coordinate, velocity component, mass and the gravity constant. It supplies the physical bounds needed by the estimator.

If those corrections are unknown and can differ between launches, two nominal multipliers can [describe the very same initial state](../ThreeBody/SpatialRibbonOverlap.lean) exactly when

```math
|\lambda_1-\lambda_2|\le1000\varepsilon.
```

The largest absolute velocity component at multiplier one is 0.002. Two error intervals of radius $`\varepsilon`$ can absorb a difference of $`2\varepsilon`$ in that component. Even perfect knowledge of the full motion cannot guarantee a worst-case error below $`500\varepsilon`$ for the nominal multiplier.

The [separate problem of recovering a general initial state](Measurements.md#recovering-a-state-from-close-passes) has more unknowns and needs additional estimates.
