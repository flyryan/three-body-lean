# Seven close passes at every launch speed in the experiment

[Starting triangle](Twelve.md#the-exact-problem-and-the-answer) · [Time and distance table](Seven.md#what-the-numbers-say) · [Recovering the launch](Recovery.md) · [Lean proof](AuditRibbon.md) · [Run the checks](../checks/README.md#checking-the-full-speed-range)

**Stop the three bodies, reverse their initial velocities or double them. Through time 12 the same pairs still take turns coming close seven times.** The fifth pass is always the closest.

This holds for every real multiplier $`-2\le\lambda\le 2`$ applied to the [three starting velocities](../ThreeBody/SevenVelocity.lean). The value zero means a release from rest and one gives the original experiment. These starting velocities are small compared with the speeds the bodies reach under gravity. The family keeps the same general starting geometry.

## What the calculation establishes

A visit is a connected stretch of time when at least one pair is less than 0.6 units apart. A closest approach is a local minimum of a pair’s separation below that threshold. Several minima could in principle occur during one visit. Here both counts are seven.

| Visit | Bodies | Time window | Distance at closest approach |
| ---: | :---: | ---: | ---: |
| 1 | B–C | 1.879–1.880 | 0.009–0.010 |
| 2 | A–C | 3.024–3.025 | 0.571–0.572 |
| 3 | B–C | 3.800–3.801 | 0.061–0.062 |
| 4 | A–C | 6.897–6.898 | 0.103–0.104 |
| 5 | B–C | 8.759–8.760 | 0.008–0.009 |
| 6 | A–C | 9.962–9.963 | 0.461–0.462 |
| 7 | B–C | 11.611–11.612 | 0.165–0.166 |

These are deliberately wide bounds across the entire range. A [short formula for each entry](Seven.md#reading-the-exact-data) gives a much tighter interval at an individual speed. The [input conditions](../ThreeBody/SpatialRibbonUniform.lean) also allow each of the three masses, the gravity constant, the nine positions and the nine velocities to differ independently from its specified value by up to $`2^{-256}`$. That allowance is tiny. The large change here is in the common velocity multiplier.

* [All three distances](../ThreeBody/SpatialRibbonUniform.lean) stay at least $`1/128`$ throughout the closed interval. The proof needs no nonzero angular momentum assumption.
* [The complete list of minima](../ThreeBody/SpatialRibbonRecord.lean) identifies the pair and time of every pass. [The intervals between visits](../ThreeBody/SpatialRibbonComponents.lean) show why the count also holds for distinct visits.
* [The same fourteen polynomials](../ThreeBody/SpatialRibbonTable.lean) enclose the physical times and distances for the entire family. [Two of the measurements](Recovery.md) suffice to estimate the multiplier. [A second check](Secants.md) proves exact identification when the calibration stays fixed.

The [27-visit result](Transport.md) uses a smaller range of velocities over a longer time. The [22 independent changes](Seven.md#independent-changes-to-the-inputs) of size $`2^{-16}`$ pose a separate question.

## How can one calculation check infinitely many starts?

Write $`x=\lambda/2`$. Each of 480 steps uses a polynomial in two variables. One marks the fraction of the step that has elapsed. The other is $`x`$. The duration of the step can depend on $`x`$, so the same step can follow a particular close pass as its time shifts.

1. [Check how well the polynomials fit Newton’s equations](../ThreeBody/SpaceNewtonRibbonResidual.lean). Packing the integer coefficients into large integers lets the program check many terms together. The [packing proof](../ThreeBody/SpaceNewtonRibbonPack.lean) checks the space between coefficients so a carry or a sign error cannot disguise a bad term.
2. [Bound the difference from the true motion](../ThreeBody/SpaceNewtonRibbonTube.lean) throughout each step. The error at the end becomes part of the starting error for the next step. This argument controls each real multiplier at once.
3. [Isolate every minimum](../ThreeBody/SpaceNewtonRibbonMinimum.lean). The sign of the rate of change of distance tells us where the pair is approaching or receding. The program checks the steps with a turning point as well as the ones that exclude another close pass. [The time windows](../ThreeBody/SpaceNewtonRibbonCuts.lean) separate successive visits.

## What Lean checked

The [main theorem](../ThreeBody/SpatialRibbonResult.lean) is conditional on a successful calculation. Lean’s kernel checks the implication from accepted integer data to a statement about the actual Newtonian solutions. The [program](../RunRibbon.lean) evaluates the condition. The kernel proof of [equivalence with processing one step at a time](../ThreeBody/SpatialRibbonStream.lean) lets us read the data in order.

The executable accepted 480 steps, 8,640 polynomial checks, seven visits and fourteen predictions. Two generators produced the same 1,283,390,479 bytes. A separate [interval calculation](../checks/series/ribbon_sample.py) checked all fourteen predictions on each of eight trajectories, including rest and both endpoints. Sampling gives a cross-check. The proof over an interval is what covers the speeds between samples.

For the large calculation, the executable, its runtime and the reading of the integer file remain part of the evidence. In [two much smaller examples](KernelRuns.md) the kernel evaluates the data itself.

## What does another forecast cost?

Once this family has been checked, all fourteen predictions take [168 multiplications and additions in pairs](../ThreeBody/SpaceNewtonDecodeForecast.lean) using rational numbers. The count covers evaluating the polynomials. Generating the data, validating them, forming error intervals and paying for the bit lengths in each arithmetic operation are separate costs.

If a rational multiplier in the range is accurate to within $`2^{-b}`$ for an integer $`0\le b\le67`$, the [forward error theorem](../ThreeBody/SpatialRibbonPredictions.lean) bounds the absolute error of every predicted time and distance by $`2^{-(b+13)}`$. This budget applies only to the specified family and these fourteen quantities. Finding an efficient budget for an arbitrary new trajectory remains [open](ResearchMap.md).
