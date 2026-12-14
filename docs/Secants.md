# Two exact readings identify the launch

[The starting triangle](Twelve.md#the-exact-problem-and-the-answer) · [All seven visits](Ribbon.md) · [Rounded data](Recovery.md) · [Proofs](AuditSecants.md) · [Run both tests](../checks/README.md#checking-changes-in-the-errors)

Take the seven closest-approach times and seven distances from this experiment. **Any two of these fourteen numbers determine the starting multiplier. No one of them does.**

This holds even if the two multipliers differ by less than the rounding error in any of the [polynomial predictions](Seven.md#reading-the-exact-data). It is a statement about the true motion, for one family of launches with a fixed calibration.

## What stays fixed?

The number $`\lambda`$ from −2 to 2 multiplies all three original velocities. We must know which two entries we have. For example, the time of the first pass and the distance of the fourth are two different entries.

The [definition of the measurements](../ThreeBody/SpatialRibbonMeasured.lean) uses physical times and distances from the ordered list of all closest approaches below 0.6 through time 12. It assumes no accuracy for any fitted formula. [Lean proves](../ThreeBody/SpatialRibbonExact.lean) that each allowed launch gives exactly one list.

We can perturb each of the masses, gravity and position coordinates by up to $`2^{-256}`$ and add the same size correction to each velocity coordinate. In this theorem each correction [stays fixed](../ThreeBody/SpatialRibbonFixed.lean) when we compare different multipliers. If the corrections themselves are unknown and can change between launches, [the same velocity can have two descriptions](Recovery.md#what-else-has-to-be-known).

## Why an error interval alone cannot prove this

If two predictions differ by less than the width of their intervals, they might have exactly the same true value. Shrinking the intervals only brings this issue back at a smaller scale.

A second calculation compares the **change in error** between launches. Let $`x=\lambda/2`$. Write $`E_i(x)`$ for the true reading in slot $`i`$ minus the corresponding polynomial. The [comparison](../ThreeBody/SpatialRibbonSecants.lean) gives

```math
|E_i(x)-E_i(y)|\le10^{-14}|x-y|.
```

The two bounds approach zero together. To prove this, the [trajectory estimate](../ThreeBody/SpaceNewtonSecPath.lean) follows the difference between two solutions through every step. It accounts for steps of different physical lengths. [Near a closest approach](../ThreeBody/SpaceNewtonSecRoot.lean) it follows how far the turning point itself can move. [Matching the seven events](../ThreeBody/SpatialRibbonCalibration.lean) ensures each comparison uses the same visit.

Let $`\Delta`$ be the larger of the absolute changes in two distinct readings in the experiment’s units. For multipliers $`a,b`$, [the resulting inequality](../ThreeBody/SpatialRibbonExact.lean) is

```math
\frac{|a-b|}{75{,}012{,}032}\ \le\Delta\le\frac{|a-b|}{9{,}600}.
```

If the two readings are unchanged, the left side forces $`a=b`$. In contrast, [each single reading](../ThreeBody/SpatialRibbonAlias.lean) takes the same exact value at some multiplier below −0.5 and some multiplier above 0.5. Picking a different reading can change which two launches agree.

## Missing readings and mistakes

Suppose a known set of $`m`$ entries remains and at most $`k`$ of those may be wrong. We do not know which ones. The rest are exact.

**The multiplier is uniquely determined for every report that fits these conditions if and only if $`m\ge2k+2`$.** This [threshold](../ThreeBody/SpatialRibbonSeparation.lean) holds for each choice of the retained labels.

| Readings retained | Most arbitrary mistakes we can always correct |
| ---: | ---: |
| 14 | 6 |
| 12 or 13 | 5 |
| 10 or 11 | 4 |
| 8 or 9 | 3 |
| 6 or 7 | 2 |
| 4 or 5 | 1 |
| 2 or 3 | 0 |
| 0 or 1 | Even a perfect report can be ambiguous |

Here is the argument. Two competing explanations can each discard $`k`$ entries. With $`2k+2`$ readings, at least two entries survive both discards. Those two force the launches to agree.

With one fewer, choose one of the retained entries and two different launches that agree on it. Divide the other entries into two groups of size at most $`k`$, reporting the first launch on one and the second launch on the other. [Each explanation fits](../ThreeBody/SpatialRibbonReports.lean) and the multipliers can be more than one unit apart.

The same reasoning tolerates rounding. If two launches fit the same report with per-reading errors at most $`\rho`$ and $`\sigma`$ outside their respective bad entries, their multipliers differ by at most $`75{,}012{,}032(\rho+\sigma)`$. The [executable estimator](../ThreeBody/SpatialRibbonMixed.lean) also works with missing readings. Its [error allowance](Recovery.md#any-two-trusted-readings-give-an-estimate) includes a small term for the finite calculation.

## Improving the estimate

[Each successful recalculation](Refine.md) cuts the numerical part of the error by a factor of $`2^{21}`$. The rule for missing and incorrect entries stays the same. This also works when the set of reliable readings is unknown.

## What is verified?

The [first check](Ribbon.md#what-lean-checked) and [the sensitivity check](../RunRibbon.lean) both accepted the same file of 480 steps. The second rejected a zero error allowance at each of the seven visits. The [Lean statement](../ThreeBody/SpatialRibbonExact.lean) explicitly requires both tests on one list of steps. The proof checker verifies the implication. Running the two tests relies on the executable, the runtime and correct reading of the same integers.

The result concerns a single unknown number. Recovering [a more general starting state](Measurements.md#recovering-a-state-from-close-passes) requires a separate argument.
