# How do we know there were exactly seven close passes?

[Starting positions and velocities](Twelve.md) · [Lean theorem](../ThreeBody/SpaceNewtonEventResult.lean#L64) · [Check the predictions](../ThreeBody/SpatialNominalResult.lean#L49) · [Reproduce the tests](../checks/README.md#counting-all-seven-encounters) · [Proof index](AuditEncounters.md)

Imagine watching the three bodies and starting a stopwatch whenever any two get closer than 0.6 units. Stop it as soon as all three pairs are at least 0.6 units apart again. How often did you start it? Could two pairs have been close at once? Could one pair have turned back for a second approach before the clock stopped?

**On these starting data, the stopwatch would start seven times by time 12.** Each time, just one pair came close. Its distance reached a single, strict minimum during the visit. B and C came closest on the fifth visit. At every other time and for every other pair the distance was larger.

![Pair separations from time zero to twelve. Seven dips cross into the shaded band and the fifth is deepest.](data/seven-passes.svg)

| Visit | Pair | Time of minimum | Distance |
| ---: | :---: | ---: | ---: |
| 1 | B–C | 1.879347915762 | 0.009704654227 |
| 2 | A–C | 3.024215135679 | 0.571448962833 |
| 3 | B–C | 3.800511468036 | 0.061151195568 |
| 4 | A–C | 6.897698624372 | 0.103244195386 |
| 5 | B–C | 8.759772415140 | 0.008528457157 |
| 6 | A–C | 9.962826678564 | 0.461677399589 |
| 7 | B–C | 11.611852256087 | 0.165601587256 |

These decimals are rounded. The [exact intervals](../ThreeBody/SpatialNominalInputs.lean#L16) use fractions.

## What the proof has to rule out

A list of seven good predictions could still miss an eighth approach between samples. A different problem arises if the same pair comes close twice without ever leaving the band. We count both **local minima** of distance and **visits** to the band. The two numbers agree in this example.

1. **Follow all three bodies.** The [position and velocity check](Twelve.md) starts at the prescribed state and bounds the error in the motion over each entire step. All three distances stay at least 0.00841 throughout.
2. **Test every pair over every step.** Let $`u`$ be a pair’s relative position and $`v`$ its relative velocity. The rate of change of the squared distance is $`2u\cdot v`$. If the dot product is negative the bodies are getting closer. If it is positive they are moving apart. The checker can [exclude an approach](../ThreeBody/SpaceNewtonEventExclude.lean#L35) if the pair stays outside the band or the product keeps a strict sign. This includes the joins between steps.
3. **Pin down every turn.** At a claimed minimum, the checker [tests for a sign change](../ThreeBody/SpaceNewtonEventReport.lean#L43) and proves that the product is strictly increasing across the step. It bounds the distance at the turn and checks the other two pairs. The [counting proof](../ThreeBody/SpaceNewtonEventCensus.lean#L64) matches **all** local minima below 0.6, at times strictly between 0 and 12, to the records in time order.
4. **Separate the visits.** At times 0, 2.5, 3.5, 5, 8, 9.5, 11 and 12 the checker [verifies that all three pairs are outside the open band](../ThreeBody/SpaceNewtonEventBoth.lean#L34). A continuous distance that dips below 0.6 between two such times must attain a minimum there. An extra visit or another pair entering the band would require an extra minimum. Lean proves there are [exactly seven connected intervals](../ThreeBody/SpaceNewtonEventEpisodes.lean#L33) of close times.
5. **Compare all times.** Only the fifth minimum is below 0.009. The [closest-pair proof](../ThreeBody/SpaceNewtonEventClosest.lean#L73) includes both endpoints and all times between the listed minima.

## Two tests on the same starting data

The Lean program accepted both files of 478 steps. Each file proposes a trajectory. The checker compares it with Newton’s equations and tests the proposed visits separately.

| Test | Time interval radius | Distance interval radius | What acceptance implies |
| --- | ---: | ---: | --- |
| [`seven`](../ThreeBody/SpaceNewtonEventResult.lean#L64) | $`10^{-20}`$ | $`3\times 10^{-18}`$ | All seven minima and visits, the globally closest pair, and final position and velocity bounds |
| [`nominal`](../ThreeBody/SpatialNominalResult.lean#L49) | $`10^{-34}`$ | $`10^{-30}`$ | All of the above and agreement with the fourteen predictions |

The [fourteen formulas](Seven.md#reading-the-exact-data) predict the time and distance of each minimum when we multiply all starting velocities by the same number. At the original velocities the multiplier is 1. The [comparison proof](../ThreeBody/SpatialNominalFit.lean#L22) puts each actual value within **one sixth of its stated error allowance** of the prediction. It also [checks the six-decimal rounding and both sets of recorded intervals](../ThreeBody/SpatialNominalAgreement.lean#L30). The values in the table above are shown to twelve places for comparison.

## What was checked, and where

* **Lean’s kernel** checked the implication from a successful test to the conclusions about Newtonian motion. It also checked the arithmetic comparing the exact interval endpoints with the prediction table. For comparison, [two smaller examples](KernelRuns.md) include the numerical tests themselves in the kernel proof.
* **We ran the Lean program** to establish acceptance of the two large files. Reproducing this part requires running the checker. The kernel did not evaluate either entire file. Both test modes rejected 85 deliberate changes, including an omitted pass, a duplicate pass and a wrong pair.
* **A separate numerical check** used the same position polynomials and reconstructed the forces and error bounds [by another method](Twelve.md#how-we-checked-the-seven-passes). It found seven entries, seven minima and seven exits, and checked all fourteen intervals from each run.

The [longer calculation](LongRun.md) also recovers these seven visits and all fourteen predictions. It finds twenty more visits by time 49.

The checks apply to one set of starting data. [Changing the starting velocities](Seven.md) calls for additional checks. The 478 steps describe successful runs. We still lack a practical way to predict how many steps will suffice from the input alone.
