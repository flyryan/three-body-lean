# Which predictions survive changes to the starting data?

[Starting values](Twelve.md) · [Time 12 proof](../ThreeBody/SpatialFamilySeven.lean#L57) · [Time 49 proof](../ThreeBody/SpatialFamilyHistory.lean#L64) · [All proof steps](AuditFamilies.md) · [Reproduce the checks](../checks/README.md#changing-all-the-inputs)

Change the initial speed of one body. Move another slightly off its original path. Change the masses as well. Do the same pairs come close in the same order?

**For sufficiently small changes, yes.** One successful check covers every combination in the indicated range, including the endpoints. The ranges in this calculation are extremely narrow. An input uncertainty of $`2^{-256}`$ is about $`8.6\times10^{-78}`$ in the units of the example.

This calculation aims for very precise final positions and velocities. For the encounter sequence alone, [keeping track of the signs of errors](Transport.md) gives much larger ranges of starting data.

| Forecast | Maximum change to each input | Visits | Threshold crossings | Closest visit | Final position and velocity error per body |
| --- | ---: | ---: | ---: | --- | ---: |
| [Through time 12](../ThreeBody/SpatialFamilySeven.lean#L36) | $`2^{-256}`$ | 7 | 14 | 5, B–C | $`<10^{-33}`$ |
| [Through time 49](../ThreeBody/SpatialFamilyHistory.lean#L48) | $`2^{-736}`$ | 27 | 54 | 9, B–C | $`<10^{-50}`$ |

Each row starts at time zero. The longer forecast requires much more precise inputs. These are **sufficient** ranges. The proof gives no reason to expect a different outcome just outside either range.

## What can change?

Each body has three position coordinates and three velocity coordinates. That gives 18 numbers. The three masses and the gravitational constant make 22. Add an independent real number between $`-\varepsilon`$ and $`\varepsilon`$ to each of them. Use the same absolute limit in each coordinate's own units. The product of those intervals is the [input box](../ThreeBody/SpatialFamilyLaw.lean#L30).

For example, if we only change the velocities by multiplying them all by $`\lambda`$, the largest initial velocity component in absolute value is $`1/500`$. The [exact condition for staying inside the box](../ThreeBody/SpatialFamilyScale.lean#L21) is

```math
|\lambda-1|\ \le\ 500\varepsilon .
```

For time 12, we can also check [the accuracy of all fourteen forecasts](Predictions.md) as the multiplier changes. That comparison uses the same trajectory file and narrower intervals for the actual minima.

The [angular momentum test](Seven.md#independent-changes-to-the-inputs) covers the much wider range $`2^{-16}`$ for a different question. It rules out a collision of all three bodies. By itself it leaves the number and timing of close encounters open.

## How similar are two of the motions?

Choose any two sets of starting values inside the time 49 box. Match their visits in order. Lean proves the following comparisons.

* The same pair comes close each time. There are 15 A–C visits and 12 B–C visits. A and B stay strictly farther than 0.6 apart. The ninth approach is closest over the **whole** interval. [History and counts](../ThreeBody/SpatialFamilyHistory.lean#L36)
* For each visit, the two entries, two minima and two exits differ in time by less than $`2\times10^{-34}`$ apiece. The closest distances for the visit differ by less than $`2\times10^{-30}`$. [All 27 comparisons](../ThreeBody/SpatialFamilyEvents.lean#L30)
* The second visit is shortest and the twentieth is longest. [Strict comparisons](../ThreeBody/SpatialFamilyExtrema.lean#L40)
* The total times spent below 0.6 differ by less than $`108\times10^{-34}`$. The [sum of all visit lengths](Crossings.md) accounts for each entry and each exit. [Duration proof](../ThreeBody/SpatialFamilyDiameter.lean#L43)
* At time 49 the positions of any one body in the two motions differ by less than $`2\times10^{-50}`$. The same inequality holds for the velocities. [Final errors](../ThreeBody/SpatialFamilyDiameter.lean#L21)

## How can one calculation check infinitely many launches?

There are too many possible launches to test individually. The program follows one proposed path and bounds how far any allowed motion can depart from it.

1. **Translate coordinate errors into distances.** A change of at most $`\varepsilon`$ in each of three coordinates moves a point by at most $`\sqrt{3}\varepsilon`$. The [initial estimate](../ThreeBody/SpatialFamilyStart.lean) uses $`2\varepsilon`$, both for position and for velocity.
2. **Account for changes in gravity.** The acceleration from each other body involves the product of the gravitational constant and the other body's mass. The [product estimate](../ThreeBody/SpatialFamilyProducts.lean#L32) bounds each change by $`7\varepsilon`$, including the effect of changing both factors at once.
3. **Control errors throughout each step.** The [force estimate](../ThreeBody/SpaceNewtonTightBudget.lean#L50) uses separate lower bounds on the three distances. A [fourth-degree polynomial](../ThreeBody/SpaceNewtonTightBarrier.lean#L23) bounds the growth of the position error. Its derivative bounds the velocity error in the step's own time variable. The [comparison proof](../ThreeBody/SpaceNewtonTightCompare.lean#L57) checks that these bounds hold between the endpoints.
4. **Check the visits for every motion.** The program uses the resulting error ranges in the tests for minima, arrival and departure. The [uniform theorem](../ThreeBody/SpatialFamilyTest.lean#L59) gives a unique longest motion for each input and applies the same report to all those motions.

## What passed?

The [same acceptance test](../ThreeBody/SpatialFamilyCases.lean#L42) ran on two files for each duration. The first reused the position polynomials from the fixed-input forecasts. The second used [fresh polynomials with fewer digits](../checks/series/newton_sizing.py). Both gave the same lists of visits and crossing intervals. For time 49 the second file used about 388 MB, compared with 818 MB for the first.

Lean’s kernel checks the mathematical guarantee for every accepted sequence. The program checks the specific large files outside the kernel. The [separate interval calculation](../checks/series/newton_disks.py) checks the central input using the same position curves. The guarantee for the **entire** box comes from the uniform theorem and the successful program runs.
