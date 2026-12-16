# How long are the bodies close together?

[Starting conditions](Twelve.md) · [All 27 visits](LongRun.md) · [Time 12 theorem](../ThreeBody/SpatialTimingSeven.lean#L31) · [Time 49 theorem](../ThreeBody/SpatialTimingResult.lean#L49) · [Proof steps](AuditCrossings.md) · [Reproduce the runs](../checks/README.md#checking-entry-and-exit-times)

Imagine holding a stopwatch. Start it when the distance between any two bodies drops below 0.6. Stop it when all three distances are back at 0.6 or more. Restart it the next time a pair comes close.

**By time 49 the stopwatch reads about 5.236.** That is **10.686% of the time**. It started and stopped 27 times. On this flight, the two bodies that started each visit were the only pair to come close during it.

| End of observation | Visits | Crossings of 0.6 | Time spent close | Share of time |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 7 | 14 | 1.214491 | 10.121% |
| 24 | 13 | 26 | 2.460028 | 10.250% |
| 49 | 27 | 54 | 5.235923 | 10.686% |

A and C account for about **3.134** units of close time, B and C for **2.102**. [A and B stay strictly farther than 0.6 apart](../ThreeBody/SpatialTimingResult.lean#L20). That rules out even a momentary touch of the threshold by this pair.

## One close passage, three different questions

During the ninth visit, B and C cross the threshold going in at time 15.754869. They reach their smallest separation at 15.829941, only about 0.000415 units apart. They cross the threshold going out at 15.905002. The visit lasts about 0.150133 units of time.

The closest visit and the longest visit occur at different times. Visit 20 lasts about 0.265139 time units, even though the pair stays more than 0.31 units apart. The table rounds to six decimal places. The [crossing intervals](../ThreeBody/SpatialTimingInputs.lean#L20) and [time and distance intervals](../ThreeBody/SpatialTwentySeven.lean) use exact fractions.

[Lean also compares all the durations](../ThreeBody/SpatialFamilyExtrema.lean#L40). Visit 2 is strictly shorter than every other visit, and visit 20 is strictly longer. These rankings hold for [a whole family of nearby starting points](Families.md).

| Visit | Pair | Enter | Closest | Exit | Duration |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 1 | B–C | 1.799738 | 1.879348 | 1.958980 | 0.159242 |
| 2 | A–C | 2.976876 | 3.024215 | 3.071896 | 0.095020 |
| 3 | B–C | 3.712001 | 3.800511 | 3.889123 | 0.177122 |
| 4 | A–C | 6.794635 | 6.897699 | 7.000812 | 0.206177 |
| 5 | B–C | 8.682255 | 8.759772 | 8.837256 | 0.155002 |
| 6 | A–C | 9.858144 | 9.962827 | 10.067724 | 0.209580 |
| 7 | B–C | 11.505685 | 11.611852 | 11.718033 | 0.212348 |
| 8 | A–C | 14.497673 | 14.617534 | 14.737364 | 0.239691 |
| 9 | B–C | 15.754869 | 15.829941 | 15.905002 | 0.150133 |
| 10 | A–C | 16.878695 | 17.000992 | 17.123361 | 0.244666 |
| 11 | B–C | 19.695383 | 19.806949 | 19.918518 | 0.223136 |
| 12 | A–C | 21.674731 | 21.789917 | 21.904965 | 0.230234 |
| 13 | B–C | 22.887035 | 22.965849 | 23.044713 | 0.157678 |
| 14 | A–C | 24.431701 | 24.536888 | 24.642020 | 0.210319 |
| 15 | B–C | 27.692642 | 27.779603 | 27.866488 | 0.173846 |
| 16 | A–C | 28.608857 | 28.678028 | 28.746785 | 0.137928 |
| 17 | B–C | 29.723768 | 29.801654 | 29.879524 | 0.155756 |
| 18 | A–C | 33.575393 | 33.671049 | 33.766935 | 0.191542 |
| 19 | B–C | 34.151207 | 34.249583 | 34.348425 | 0.197218 |
| 20 | A–C | 34.655811 | 34.788736 | 34.920950 | 0.265139 |
| 21 | A–C | 37.531286 | 37.658138 | 37.784819 | 0.253533 |
| 22 | A–C | 40.502402 | 40.626621 | 40.751168 | 0.248766 |
| 23 | B–C | 41.120453 | 41.194696 | 41.269248 | 0.148795 |
| 24 | A–C | 41.694734 | 41.821238 | 41.949034 | 0.254300 |
| 25 | A–C | 45.973794 | 46.059760 | 46.145444 | 0.171650 |
| 26 | B–C | 46.333350 | 46.429422 | 46.525178 | 0.191828 |
| 27 | A–C | 46.798058 | 46.885622 | 46.973333 | 0.175275 |

## How we checked the clock

1. **Find every minimum below 0.6.** The [encounter theorem](Encounters.md) accounts for the entire motion, including the times between samples. The [longer calculation](LongRun.md) gives a complete list of 27 minima.
2. **Check both ends of each visit.** For each entry the program checks that the pair is outside just before the crossing and inside just after. It reverses that test for exits. [Lean proves](../ThreeBody/SpaceNewtonSurfaceProfile.lean#L42) that the distance decreases strictly until the minimum, then increases strictly. At the entry it has a negative derivative and at the exit a positive one. The result accounts for every instant when the distance equals 0.6, including any possible tangencies.
3. **Count the times.** The [54 crossings are distinct](../ThreeBody/SpaceNewtonSurfaceNumber.lean#L84). Adding the 27 minima gives [81 distinct event times](../ThreeBody/SpaceNewtonSurfaceNumber.lean#L93). These counts apply to the specified threshold.
4. **Add the durations.** Lean proves that the set of close times is a [union of disjoint open intervals](../ThreeBody/SpatialVisitDuration.lean#L20). Its [length](../ThreeBody/SpatialVisitDuration.lean#L46) is the sum of the exit times minus the entry times. This accounts for all the time on the stopwatch, with no double counting.

For the long run, every crossing is within $`10^{-34}`$ of its proposed time. The [time calculation](../ThreeBody/SpatialTimingShare.lean#L34) includes the possible error at all 54 ends. Writing $`D`$ for the time spent close, it gives

```math
\begin{gathered}
|D - 5.2359228802024249609678767298230571| < 54 \times 10^{-34},\\[3pt]
10.68555 < 100D/49 < 10.68556 .
\end{gathered}
```

The long calculation also gives the [earlier crossing counts](../ThreeBody/SpatialTimingResult.lean#L31), the durations through times 12 and 24, and the two totals by pair. A separate [shorter run](../ThreeBody/SpatialTimingSeven.lean#L31) checks just the first 14 crossings with time intervals of radius $`10^{-19}`$.

## What has been verified?

The kernel checks [what a successful program run proves](../ThreeBody/SpatialTimingResult.lean#L49). The program accepted all 478 steps for the shorter run and 1,888 for the longer run. A [second calculation](../checks/series/newton_disks.py) took the same position curves, reconstructed the forces with its own error bounds, and matched every crossing interval and every minimum. Both runs are for the specified starting data. The large input files are checked during execution, outside the kernel.
