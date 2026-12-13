# What happens after the seventh close encounter?

[Starting state](Twelve.md) · [Time 24 theorem](../ThreeBody/SpatialLongConfirm.lean#L41) · [Time 49 theorem](../ThreeBody/SpatialLongConfirm.lean#L51) · [Reproduction](../checks/README.md#checking-the-longer-trajectories) · [All proof steps](AuditLongRun.md)

At time 12, it would be natural to guess what happens next. B and C have made four close passes. A and C have made three. They have taken turns every time. How long does that pattern last?

**The first twenty visits alternate. Then A and C come close twice more.** By time 49 there have been 27 visits. The closest happens long before the alternation breaks, on visit nine. B and C get about twenty times closer than during any of the first seven visits.

![Minimum separation on all 27 visits, with the closest on visit 9 and three consecutive A–C visits numbered 20 to 22.](data/long-visits.svg)

A visit lasts as long as at least one pair is closer than 0.6 units. We also count every local minimum below 0.6. For this trajectory, each visit involves only one pair and contains one such minimum. A and B stay at least 0.6 apart throughout. The distances use the same units as the starting triangle, whose sides are 3, 4 and 5.

[How long do the visits last?](Crossings.md) Checking both ends of every visit gives 54 threshold crossings and a total of about 5.236 units of close time.

## How much longer can we follow the same motion?

Each run starts at time zero from the same positions and velocities. The program uses more precision at the start of the longer forecasts to allow for the growth of error.

| End time | Steps accepted | Visits | A–C | B–C | Position error per body at the end | Velocity error per body at the end |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [12](Encounters.md) | 478 | 7 | 3 | 4 | $`6\times 10^{-24}`$ | $`4\times 10^{-23}`$ |
| [24](../ThreeBody/SpatialLongConfirm.lean#L41) | 942 | 13 | 6 | 7 | $`10^{-24}`$ | $`10^{-23}`$ |
| [49](../ThreeBody/SpatialLongConfirm.lean#L51) | 1,888 | 27 | 15 | 12 | $`10^{-50}`$ | $`10^{-50}`$ |

These strict error limits apply to the fractions returned by the program. They measure errors in the final three-dimensional vectors. Each step also has its own error bounds. All three pair distances stay at least $`1/2500`$ over the entire longer run.

To get the counts for the shorter intervals, we can [restrict the longer list of visits](../ThreeBody/SpatialLongPrefix.lean) using the time bounds for each minimum. The [time 49 proof](../ThreeBody/SpatialLongHistory.lean#L45) recovers all seven minima before time 12, all thirteen before time 24 and the comparison with the fourteen predicted times and distances from the first interval. The longer run stands on its own even if the two shorter ones are omitted.

## The closest approach

The shortest distance between **any** two bodies from the start through time 49 occurs between B and C. The [proof compares every pair at every time](../ThreeBody/SpatialGlobalClosest.lean), including the endpoints. The [decimal bounds](../ThreeBody/SpatialLongNumbers.lean#L31) are strict.

```math
\begin{aligned}
15.82994050012322955 &< t < 15.82994050012322956,\\[3pt]
0.00041479452487450357 &< d < 0.00041479452487450358.
\end{aligned}
```

Each of the 27 times and distances has a [narrower rational interval](../ThreeBody/SpatialTwentySeven.lean). The radius is $`10^{-34}`$ for time and $`10^{-30}`$ for distance. The table below rounds to nine decimal places.

| Visit | Pair | Time | Distance |
| ---: | :---: | ---: | ---: |
| 1 | B–C | 1.879347916 | 0.009704654 |
| 2 | A–C | 3.024215136 | 0.571448963 |
| 3 | B–C | 3.800511468 | 0.061151196 |
| 4 | A–C | 6.897698624 | 0.103244195 |
| 5 | B–C | 8.759772415 | 0.008528457 |
| 6 | A–C | 9.962826679 | 0.461677400 |
| 7 | B–C | 11.611852256 | 0.165601587 |
| 8 | A–C | 14.617533736 | 0.226319433 |
| 9 | B–C | 15.829940500 | 0.000414795 |
| 10 | A–C | 17.000992022 | 0.261894106 |
| 11 | B–C | 19.806948913 | 0.207927423 |
| 12 | A–C | 21.789917128 | 0.418825178 |
| 13 | B–C | 22.965848884 | 0.017545746 |
| 14 | A–C | 24.536888048 | 0.115489009 |
| 15 | B–C | 27.779603456 | 0.050052155 |
| 16 | A–C | 28.678027515 | 0.538743880 |
| 17 | B–C | 29.801653738 | 0.002798846 |
| 18 | A–C | 33.671049370 | 0.070994756 |
| 19 | B–C | 34.249583289 | 0.251707500 |
| 20 | A–C | 34.788736288 | 0.318871050 |
| 21 | A–C | 37.658138396 | 0.446732769 |
| 22 | A–C | 40.626621106 | 0.462518040 |
| 23 | B–C | 41.194696287 | 0.028104624 |
| 24 | A–C | 41.821238092 | 0.391741900 |
| 25 | A–C | 46.059760288 | 0.018685774 |
| 26 | B–C | 46.429422222 | 0.329085820 |
| 27 | A–C | 46.885621940 | 0.010789132 |

## How the check works

1. **Propose the path.** A [generator](../checks/series/newton_fast.py) computes polynomials with [integer arithmetic](../checks/series/newton_jets.cpp). A second program [proposes times and distances](../checks/series/newton_propose.py). Both can make mistakes. A mistake in a proposed interval can cause rejection.
2. **Check all motion between samples.** The [Newtonian step test](Twelve.md#what-lean-proves) bounds the error in the force and its effect on position and velocity. The [counting test](Encounters.md) checks the proposed minima and rules out extra ones. Separating times establish that every visit has ended before the next one starts.
3. **Read one step at a time.** The [streaming check](../ThreeBody/SpaceNewtonScanStep.lean#L44) keeps the current position and velocity bounds, the remaining visit records and the separator times still to check. It discards the polynomial coefficients of each completed step. An [integer bound on the force error](../ThreeBody/SpaceNewtonSwiftCap.lean#L58) avoids forming a large polynomial product. Lean proves that [success implies the full checks](../ThreeBody/SpatialLongScan.lean#L45) on the same data.
4. **Count by pair and by time.** [Distinct event times](../ThreeBody/SpatialTurnCounts.lean#L34) give the same count as the list of pairs and times. The [pair counts](../ThreeBody/SpatialLongTotals.lean#L34) also establish that A and B never get closer than the cutoff. Visits 20, 21 and 22 [all involve A and C](../ThreeBody/SpatialLongConfirm.lean#L31).

## Where the evidence comes from

* **Lean’s kernel** checks the mathematical implications from acceptance of a list of steps. In particular, [`run24`](../ThreeBody/SpatialLongConfirm.lean#L41), [`run49`](../ThreeBody/SpatialLongConfirm.lean#L51) and [`stream49`](../ThreeBody/SpatialLongConfirm.lean#L67) take a single successful program result as their hypothesis.
* **The Lean program** checked the actual files. The time 49 calculation passed both the full test and the streaming test with separately computed error margins on the same position curves. These files are hundreds of megabytes each. [Two smaller examples](KernelRuns.md) include even the numerical evaluation in the kernel proof.
* **A separate interval calculation** [reconstructs the forces](Twelve.md#how-we-checked-the-seven-passes) from the position polynomials. At time 49 it found 27 entries, 27 minima and 27 exits. It checked all proposed time and distance intervals and all 28 separating times. It uses its own error estimates and shares the proposed position curves.

The [input uncertainty calculation](Families.md) shows how little the visit times and distances can change if we perturb every input within a specified tolerance.

The number of steps is an observed cost. The [general advance budget](Plan.md) remains far too large for this calculation. The results concern this particular starting state and a finite time. They give no basis for assuming the pattern repeats forever.
