# How much can the starting triangle change?

[Burrau’s triangle](Burrau.md) · [Run the calculation](../checks/burrau/spatial/README.md) · [Lean statements](../ThreeBody/SpatialBurrauEarlyFamily.lean) · [Proof list](AuditEarly.md)

Give all three bodies small pushes. Move each one a little, even out of the original plane. Can any of those changes make mass 3 come back, or make the two heavier bodies collide?

The calculation covers a whole range of launches. Let each of the nine position coordinates and nine velocity components change independently by up to $`2^{-55}`$ in the units of [the original problem](Burrau.md#what-the-theorem-says). That is about $`2.78\times10^{-17}`$ per component. Keep the masses and gravity fixed.

**For every launch in this range, mass 3 escapes, masses 4 and 5 stay together and no two bodies collide.** The interval is small. These bounds give no reason to expect that changing the last digit outside this range will change the outcome.

**Verification status.** The finite calculation for this range uses [a Python program](../checks/burrau/spatial/run.py) and [a written error analysis](../checks/burrau/spatial/README.md). Lean verifies what follows if that calculation encloses the entire family as claimed. Its starting assumption for this argument is visible in [`Enclosure`](../ThreeBody/SpatialBurrauEarlyEnclosure.lean). The [full kernel proof](Kernel.md) covers the same physical outcome within the smaller radius $`2^{-1200}`$.

## Why a small change in timing helps

Imagine two runners following the same bend a fraction of a second apart. If you compare their positions at exactly the same time, their separation can look large when they are moving fast. Comparing them as each rounds the bend makes it easier to measure a small difference in their paths.

During a near collision tiny changes to a launch can shift the time of the encounter. In each step the [calculation](../checks/burrau/spatial/README.md#adjusting-the-endpoint-time) allows each trajectory to finish a little earlier or later. It bounds the extra motion and adds the uncertainty to the clock. The next step starts where that particular trajectory ended. Every instant remains covered.

A second improvement keeps track of which way the original errors push the bodies. Two effects can partially cancel. Replacing each contribution by its absolute size too early loses that information.

| Over 2,462 steps | With signed changes | With a single error box in each frame |
|---|---:|---:|
| Allowed change in each component at the start | $`2^{-55}`$ | $`2^{-68}`$ |
| Maximum time error about 60.59, rounded up | 0.000004 | 0.0000169 |
| Final error in each relative position component, rounded up | 0.00000953 | 0.0000412 |
| Final error in each relative velocity component, rounded up | 0.0000862 | 0.000365 |
| Columns checked in the second calculation | 59,088 | 29,544 |

The first run accepts changes **8,192 times as large per component**. The two runs use the same proposed path. This comparison describes the tested bounds. It does not establish the largest changes either method could handle.

## What Lean proves from the output

For each launch the program gives a time close to 60.59, an error bound on each component at that time and a lower bound for all three distances up to that time. [Lean checks the exact output integers](../ThreeBody/SpatialBurrauEarlyMargins.lean) against [the escape conditions](../ThreeBody/SpaceEarlySnapshot.lean). An energy estimate limits how far the heavy pair can separate. A bound on the total turning effect of the light body keeps the heavy pair from hitting each other.

* [At every time](../ThreeBody/SpatialBurrauEarlyAllTime.lean), forward or backward, no distance falls below $`1/2485`$.
* [From time 60.590004](../ThreeBody/SpatialBurrauEarlyFamily.lean) in the wider run, the heavy pair stays less than $`9/8`$ apart, every pair stays at least $`1/288`$ apart, and mass 3 is over 4.7 from the heavy pair’s center of mass. Its distance has a lower bound that grows by 2.1 per unit time.
* From time 72 the heavy pair [traces a limiting ellipse](Ellipse.md). Different launches can approach different ellipses.

The [reproduction steps](../checks/burrau/spatial/README.md#reproduction) check the values transferred into Lean and deliberately damage thirteen inputs per run. The [additional audit](../checks/burrau/spatial/audit.py) forms full polynomial products and checks 4,924 changes of coordinates in each run by exact matrix inversion. It shares the proposed paths with the short program. An independent review should focus on the bounds between endpoints, the signs of the time changes and the propagation of the original uncertainties.
