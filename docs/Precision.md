# Which pass will bring the pair closest?

[Project overview](../README.md) · [Probability of a near miss](Risk.md) · [Run the calculation](../checks/moments/README.md) · [Lean audit](AuditPrecision.md)

**The pair comes closest on its 19,640th pass.** At that instant the bodies are between $`5.8\times10^{-29}`$ and $`7.3\times10^{-29}`$ of their initial distance apart. They never touch, even if we follow them forever.

That forecast is for the midpoint launch below. Vary one velocity across a range only a trillionth wide and [exactly 22 settings give a collision](../ThreeBody/WaveSevenResults.lean#L25). At 21 other settings, two different passes tie for closest. The counts hold for **every** allowed outward speed, considered separately.

## Set up the launch

Use three unit point masses and set the gravitational constant to one. A starts 500 units from the center of B and C. The pair starts one unit apart. The third coordinate is zero for all positions and velocities.

| Body | Position | Velocity |
| --- | --- | --- |
| A | $`(300,400)`$ | $`p(3/5,4/5)`$ |
| B | $`(-1/2,0)`$ | $`(0,-k/2)`$ |
| C | $`(1/2,0)`$ | $`(0,k/2)`$ |

* Set the outward speed $`p`$ anywhere from 1 through 1.0000000003.
* Set the sideways relative velocity $`k`$ anywhere from −0.0000018031526 through −0.0000018031516.
* For the opening example, take $`k_0=-0.0000018031521`$ exactly. That is the midpoint. The example works for every allowed $`p`$.

A pass is a local minimum of the distance between B and C at positive time. **Lean numbers the first pass 0.** The 19,640th pass has index 19,639. The [time window](../ThreeBody/SpaceFlyoutPreciseDeep.lean#L32) for the midpoint is 30,849.6538 to 30,849.6551 in physical time units. The [distance bounds](../ThreeBody/SpatialNoiseResults.lean#L43) apply to the minimum over **all future time**, including between passes.

## What changes when the velocity changes?

![Twenty-two valleys in the closest distance. Two adjacent valleys are enlarged below. At the midpoint the closest pass has index 19,639.](data/precision.svg)

Read from left to right as $`k`$ increases. Each valley contains one collision velocity for a fixed $`p`$. Each peak marks a change of closest pass. The blue band shows the error allowed by the proof. Where it reaches zero we need the separate [collision theorem](../ThreeBody/WaveSevenResults.lean#L33) to know whether an exact collision occurs. The [drawing](../checks/moments/graph.py) uses rational bounds and rounds the screen coordinates.

Across the entire interval, the [closest pass](../ThreeBody/WaveSevenResults.lean#L46) has an index from 19,629 through 19,650. [Every closest instant](../ThreeBody/SpatialNoiseResults.lean#L38) lies strictly between 30,833.9458 and 30,866.9339. Each of the 22 collision velocities gives [one contact](../ThreeBody/SpaceFlyoutMomentsPhysical.lean#L57). The continuation at contact is the one specified in the [spatial proof](Spatial.md).

## How much precision does the forecast need?

An error of up to $`10^{-16}`$ on either side of the midpoint [leaves the closest pass unchanged](../ThreeBody/WaveSevenResults.lean#L54). The distance bounds widen to 57 through 74 times $`10^{-30}`$. That still rules out a collision for all time.

Now suppose a reading gives **−0.000001803152107 with an error of up to $`2\times10^{-15}`$**. That reading covers the peak just left of zero in the enlarged view. At each fixed outward speed, [one exact velocity separates the two answers](../ThreeBody/SpatialNoiseResults.lean#L29).

| True velocity within the reading | Pass indices attaining the minimum |
| --- | --- |
| Below the change | 19,640 alone |
| Exactly at the change | 19,639 and 19,640 |
| Above the change | 19,639 alone |

[Both endpoints](../ThreeBody/SpatialNoiseResults.lean#L32) agree with the reading and give different answers. Even a perfect calculation using just that reading cannot always choose one index correctly. The [minimum distance](../ThreeBody/SpatialForecastRule.lean#L22) stays strictly between 102 and 170 times $`10^{-30}`$ throughout this smaller interval.

## How the forecast works

The [order-five calculation](Boxes.md) confines the closest passes to 158 possible indices. It also handles a separate velocity interval where no pass ever attains the limiting distance. Here we use a more precise calculation on the interval where a minimum exists.

1. **Estimate the sideways velocity that would make each pass a collision.** The third body's pull changes the pair's angular momentum. The [order-seven proof](../ThreeBody/WaveSevenReadout.lean) bounds the effect of that pull, including the error from terms beyond the expansion. For each relevant index $`n`$ the [rational estimate](../ThreeBody/SpaceFlyoutPreciseTable.lean#L33) misses the collision velocity by at most $`9\times10^{-16}`$. The midpoint of two successive estimates locates the change of closest pass to within $`9.1\times10^{-16}`$.
2. **Compare the proposed velocity with those 22 estimates.** If $`b`$ is the smallest absolute difference and $`M`$ is the all-time minimum distance, the [score bound](../ThreeBody/SpaceFlyoutPreciseOutcomes.lean#L37) gives $`|2\sqrt M-b|\le 9.1\times10^{-16}`$. For a reading with uncertainty $`\delta`$ use $`e=9.1\times10^{-16}+\delta`$. The whole reading must lie inside the allowed interval.
3. **Keep every index that could win.** The [reader](../ThreeBody/SpaceFlyoutPreciseCompute.lean#L38) retains scores at most $`b+2e`$. [Lean proves](../ThreeBody/WaveSevenUse.lean#L24) this covers every minimizing time and gives the following bounds.

```math
\frac{\max(0,b-e)^2}{4}\le M\le\frac{(b+e)^2}{4}.
```

A single candidate certifies a unique closest pass. With several candidates the list can contain extra indices. The [two-pass reading](../ThreeBody/SpatialForecastDecision.lean#L42) above has a separate proof that both indices are necessary.

## Check or challenge the result

[Try the forecast](../checks/moments/README.md) with a different reading, then compare [the physical definitions](../ThreeBody/SpaceFlyoutPreciseVerify.lean#L36) with what the reader prints. [All formal statements](AuditPrecision.md) include the exact arithmetic, rejected certificates and probability results.

The estimated velocities are fractions. The exact collision velocities can be different real numbers. Substituting a printed decimal into a simulation is unlikely to reproduce an exact collision. All 22 settings belong to [one equal-mass family](Collisions.md), and the narrow bounds above use its specified starting geometry. They give no universal running time or collision test for arbitrary starts.
