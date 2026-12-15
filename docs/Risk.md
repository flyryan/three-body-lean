# Can a small velocity error change the chance of a collision?

[Set up the experiment](Precision.md#set-up-the-launch) · [Lean theorem](../ThreeBody/SpatialNoiseResults.lean#L15) · [Proof audit](AuditPrecision.md)

Choose a sideways velocity uniformly in an interval one trillionth wide. Exactly 22 velocities make the pair collide. A continuous uniform draw has **zero probability** of hitting any of those 22 numbers exactly. The chance of getting very close is much larger.

At a fixed outward speed, if a device can change the chosen velocity by at most $`10^{-18}`$, the chance of an exact collision can rise to **44 in a million**. The upper limit is sharp. It depends on what the device can do with distinct inputs.

## How often do the bodies get close?

Use the three equal masses in [the forecast](Precision.md). Fix $`p`$ anywhere in $`[1,1.0000000003]`$ and draw $`k`$ uniformly from −0.0000018031526 through −0.0000018031516. To get a probability, divide the length of the set of successful velocities by the total interval length.

Count a success if B and C ever get **strictly closer than** $`10^{-34}`$ times their initial distance, including an exact collision.

* [Exact velocities](../ThreeBody/SpatialNoiseNumbers.lean#L26) give a probability between **0.08730392% and 0.0887128%**.
* [Allowing errors in both velocities](../ThreeBody/SpatialNoiseNumbers.lean#L36) widens the bounds to **0.08256017% and 0.09345655%**.

With exact velocities, excluding [all launches without positive clearance](../ThreeBody/SpatialNoiseNumbers.lean#L44) leaves the probability unchanged. Positive clearance means a fixed distance greater than zero separates the bodies for all future time.

With errors, the [realized velocities](../ThreeBody/WaveFiveFinite.lean#L24) can depend on the draw in any measurable way. The outward speed must stay in the stated interval and move by at most $`3\times10^{-17}`$. The sideways velocity can move by up to $`10^{-18}`$, even across an endpoint. The two errors can be related.

## Why the square root appears

Each of the [22 collision velocities](../ThreeBody/WaveSevenResults.lean#L33) has a small interval around it where the pair gets close. Shift the input by a small amount and the distance grows roughly as the **square** of the shift. Halving the width of an interval therefore takes roughly a fourfold reduction in the target distance.

The [proof](../ThreeBody/SpatialNoiseVisit.lean#L43) gives explicit bounds. For exact inputs and any $`0<R\le 10^{-30}`$, let $`P(R)`$ be the chance of ever coming strictly within $`R`$. As a fraction of all launches,

```math
8.72\le\frac{P(R)}{10^{13}\sqrt R}\le8.88.
```

Why does the [wider experiment](Chance.md) give a cube root? Its velocity range includes infinitely many collision settings approaching one limit. Many intervals overlap. Here there are 22 separate intervals, and we can bound their lengths one at a time. The [error estimate](../ThreeBody/SpatialNoiseSandwich.lean) accounts for velocities entering and leaving those intervals.

## How a device could change the probability of exact contact

Keep $`p`$ fixed. Suppose the device turns the requested velocity $`k`$ into $`v(k)`$. A continuous, nondecreasing adjustment preserves order and may send a whole interval to one value. Require it to map the launch interval into itself and to satisfy $`|v(k)-k|\le d`$ everywhere.

* If the adjustment is [one-to-one](../ThreeBody/SpatialNoiseDistinct.lean#L47), each collision velocity can have at most one original input. The probability stays zero.
* Otherwise a collision can only come from within $`d`$ of one of the 22 velocities. There are at most 22 intervals of length $`2d`$. Divide by $`10^{-12}`$ to get the upper bound.
* To reach that bound, [send each of those intervals to its central collision velocity](../ThreeBody/SpatialNoisePin.lean#L52). The [connecting pieces](../ThreeBody/SpatialNoiseFlatten.lean#L24) keep the adjustment continuous and ordered. Narrower flat intervals realize every intermediate probability.

For $`0\le d\le 2.4\times10^{-15}`$, the [exact range of possible probabilities](../ThreeBody/SpatialNoiseRange.lean#L42) is

```math
[0,\ 44\times10^{12}d].
```

At $`d=10^{-18}`$ this gives [0 through 0.0044%](../ThreeBody/SpatialNoiseRange.lean#L58). The construction uses the **exact real collision velocities**. It demonstrates the most an adjustment could do. Ordinary decimal rounding has no reason to land on those exact numbers.

## When both velocities can change

Let $`u(k)`$ be the realized outward speed. The [upper bound](../ThreeBody/SpatialNoiseContactBound.lean#L54) still holds for measurable changes whenever $`u(k)\ge 1`$ and, for every draw,

```math
|v(k)-k|+\frac{|u(k)-p|}{384}\le d.
```

The [zero-probability conclusion](../ThreeBody/SpatialNoiseDistinct.lean#L42) also holds if any two different inputs $`x,y`$ in the interval satisfy $`|u(x)-u(y)|<384\,|v(x)-v(y)|`$. This condition prevents a whole interval of inputs from being mapped onto the same collision curve. The number 384 comes from the [velocity comparison](../ThreeBody/SpatialNoisePerturb.lean).

These probabilities describe a specified sampling rule for a mathematical experiment. Changing that rule can change even the [power of the distance](Sampling.md) in a probability estimate.
