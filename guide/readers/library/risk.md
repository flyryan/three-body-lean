<a name="what-difference-can-a-trillionth-in-velocity-make"></a>

# Velocity uncertainty and encounter statistics

[Index](../INDEX.md) · [Results](../PASSES.md) · [Verification](../../CHECKING.md)

The probabilities below concern specified laws on one launch parameter. They come from the lengths of overlapping intervals about the collision velocities. The numerical results apply to the stated velocity boxes.

<a name="which-pass-will-bring-the-pair-closest"></a>

## [Twenty-two collision settings](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md)

For each admissible outward speed, the specified interval of width 10⁻¹² contains exactly 22 collision velocities. At its midpoint the pair avoids collision and comes closest on pass 19,640.

[`counts`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveSevenResults.lean#L25) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/moments/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPrecision.md) · [`ThreeBody.WaveSevenResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="a-prediction-nearly-20000-passes-ahead"></a>

## [Bounds on the time of closest approach](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Boxes.md)

An order-five calculation bounds the dates of closest approach on two small velocity rectangles. An upper distance bound alone allows a collision.

[`deep`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveFiveDates.lean#L40) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/wavekernel/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditBoxes.md) · [`ThreeBody.WaveFiveDates`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-a-small-velocity-error-change-the-chance-of-a-collision"></a>

## [Exact contact after rounding](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Risk.md)

A uniform draw on the specified interval gives zero probability of exact contact. For fixed outward speed, a velocity correction bounded by 10⁻¹⁸ can raise this probability to 44 in a million. The bound is sharp.

[`all_speeds`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNoiseResults.lean#L15) · [`ThreeBody.SpatialNoiseResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-likely-is-a-very-close-pass"></a>

## [The cube-root law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Chance.md)

For uniform transverse velocity on the specified range, the probability of ever entering separation below a small radius is asymptotic to a positive constant times the cube root of the radius.

[`fixed_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTubeResults.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditChance.md) · [`ThreeBody.SpatialTubeResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-long-until-the-first-close-pass"></a>

## [Conditional waiting time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md)

Among launches that eventually reach a small radius, the time for a fixed interior quantile grows like the inverse sixth root of the radius. The limiting period relates physical time to pass number.

[`fixed_speed`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWaitResults.lean#L31) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWaiting.md) · [`ThreeBody.SpatialWaitResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-changes-if-some-launch-velocities-are-more-likely"></a>

## [Nonuniform sampling](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Sampling.md)

A continuous density positive at the critical velocity changes the leading probability coefficient but preserves the limiting conditional waiting-time law. Mass concentrated near an isolated collision setting can change the law.

[`general`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeightResults.lean#L44) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSampling.md) · [`ThreeBody.SpatialWeightResults`](../../CHECKING.md#checking-one-main-theorem)

<a name="from-launch-velocity-to-final-rotation-and-back"></a>

## [Limiting angular momentum](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spin.md)

In the example the inner partners start at rest. Unequal tidal accelerations give positive limiting angular momentum. Lean proves the error bound and a program run supplies the displayed decimals.

[`spin`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutShiftBatch.lean#L47) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/wave/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpin.md) · [`ThreeBody.SpaceFlyoutShiftBatch`](../../CHECKING.md#checking-one-main-theorem)

<a name="calculating-the-sideways-velocity-without-following-the-orbit"></a>

## [A computation at launch](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Wave.md)

Successive corrections account for cancellation of tidal torque over a cycle. On successful evaluation a bound on the remaining contribution certifies the velocity estimate.

[`run_ok`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutWaveRun.lean#L43) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/shooting/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWave.md) · [`ThreeBody.SpaceFlyoutWaveRun`](../../CHECKING.md#checking-one-main-theorem)

<a name="choosing-how-close-the-bodies-pass"></a>

## [Prescribing the minimum distance](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Aiming.md)

A sufficiently small positive gap in the specified range gives two velocity choices for a fixed pass. Prescribing the limit of successive minimum distances gives a separate two-solution problem.

[`two`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutPeriInverse.lean#L66) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/shooting/README.md#safe-intervals) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAiming.md) · [`ThreeBody.SpaceFlyoutPeriInverse`](../../CHECKING.md#checking-one-main-theorem)
