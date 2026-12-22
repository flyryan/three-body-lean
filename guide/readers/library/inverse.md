<a name="can-a-missing-measurement-be-recovered"></a>

# Recovery from encounter data

[Index](../INDEX.md) · [Results](../LIMITS.md) · [Verification](../../CHECKING.md)

The measurements are seven times and seven distances. Recovering a common multiplier of the initial velocities depends on differences of approximation errors between launches. Recovery of twelve independent inputs from twelve measurements currently applies to a quadratic model.

<a name="what-can-we-recover-from-measurements"></a>

## [Observables and initial conditions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Measurements.md)

What a measurement of the inertia rate says about direct collapse depends on the initial positions, energy and masses supplied with it.

[`by_slope`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TraceLaunch.lean#L51) · [`ThreeBody.TraceLaunch`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-accurate-are-the-predictions-if-the-starting-speeds-change"></a>

## [Polynomial enclosures](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Predictions.md)

For each of the fourteen measurements, the deviation from a proposed polynomial is bounded over a range of velocity multipliers, conditional on successful numerical verification.

[`table_test`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransportPredictions.lean#L31) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#tracking-signed-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPredictions.md) · [`ThreeBody.SpatialTransportPredictions`](../../CHECKING.md#checking-one-main-theorem)

<a name="finding-the-launch-speed-from-close-passes"></a>

## [Two readings at finite precision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recovery.md)

At fixed calibration, elimination of a shared quadratic term gives a bound on the uncertainty in the multiplier from two labelled readings, including rounding.

[`all_pairs`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonDecodePair.lean#L70) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRecovery.md) · [`ThreeBody.SpaceNewtonDecodePair`](../../CHECKING.md#checking-one-main-theorem)

<a name="distinguishing-two-nearly-identical-launches"></a>

## [Two nearby multipliers](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Refine.md)

The test multipliers differ by 2⁻⁹⁰. The interval search allows six replaced measurements. Its conclusion requires the stated data and error bounds.

[`next_ok`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonSecRefineStep.lean#L78) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#improving-the-launch-estimate) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRefine.md) · [`ThreeBody.SpaceNewtonSecRefineStep`](../../CHECKING.md#checking-one-main-theorem)

<a name="two-exact-readings-identify-the-launch"></a>

## [The minimum number of exact readings](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Secants.md)

At fixed calibration any two distinct labelled readings identify the multiplier. No one slot suffices uniformly. The comparison of error differences uses a separate numerical check.

[`Measurements.identify`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonExact.lean#L58) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-changes-in-the-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSecants.md) · [`ThreeBody.SpatialRibbonExact`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-twelve-readings-can-recover"></a>

## [All 91 selections of twelve readings](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ReadingTable.md)

For the stored quadratic model on the specified box, Lean checks recovery for each choice of twelve out of fourteen readings. Transfer to the physical map requires derivative bounds.

[`inverse_from_source`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingForward.lean#L47) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReadingTable.md) · [`ThreeBody.ReadingForward`](../../CHECKING.md#checking-one-main-theorem)
