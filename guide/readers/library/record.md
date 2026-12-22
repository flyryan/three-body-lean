<a name="can-one-graph-replace-three-cameras"></a>

# The barycentric moment of inertia

[Index](../INDEX.md) · [Results](../SIZE.md) · [Verification](../../CHECKING.md)

Write $`I=\sum_i m_i\|q_i-q_{\mathrm{cm}}\|^2`$. The asymptotic behaviour of this scalar and equality of two complete time records are distinct kinds of information. The classification at infinity presupposes a complete future.

<a name="what-can-one-measurement-reveal-about-three-bodies"></a>

## [Seven final motions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeRecords.md)

At known masses and gravity, the growth of the inertia distinguishes seven types of final motion. Many different motions have the same type.

[`scalar_readout`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#recovering-motion-from-size) · [`ThreeBody.SpaceFlyoutCoulombReadout`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-one-measurement-reveal-the-final-motion"></a>

## [Distinguishing the quadratic-growth cases](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FinalMotion.md)

After subtraction of the leading growth, lower-order terms distinguish a bounded binary from a pair separating more slowly than the escaping body.

[`scalar_readout`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFinalMotion.md) · [`ThreeBody.SpaceFlyoutCoulombReadout`](../../CHECKING.md#checking-one-main-theorem)

<a name="one-whole-number-per-unit-of-time"></a>

## [Integer-time data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeSamples.md)

The integer parts of the inertia at successive integer times still distinguish the seven outcomes after any finite number of corruptions. The theorem uses an infinite sequence.

[`integer_scale`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombCadence.lean#L78) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSizeSamples.md) · [`ThreeBody.SpaceFlyoutCoulombCadence`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-the-size-record-reveals-about-a-hidden-pair"></a>

## [Recovering the limiting binary](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EnergyRecord.md)

Under linear escape with a bounded pair whose separation has no positive constant limit, second differences at two incommensurate spacings determine the limiting periodic separation with a mass factor.

[`launch`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L88) · [`ThreeBody.SpaceFlyoutCoulombRecoveredWave`](../../CHECKING.md#checking-one-main-theorem)

<a name="weighing-three-bodies-from-one-size-record"></a>

## [Determining the masses in Burrau’s problem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Weigh.md)

Given gravity, total mass 12 and the inertia record of the 3–4–5 release, the escaping mass is 3 and the other two masses are 4 and 5 up to interchange.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Readings.lean#L41) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Weigh.md#check-in-lean)

<a name="a-finite-test-for-two-complete-size-records"></a>

## [Finite determination at an ordinary instant](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteRecord.md)

A universal finite jet determines the entire inertia record, the maximal interval and the binary contact dates. Finite generation provides no numerical order.

[`finite_launch`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSignalLaunch.lean#L28) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFiniteRecord.md) · [`ThreeBody.SpatialSignalLaunch`](../../CHECKING.md#checking-one-main-theorem)

<a name="comparing-starting-data-and-designing-an-observation"></a>

## [Rational launches and equivalence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OrbitTest.md)

Checking the six permutations and the invariant data decides equivalence of rational launches under the specified frame, label and scale transformations. Equality of inertia functions alone is a different test.

[`whole`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialScaleDecision.lean#L58) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditOrbitTest.md) · [`ThreeBody.SpatialScaleDecision`](../../CHECKING.md#checking-one-main-theorem)

<a name="reconstructing-the-motion-from-one-size-graph"></a>

## [A complete inverse under recurrent collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OneGraph.md)

If the escaping body recedes at least linearly and the bounded pair collides arbitrarily late, the inertia record determines the whole motion up to the specified equivalences.

[`recurrent_tail_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialImprintRecurrent.lean#L79) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditOneGraph.md) · [`ThreeBody.SpatialImprintRecurrent`](../../CHECKING.md#checking-one-main-theorem)

<a name="recovering-a-collision-from-positions-and-velocities"></a>

## [Position evaluation at a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Impact.md)

The regularized clock permits simultaneous enclosure of the two coincident positions at a prescribed collision date. Ordinary velocities need not exist there.

[`initial_reaches`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceReadOffset.lean#L70) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#reconstructing-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditImpact.md) · [`ThreeBody.SpaceReadOffset`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-a-collision-reveals-about-the-masses"></a>

## [Different pairs at different collisions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ImpactRecord.md)

For the given example, two local inertia functions identify the spectator at each encounter. Each function supplies more than a single sampled value.

[`two_masses`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L75) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditImpactRecord.md) · [`ThreeBody.SpaceFlyoutCoulombImpactTwoSystems`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-does-one-size-graph-determine-the-whole-orbit"></a>

## [Masses from late collisions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LateWeights.md)

At known gravity, linear escape with a bounded recurrently colliding pair allows recovery of the masses up to assignment. No initial total mass is required.

[`spectrum`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSignalSpectrum.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLateWeights.md) · [`ThreeBody.SpatialSignalSpectrum`](../../CHECKING.md#checking-one-main-theorem)
