# Can one graph replace three cameras?

[All questions](../INDEX.md) · [Short explanation](../SIZE.md) · [How to check](../../CHECKING.md)

If the size grows like time squared, the pair may still be bound or may separate. Smaller terms decide which happens. The seven-way classification needs a motion lasting for the entire future. The separate recovery theorems use more detail, such as late contacts or exact agreement of size records.

## [What can one measurement reveal about three bodies?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeRecords.md)

Add the three squared distances from the center of mass, weighting each by mass. With the masses and gravity known, the long-term growth of this number distinguishes seven outcomes. The outcome alone leaves many possible motions.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#recovering-motion-from-size)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `scalar_readout` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombReadout`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombReadout`

</details>

## [Can one measurement reveal the final motion?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FinalMotion.md)

For a complete future, subtract the leading growth of size and inspect what remains. With masses and gravity known, the smaller terms distinguish even a bounded pair from one slowly separating.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFinalMotion.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `scalar_readout` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombReadout`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombReadout`

</details>

## [One whole number per unit of time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeSamples.md)

Save a rounded-down size once per unit time forever. Any finite number of corrupted entries still leaves the seven outcomes distinguishable. There is no finite stopping rule in this result.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombCadence.lean#L78) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSizeSamples.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `integer_scale` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombCadence`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombCadence`

</details>

## [What the size record reveals about a hidden pair](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EnergyRecord.md)

In linear escape with a bounded pair whose distance does not settle to a positive constant, take second differences at two incommensurate intervals. They reveal the limiting periodic separation with a mass factor.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L88)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `launch` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombRecoveredWave`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombRecoveredWave`

</details>

## [Weighing three bodies from one size record](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Weigh.md)

Give the total mass 12, the gravity and Burrau’s size graph. The escape and the pair’s oscillation force masses 3, 4, 5. The two partners can still exchange labels.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Readings.lean#L41) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Weigh.md#check-in-lean)

## [A finite test for two complete size records](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteRecord.md)

At an ordinary start a fixed finite number of exact derivatives determines the entire size history and all contact dates. Finite generation proves existence of the order without giving its value.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSignalLaunch.lean#L28) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFiniteRecord.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `finite_launch` and replay its imports.

1. `lake build ThreeBody.SpatialSignalLaunch`
2. `lake env leanchecker --fresh ThreeBody.SpatialSignalLaunch`

</details>

## [Comparing starting data and designing an observation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OrbitTest.md)

For rational starting data try at most six permutations and compare invariant measurements. This decides whether two launches agree up to the allowed frame, label and scale changes. Identical size graphs alone can mislead.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialScaleDecision.lean#L58) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditOrbitTest.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `whole` and replay its imports.

1. `lake build ThreeBody.SpatialScaleDecision`
2. `lake env leanchecker --fresh ThreeBody.SpatialScaleDecision`

</details>

## [Reconstructing the motion from one size graph](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OneGraph.md)

If the escaping body recedes at least linearly and the bounded pair collides arbitrarily late, the record identifies the whole motion up to the allowed transformations. Repeated contacts supply additional information.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialImprintRecurrent.lean#L79) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditOneGraph.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `recurrent_tail_iff` and replay its imports.

1. `lake build ThreeBody.SpatialImprintRecurrent`
2. `lake env leanchecker --fresh ThreeBody.SpatialImprintRecurrent`

</details>

## [Recovering a collision from positions and velocities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Impact.md)

At an exact binary collision position is still meaningful. The transformed clock lets a solver return two approximations to the same point. The ordinary velocity need not exist there.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceReadOffset.lean#L70) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#reconstructing-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditImpact.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `initial_reaches` and replay its imports.

1. `lake build ThreeBody.SpaceReadOffset`
2. `lake env leanchecker --fresh ThreeBody.SpaceReadOffset`

</details>

## [What a collision reveals about the masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ImpactRecord.md)

In a worked example two local size records at different contacts reveal which mass stayed outside each encounter. The argument uses exact functions around those dates, each containing more information than a point sample.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L75) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditImpactRecord.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `two_masses` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactTwoSystems`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactTwoSystems`

</details>

## [When does one size graph determine the whole orbit?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LateWeights.md)

With gravity known, a record of linear escape with a bounded, repeatedly colliding pair determines all masses up to their assignment. Distinct contacts can be compared without an initial total.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSignalSpectrum.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLateWeights.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `spectrum` and replay its imports.

1. `lake build ThreeBody.SpatialSignalSpectrum`
2. `lake env leanchecker --fresh ThreeBody.SpatialSignalSpectrum`

</details>
