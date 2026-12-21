# Can two different systems look the same?

[All questions](../INDEX.md) · [Short explanation](../SIZE.md) · [How to check](../../CHECKING.md)

At a binary meeting, matching many coefficients can still hide the sign of the energy when the masses are unknown. The proofs construct actual motions from admissible local data, then compare the first coefficient that differs. An approach at a known angle can give additional information. These examples do not establish a universal order for unknown masses.

## [Which collision records are physically possible?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CollisionData.md)

Two quite different mass triples can agree through order 19 even at the same energy and angular momentum. In one constructed example, testing the next coefficient resolves which one fits.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialLiftCount.lean#L81) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCollisionData.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `nineteen` and replay its imports.

1. `lake build ThreeBody.SpatialLiftCount`
2. `lake env leanchecker --fresh ThreeBody.SpatialLiftCount`

</details>

## [Can two different orbits leave the same collision record?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoOrbits.md)

Give the energy and angular momentum magnitude but withhold the masses. Order 16 narrows the list of motions to at most two up to the allowed transformations. Both possibilities can occur.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialDoubleTwoOrbits.lean#L75) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwoOrbits.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `two` and replay its imports.

1. `lake build ThreeBody.SpatialDoubleTwoOrbits`
2. `lake env leanchecker --fresh ThreeBody.SpatialDoubleTwoOrbits`

</details>

## [How many motions can look the same at a collision?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MoreOrbits.md)

Remove the extra measurements. Five distinct mass choices can agree through order 17, even with a common date and colliding labels. Exact equations certify the examples.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#five-motions-and-a-pair-with-fixed-masses) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMoreOrbits.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `five_records` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen`

</details>

## [How many size readings are enough?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeChoices.md)

With a fixed finite list of candidates and a sufficiently short interval, use the center or the two ends if the error bound is known. Covering every accuracy at once can require all three dates.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWindowSharpBudget.lean#L139) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#three-alternatives-at-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeChoices.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `optimal` and replay its imports.

1. `lake build ThreeBody.SpatialWindowSharpBudget`
2. `lake env leanchecker --fresh ThreeBody.SpatialWindowSharpBudget`

</details>

## [Two different mass triples agree through order 23](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongMatch.md)

One partner can outweigh another by over 100,000 to one while nearly equal masses give the same answers through order 23. In the certified examples the next coefficient separates the two candidates.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L50) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#two-orbits-through-order-23) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLongMatch.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `twenty_three` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact`

</details>

## [The sign of the energy can stay hidden through order 25](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/HiddenEnergy.md)

With no mass measurements, opposite energy signs can fit the same coefficients through 25. Even knowing the gravity, date and colliding pair cannot repair this loss of information.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeExact.lean#L65) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#opposite-energy-signs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditHiddenEnergy.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `opposite_energy` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeExact`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeExact`

</details>

## [One collision at any angle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AnyContact.md)

Give the three masses, gravity and energy. Order 16 determines the whole motion even for a perpendicular approach. The observer need not identify the colliding pair in advance.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEverySixteen.lean#L43) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAnyContact.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `sixteen_orbit` and replay its imports.

1. `lake build ThreeBody.SpatialEverySixteen`
2. `lake env leanchecker --fresh ThreeBody.SpatialEverySixteen`

</details>

## [When does one more derivative separate two orbits?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AngleTest.md)

With energy and angular momentum magnitude known, order 17 breaks an order-16 tie exactly when the squared cosine of the approach angle changes at impact. The rate uses ordinary physical time.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSweepTest.lean#L62) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAngleTest.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `separates` and replay its imports.

1. `lake build ThreeBody.SpatialSweepTest`
2. `lake env leanchecker --fresh ThreeBody.SpatialSweepTest`

</details>

## [How many derivatives are necessary?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpAngles.md)

Under that changing-angle condition, energy and angular momentum magnitude make 17 sufficient and sometimes necessary. Requiring a squared cosine of at least one third lowers the sharp order to 15.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSplitSharp.lean#L51) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSharpAngles.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `sharp` and replay its imports.

1. `lake build ThreeBody.SpatialSplitSharp`
2. `lake env leanchecker --fresh ThreeBody.SpatialSplitSharp`

</details>

## [What one collision reveals about three unequal masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AxialContact.md)

When the third body lies along the approach direction, seven quantities can miss which unequal partner is nearer. An eighth resolves this under the mass and motion conditions in the guide.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAxialEvent.lean#L57) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxialContact.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `alone` and replay its imports.

1. `lake build ThreeBody.SpatialAxialEvent`
2. `lake env leanchecker --fresh ThreeBody.SpatialAxialEvent`

</details>

## [How much can one collision tell us?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AxialThreshold.md)

Divide the pair’s total mass by the outside mass. For the axial test the guarantee for every split holds at 6.719. At 6.72 a split can already be ambiguous.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAliasThreshold.lean#L55) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxialThreshold.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `universal_iff` and replay its imports.

1. `lake build ThreeBody.SpatialAliasThreshold`
2. `lake env leanchecker --fresh ThreeBody.SpatialAliasThreshold`

</details>
