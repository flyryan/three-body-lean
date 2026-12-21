# Can a collision identify a whole orbit?

[All questions](../INDEX.md) · [Short explanation](../SIZE.md) · [How to check](../../CHECKING.md)

Replace time relative to impact by a cube. The early coefficients pin down at most two possible energies for known masses and gravity. With energy supplied, order 16 identifies the orbit. Without that extra number, order 20 works across all known mass lists. The order of a coefficient and the number of queries count different things.

## [What one collision reveals when we know the masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md)

Use the signed cube root of time from a binary collision. With masses and gravity known, coefficients through 20 fix the orbit. The remaining energy ambiguity can survive through order 19.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-order-20-cutoff) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwenty.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `sharp` and replay its imports.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`

</details>

## [How much of one collision is enough?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md)

Supply the energy along with the masses and gravity. The uniform order for reconstruction falls to 16. A special direction can leave two motions matching through 15, even at the same collision date.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFourthUniversal.lean#L51) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSharpOrders.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `fixed_iff` and replay its imports.

1. `lake build ThreeBody.SpatialFourthUniversal`
2. `lake env leanchecker --fresh ThreeBody.SpatialFourthUniversal`

</details>

## [Six numbers at a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixNumbers.md)

Six well-chosen coefficients leave at most 24 motions with known masses and gravity. For three distinct masses that particular list can leave all 24. Identifying one motion requires more information.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTwoDozenSharp.lean#L74) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSixNumbers.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `sharp` and replay its imports.

1. `lake build ThreeBody.SpatialTwoDozenSharp`
2. `lake env leanchecker --fresh ThreeBody.SpatialTwoDozenSharp`

</details>

## [Nine measurements at a binary collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NineNumbers.md)

With masses unknown, nine chosen coefficients guarantee a finite list. Even eight adaptively chosen coefficients can leave continuously many possibilities. The lower bound uses independent physical parameters.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSimilarityLeast.lean#L90) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditNineNumbers.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `least` and replay its imports.

1. `lake build ThreeBody.SpatialSimilarityLeast`
2. `lake env leanchecker --fresh ThreeBody.SpatialSimilarityLeast`

</details>

## [The first order that guarantees finitely many orbits](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteOrbits.md)

Use every coefficient through 16 with no supplied masses or conserved quantities. Algebraic constraints allow at most 120 orbits modulo the stated transformations. The worst possible count remains open here.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTurningOrbits.lean#L87) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFiniteOrbits.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `finite_orbits` and replay its imports.

1. `lake build ThreeBody.SpatialTurningOrbits`
2. `lake env leanchecker --fresh ThreeBody.SpatialTurningOrbits`

</details>

## [When a collision hides a direction of motion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FreeDirection.md)

At order 15 a two-candidate test separates a finite case from one allowing a whole interval of next coefficients when the date is free. Realization at short first-contact times needs separate care.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPrefixDichotomy.lean#L102) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFreeDirection.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `explicit` and replay its imports.

1. `lake build ThreeBody.SpatialPrefixDichotomy`
2. `lake env leanchecker --fresh ThreeBody.SpatialPrefixDichotomy`

</details>

## [How many numbers tell us whether the motion reverses?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeNumbers.md)

Can two adaptively chosen coefficients test time reversal with unknown masses? Examples give the same replies and different answers. Three specified odd coefficients do suffice.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSymmetryQueriesMinimum.lean#L64) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeNumbers.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `minimum` and replay its imports.

1. `lake build ThreeBody.SpatialSymmetryQueriesMinimum`
2. `lake env leanchecker --fresh ThreeBody.SpatialSymmetryQueriesMinimum`

</details>

## [Can you tell if the whole motion runs the same way backward?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversal.md)

A time-reversed film must match after one frame change and a fixed relabeling. The exact test requires the coefficients of orders 3, 13 and 15 all to vanish.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimeMirrorCheck.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReversal.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `iff_test` and replay its imports.

1. `lake build ThreeBody.SpatialTimeMirrorCheck`
2. `lake env leanchecker --fresh ThreeBody.SpatialTimeMirrorCheck`

</details>

## [One finite comparison at any time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AllOrders.md)

At any shared binary collision some finite prefix settles equality of two entire size records, even at different masses. Its least universal length is unknown. Graph agreement can leave more than one orbit.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAllRowsUniform.lean#L72) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#collision-coefficients-at-any-order) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAllOrders.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `universal` and replay its imports.

1. `lake build ThreeBody.SpatialAllRowsUniform`
2. `lake env leanchecker --fresh ThreeBody.SpatialAllRowsUniform`

</details>
