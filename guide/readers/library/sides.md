# If you can measure every side, what else do you need?

[All questions](../INDEX.md) · [Short explanation](../SIZE.md) · [How to check](../../CHECKING.md)

At rest the three length accelerations give three equations in the masses times gravity. A noncollinear, nonequilateral triangle gives a unique solution when the readings are feasible. With moving bodies, even matching lengths through four derivatives can hide later differences. One more derivative suffices with fixed masses and gravity.

## [Weighing three bodies at the instant of release](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixReadings.md)

Measure each side and its initial acceleration at rest. For a genuine triangle with at least two different side lengths a linear system determines the products of mass with gravity. An equilateral start loses information.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeighSix.lean#L68) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSixReadings.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `six` and replay its imports.

1. `lake build ThreeBody.SpatialWeighSix`
2. `lake env leanchecker --fresh ThreeBody.SpatialWeighSix`

</details>

## [Five derivatives determine all three distance histories](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideRecord.md)

With fixed masses and gravity, five derivatives plus the value of each labelled length at an ordinary instant determine all three histories. Equilateral launches can tie through four derivatives.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSideFive.lean#L37) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSideRecord.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `five` and replay its imports.

1. `lake build ThreeBody.SpatialSideFive`
2. `lake env leanchecker --fresh ThreeBody.SpatialSideFive`

</details>

## [Do the three distances determine the actual motion?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SameMotion.md)

If the sides ever differ, their full labelled histories fix one frame change for the entire motion at fixed masses and gravity. An always equilateral orbit can conceal the sense of rotation.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCongruenceException.lean#L22) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSameMotion.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `resolution` and replay its imports.

1. `lake build ThreeBody.SpatialCongruenceException`
2. `lake env leanchecker --fresh ThreeBody.SpatialCongruenceException`

</details>
