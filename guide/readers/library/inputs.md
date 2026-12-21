# Does it matter how you give the initial velocity?

[All questions](../INDEX.md) · [Short explanation](../LIMITS.md) · [How to check](../../CHECKING.md)

The same rational velocity may be supplied as a fraction or by a program giving approximations. A denominator and numerator settle equality with zero. An arbitrarily long wait for a program to change its answer can encode the halting problem. Even exact knowledge of several conserved quantities can leave this distinction intact.

## [Can a program always tell a collision from a near miss?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Names.md)

A program can delay revealing a tiny positive velocity. Even when that velocity is rational, approximation programs can encode an undecidable question. Explicit fractions are a different input model.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNamesHalting.lean#L23)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `limits` and replay its imports.

1. `lake build ThreeBody.SpatialNamesHalting`
2. `lake env leanchecker --fresh ThreeBody.SpatialNamesHalting`

</details>

## [When a program supplies the starting velocities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FixedData.md)

Hold the energy and both momenta fixed. Velocity programs that eventually return exact fractions still leave contact undecidable on this family. Supplying the fractions directly permits an integer test.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialShearDecision.lean#L56)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `physical` and replay its imports.

1. `lake build ThreeBody.SpatialShearDecision`
2. `lake env leanchecker --fresh ThreeBody.SpatialShearDecision`

</details>

## [Exactly two launches lead to a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/VelocitySphere.md)

Fix a collinear arrangement and redistribute the velocities under the stated conservation laws. For the specified speeds the possibilities form a sphere. Only two points give collisions, and there the pair keeps colliding.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialShearPoles.lean#L85) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditVelocitySphere.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `classify` and replay its imports.

1. `lake build ThreeBody.SpatialShearPoles`
2. `lake env leanchecker --fresh ThreeBody.SpatialShearPoles`

</details>
