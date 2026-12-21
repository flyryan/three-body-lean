# Can a triangle keep its shape, or lose it?

[All questions](../INDEX.md) · [Short explanation](../FALLS.md) · [How to check](../../CHECKING.md)

Start three equal masses together at zero energy. A changing triangle passes through the levels of a shape disk in order until it reaches the rim. Its first alignment determines the earlier shape history. The separate problem of minimizing action along a line allows unequal masses and arbitrary travel time.

## [The first time three equal masses line up](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstAlignment.md)

For equal masses emerging together at zero energy, a changing shape reaches the edge of the shape disk in finite time. The first alignment fixes the earlier shape history.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L47)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `spatial` and replay its imports.

1. `lake build ThreeBody.PhysicalAlignment`
2. `lake env leanchecker --fresh ThreeBody.PhysicalAlignment`

</details>

## [A sharp free-time criterion for Euler ejections](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Euler.md)

Send three bodies out along the line in fixed proportions. Two gaps decide whether a detour can lower the action at any nonnegative energy. With unit outer masses, the middle mass must be at least 55/4 for the straight trip to minimize it.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/EulerEjections-reading.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Clock.lean#L153)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Gaps.all_energies` and replay its imports.

1. `lake build ThreeBody.Clock`
2. `lake env leanchecker --fresh ThreeBody.Clock`

</details>

## [Can a triangle stay almost symmetric forever?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AlmostSymmetric.md)

Start near a symmetric flight and choose a small perturbation that misses all collisions. At every negative energy a complete equal-mass flight can stay arbitrarily close to isosceles yet be scalene at launch. Bounded motion remains open.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/NearIsosceles.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/EscapeFamily.lean#L37) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-almost-symmetric-flyby)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `family` and replay its imports.

1. `lake build ThreeBody.EscapeFamily`
2. `lake env leanchecker --fresh ThreeBody.EscapeFamily`

</details>

## [A triangle that lines up while every side gets longer](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MovingLineup.md)

A triangle starting with sides 20, 51 and 37 can flatten before time one while every distance increases. Separate bounds on area and side lengths explain how.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/GrowingMotion.lean#L66)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `example_from_data` and replay its imports.

1. `lake build ThreeBody.GrowingMotion`
2. `lake env leanchecker --fresh ThreeBody.GrowingMotion`

</details>

## [Can three bodies line up in any order?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupSequences.md)

The drafts prescribe sequences of crossings. Some allow neighboring repeats to cancel and others prescribe every crossing. The proposed general existence arguments await independent review.

[Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-prescribed-lineups)

## [Repeating orbits when total angular momentum is zero](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PeriodicMotion.md)

In the list 1 2 2 1 3 2, removing two adjacent 2s reveals two adjacent 1s. Lean checks cancellation across block boundaries. Realizing every proposed record by an orbit requires further work.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PassageWords.lean#L67) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#orbits-and-lineups)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `across` and replay its imports.

1. `lake build ThreeBody.PassageWords`
2. `lake env leanchecker --fresh ThreeBody.PassageWords`

</details>
