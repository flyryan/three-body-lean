# Will a departing body ever return?

[All questions](../INDEX.md) · [Short explanation](../ESCAPE.md) · [How to check](../../CHECKING.md)

In a 3–4–5 release an interval calculation controls the violent part of the motion. At the last step, a bound on future changes of angular momentum protects the surviving pair. The two flight checks are specific to their starting data. The forecasts use phase bounds to skip later revolutions.

## [A kernel proof of permanent escape from Burrau’s triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md)

The verified path to time 72 and an estimate valid forever show that mass 3 escapes. Every pair remains at least 1/2500 apart. The full check includes 3,896 numerical steps.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L163) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#reproduction)

## [Escape from a 36–77–85 right triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md)

For masses 36, 77 and 85 two escape tests work at time 67. Lean verifies the 410-step flight from rest. Mass 36 escapes, the other two stay bound, and every separation stays at least 1/1000 for all time.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/RightTriangle.lean#L15) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md#reproduction)

## [When one body escapes and the other two stay apart](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md)

A speed check rules out return and an energy check keeps the pair bound. Comparing spin with the largest possible future loss rules out a later inner collision. These are sufficient conditions.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTidalEscape.lean#L60) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEscape.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Check.future` and replay its imports.

1. `lake build ThreeBody.SpatialTidalEscape`
2. `lake env leanchecker --fresh ThreeBody.SpatialTidalEscape`

</details>

## [Permanent escape from Burrau’s triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Burrau.md)

The argument bounds both how fast mass 3 escapes and how often the other two return near the limiting ellipse. Keep the early calculation with an external trajectory estimate separate from the fully checked 3,896-step proof.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauTiming.lean#L16) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#the-escape-speed-and-two-unit-windows) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditBurrau.md)

## [How much can the starting triangle change?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Early.md)

Vary all 18 initial coordinates by at most 2⁻⁵⁵ each. The argument for this wider range uses an enclosure computed outside Lean. The self-contained kernel calculation covers 2⁻¹²⁰⁰.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialBurrauEarlyFamily.lean#L24) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/burrau/spatial/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEarly.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `signed_family` and replay its imports.

1. `lake build ThreeBody.SpatialBurrauEarlyFamily`
2. `lake env leanchecker --fresh ThreeBody.SpatialBurrauEarlyFamily`

</details>

## [Where the two heavier bodies go](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ellipse.md)

An orbit can stay close to an ellipse while covering only one small section. For the Burrau pair the proof also shows that every part is approached repeatedly.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauTiming.lean#L16) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#the-escape-speed-and-two-unit-windows) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEllipse.md)

## [Which point on the orbit?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kepler.md)

For linear escape and a pair confined between two positive distances, one fixed ellipse and one fixed clock suffice at late times. Position and velocity errors each have a bound proportional to 1/t². The bound falls by four when time doubles.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialKeplerRecognition.lean#L47)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `quantified` and replay its imports.

1. `lake build ThreeBody.SpatialKeplerRecognition`
2. `lake env leanchecker --fresh ThreeBody.SpatialKeplerRecognition`

</details>

## [Why a steady escape can have three changing speeds](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Speeds.md)

A velocity relative to a pair’s center can settle while speeds relative to each body keep changing. All three speeds sweep the entire interval from 4 to 19 in every sufficiently late Burrau period.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Orbits.lean#L47) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Speeds.md#reproduction) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpeeds.md)

## [How a body that escapes forever can keep getting closer](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversals.md)

The surviving pair rotates. That motion briefly closes the distance to a departing body again and again. Both certified triangles exhibit this reversal arbitrarily late.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Orbits.lean#L68) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversals.md#reproduction) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReversals.md)

## [How rapidly do the escape velocity and pair energy settle?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PairEnergy.md)

The escaping body pulls almost equally on its two partners. Accounting for this cancellation gives a bound proportional to 1/t³ on the late energy error in the six-test escape regime. Doubling the time divides the bound by eight.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialKeplerResult.lean#L30)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `limits` and replay its imports.

1. `lake build ThreeBody.SpatialKeplerResult`
2. `lake env leanchecker --fresh ThreeBody.SpatialKeplerResult`

</details>

[Two date-by-date forecasts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md) · [How the numerical checks differ](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Checks.md)
