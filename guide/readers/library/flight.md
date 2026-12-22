<a name="will-a-departing-body-ever-return"></a>

# Escape and the surviving binary

[Index](../INDEX.md) · [Results](../ESCAPE.md) · [Verification](../../CHECKING.md)

For each of two specified releases, a finite enclosure reaches a state where an analytic estimate controls all later times. The future angular momentum loss bound prevents the bound pair from colliding. The conclusions concern these initial data and the indicated neighbourhoods.

<a name="a-kernel-proof-of-permanent-escape-from-burraus-triangle"></a>

## [Burrau’s 3–4–5 triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md)

A kernel check of 3,896 steps reaches time 72. Mass 3 escapes, masses 4 and 5 remain bound, and every pair distance is at least 1/2500 throughout the future.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L163) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#reproduction)

<a name="escape-from-a-367785-right-triangle"></a>

## [The 36–77–85 triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md)

A 410-step check from rest reaches time 67, where two escape criteria apply. Mass 36 escapes, the other two remain bound and each distance stays at least 1/1000 for all future time.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/RightTriangle.lean#L15) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md#reproduction)

<a name="when-one-body-escapes-and-the-other-two-stay-apart"></a>

## [Sufficient conditions at one ordinary state](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md)

The outward speed and binding tests imply escape with a bound pair. If the magnitude of its angular momentum exceeds the remaining possible loss, no later inner collision occurs.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [`Check.future`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTidalEscape.lean#L60) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEscape.md) · [`ThreeBody.SpatialTidalEscape`](../../CHECKING.md#checking-one-main-theorem)

<a name="permanent-escape-from-burraus-triangle"></a>

## [A second calculation for Burrau’s triangle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Burrau.md)

The escape rate and recurrence near the limiting ellipse are bounded. This calculation takes an external trajectory enclosure as input. The 3,896-step proof above has its own kernel check.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauTiming.lean#L16) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#the-escape-speed-and-two-unit-windows) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditBurrau.md)

<a name="how-much-can-the-starting-triangle-change"></a>

## [Perturbing all 18 initial coordinates](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Early.md)

For Burrau the wider box of radius 2⁻⁵⁵ per coordinate uses an enclosure calculated outside Lean. The self-contained check covers radius 2⁻¹²⁰⁰.

[`signed_family`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialBurrauEarlyFamily.lean#L24) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/burrau/spatial/README.md) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEarly.md) · [`ThreeBody.SpatialBurrauEarlyFamily`](../../CHECKING.md#checking-one-main-theorem)

<a name="where-the-two-heavier-bodies-go"></a>

## [Coverage of the limiting ellipse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ellipse.md)

In the Burrau example the relative position of the bound pair approaches every point of the limiting ellipse repeatedly.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauTiming.lean#L16) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#the-escape-speed-and-two-unit-windows) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEllipse.md)

<a name="which-point-on-the-orbit"></a>

## [The asymptotic Kepler phase](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kepler.md)

Under linear escape and upper and strictly positive lower bounds on the pair distance, one Kepler ellipse with a fixed phase approximates both relative position and velocity with errors of order 1/t².

[`quantified`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialKeplerRecognition.lean#L47) · [`ThreeBody.SpatialKeplerRecognition`](../../CHECKING.md#checking-one-main-theorem)

<a name="why-a-steady-escape-can-have-three-changing-speeds"></a>

## [Instantaneous relative speeds](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Speeds.md)

The velocity relative to the binary centre converges. For Burrau each of the three pairwise speed norms nevertheless takes every value in [4,19] during every sufficiently late interval of one limiting period.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Orbits.lean#L47) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Speeds.md#reproduction) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSpeeds.md)

<a name="how-a-body-that-escapes-forever-can-keep-getting-closer"></a>

## [Reversals of distance rate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversals.md)

In both certified triangles, the motion of each member of the binary gives arbitrarily late decreases in its distance to the escaping body.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Orbits.lean#L68) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversals.md#reproduction) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReversals.md)

<a name="how-rapidly-do-the-escape-velocity-and-pair-energy-settle"></a>

## [Decay of the pair energy error](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PairEnergy.md)

The leading common contribution to the two accelerations cancels. Under the six escape tests the late error in the pair energy is of order 1/t³.

[`limits`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialKeplerResult.lean#L30) · [`ThreeBody.SpatialKeplerResult`](../../CHECKING.md#checking-one-main-theorem)

[Two date-by-date forecasts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md) · [How the numerical checks differ](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Checks.md)
