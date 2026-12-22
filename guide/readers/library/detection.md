<a name="what-can-you-certify-at-one-snapshot"></a>

# Recognition of escape and recurrence

[Index](../INDEX.md) · [Results](../ESCAPE.md) · [Verification](../../CHECKING.md)

Three regimes require different tests. The bounded inner pair may have positive limiting clearance, may approach arbitrarily closely without contact, or may collide repeatedly. A failed sufficient test at one time leaves the outcome undecided.

<a name="when-will-permanent-escape-become-recognizable"></a>

## [Eventual recognition of escape with clearance](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Detection.md)

When the third body recedes at least linearly and the pair distance stays between two positive constants, all sufficiently late integer observations pass six comparisons.

[`integer_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRecognition.lean#L49) · [`ThreeBody.SpaceFlyoutRecognition`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-a-program-recognize-permanent-escape-from-the-launch-alone"></a>

## [Semidecision for rational launches](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Detector.md)

At rational input, the search eventually certifies escape of a specified body with a bounded pair and positive late clearance whenever that outcome occurs. Otherwise it need not terminate.

[`escape_search`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRational.lean#L86) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditDetector.md) · [`ThreeBody.SpaceFlyoutRational`](../../CHECKING.md#checking-one-main-theorem)

<a name="the-escaping-body-can-start-in-the-closest-pair"></a>

## [An escaping member of the initially closest pair](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Work.md)

In a unit-mass example an escaping body initially lies only 3/4 from its neighbour. A bound including both attractions controls the other two bodies’ separation.

[`release`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEscapeWindows.lean#L61) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditWork.md) · [`ThreeBody.SpatialEscapeWindows`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-one-body-escape-while-the-other-two-keep-colliding"></a>

## [The bounded-pair test at arbitrary energy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Bounded.md)

Five comparisons recognize at least linear escape with bounded inner distance without requiring positive late clearance. The energy can be positive, negative or zero.

[`bounded_search`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutPartition.lean#L119) · [`ThreeBody.SpaceFlyoutPartition`](../../CHECKING.md#checking-one-main-theorem)

<a name="escape-when-the-other-two-bodies-can-collide"></a>

## [The negative-energy case](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ejection.md)

At negative energy the escape test still applies when binary velocities become singular. A collinear example has repeated inner collisions and an escaping spectator.

[`contrast`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutHitReports.lean#L65) · [`ThreeBody.SpaceFlyoutHitReports`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-orbit-is-left-when-one-body-escapes"></a>

## [A limiting rectilinear orbit](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Radial.md)

With linear escape and bounded inner distance, a degenerate limiting ellipse is possible. The corresponding periodic collision motion has a unique phase.

[`classification`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutRadialBranch.lean#L53) · [`ThreeBody.SpaceFlyoutRadialBranch`](../../CHECKING.md#checking-one-main-theorem)

<a name="a-periodic-orbit-even-when-the-escaper-slows-to-zero"></a>

## [Escape with vanishing speed](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SlowPair.md)

In the slower escape regime a fixed periodic motion approximates relative position with vanishing error, even through binary contacts.

[`parabolic_elliptic`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSlowPair.md) · [`ThreeBody.SpaceFlyoutCoulombOrbitPrediction`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-escaping-systems-keep-colliding"></a>

## [A criterion for recurrence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recurrence.md)

Conditional on escape with a bounded pair, infinitely many future collisions require an exact symmetry. Perturbations can break the symmetry even at fixed integrals.

[`initial`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRecurrence.md) · [`ThreeBody.SpaceFlyoutCoulombInitial`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-do-repeated-collisions-tell-us-about-escape"></a>

## [Escape forced by late contacts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LateReturns.md)

For nonnegative energy, collisions of a fixed pair at arbitrarily late times force both distances to the third body to grow at least linearly.

[`escape`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombEscapeFromHits.lean#L60) · [`ThreeBody.SpaceFlyoutCoulombEscapeFromHits`](../../CHECKING.md#checking-one-main-theorem)

<a name="why-repeated-collisions-force-symmetry"></a>

## [Symmetry and late torque](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRange.md)

The torque expansion separates recurring collisions, arbitrarily close approaches without late contacts and positive late clearance. Under the escape assumptions the launch symmetry test characterizes recurrence.

[`initial`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) · [`ThreeBody.SpaceFlyoutCoulombInitial`](../../CHECKING.md#checking-one-main-theorem)
