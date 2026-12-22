<a name="can-two-different-systems-look-the-same"></a>

# Indistinguishable collision records

[Index](../INDEX.md) · [Results](../SIZE.md) · [Verification](../../CHECKING.md)

For a binary collision at τ the coefficients are those of the inertia at τ + u³. The comparison is among actual motions. Existence of two motions with identical coefficients through a given order gives a lower bound for reconstruction.

<a name="which-collision-records-are-physically-possible"></a>

## [Realizability of local data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CollisionData.md)

Two mass triples can yield identical coefficients through order 19 at the same energy and angular momentum. The next coefficient separates the two constructed motions.

[`nineteen`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialLiftCount.lean#L81) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCollisionData.md) · [`ThreeBody.SpatialLiftCount`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-two-different-orbits-leave-the-same-collision-record"></a>

## [Two candidates at order 16](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/TwoOrbits.md)

Given the energy and the magnitude of angular momentum, but no masses, the prefix through order 16 leaves at most two orbits up to the specified equivalences. Both can occur.

[`two`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialDoubleTwoOrbits.lean#L75) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwoOrbits.md) · [`ThreeBody.SpatialDoubleTwoOrbits`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-many-motions-can-look-the-same-at-a-collision"></a>

## [Five candidates at order 17](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MoreOrbits.md)

With neither integral supplied, five different mass choices can agree through order 17 at a common date and with the same colliding labels. Exact equations certify the examples.

[`five_records`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#five-motions-and-a-pair-with-fixed-masses) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMoreOrbits.md) · [`ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-many-size-readings-are-enough"></a>

## [Finite candidates and bounded errors](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeChoices.md)

For a sufficiently short interval and a known error bound, the midpoint alone or the two endpoints suffice for the same decisions as continuous observation. A single set of dates serving every precision can require all three.

[`optimal`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWindowSharpBudget.lean#L139) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#three-alternatives-at-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeChoices.md) · [`ThreeBody.SpatialWindowSharpBudget`](../../CHECKING.md#checking-one-main-theorem)

<a name="two-different-mass-triples-agree-through-order-23"></a>

## [Agreement through order 23](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongMatch.md)

A colliding pair with mass ratio above 100,000 and a nearly equal-mass pair can agree through order 23. Order 24 separates the two candidates in the certified examples.

[`twenty_three`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L50) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#two-orbits-through-order-23) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLongMatch.md) · [`ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact`](../../CHECKING.md#checking-one-main-theorem)

<a name="the-sign-of-the-energy-can-stay-hidden-through-order-25"></a>

## [Opposite energies at order 25](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/HiddenEnergy.md)

At unknown masses, motions with opposite energy signs can have the same prefix through order 25 even when gravity, contact date and colliding labels are supplied.

[`opposite_energy`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeExact.lean#L65) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#opposite-energy-signs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditHiddenEnergy.md) · [`ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeExact`](../../CHECKING.md#checking-one-main-theorem)

<a name="one-collision-at-any-angle"></a>

## [No angular restriction with given masses and energy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AnyContact.md)

With masses, gravity and energy known, order 16 determines the orbit even for a perpendicular approach. The colliding pair need not be specified.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [`sixteen_orbit`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialEverySixteen.lean#L43) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAnyContact.md) · [`ThreeBody.SpatialEverySixteen`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-does-one-more-derivative-separate-two-orbits"></a>

## [The angular criterion at order 17](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AngleTest.md)

Let θ be the angle between the inner and outer Jacobi vectors, using the limiting direction at contact. With energy and angular momentum magnitude given, order 17 splits a tie at order 16 exactly when the physical time derivative of cos² θ is nonzero at contact.

[`separates`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSweepTest.lean#L62) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAngleTest.md) · [`ThreeBody.SpatialSweepTest`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-many-derivatives-are-necessary"></a>

## [Sharpness for a varying angle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpAngles.md)

Under this nonvanishing condition and with both integrals known, the sharp order is 17. Requiring the squared cosine to be at least one third reduces the sharp order to 15.

[`sharp`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSplitSharp.lean#L51) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSharpAngles.md) · [`ThreeBody.SpatialSplitSharp`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-one-collision-reveals-about-three-unequal-masses"></a>

## [A single axial contact](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AxialContact.md)

With the spectator on the limiting collision line, seven quantities can leave an ambiguity for unequal partners. An eighth resolves it under the stated mass and motion conditions.

[`alone`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAxialEvent.lean#L57) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxialContact.md) · [`ThreeBody.SpatialAxialEvent`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-much-can-one-collision-tell-us"></a>

## [The axial mass threshold](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AxialThreshold.md)

For the axial test the ratio of pair mass to spectator mass has a sharp upper cutoff for the guarantee over every split. The guarantee holds at 6.719. Some splits fail at 6.72.

[`universal_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAliasThreshold.lean#L55) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAxialThreshold.md) · [`ThreeBody.SpatialAliasThreshold`](../../CHECKING.md#checking-one-main-theorem)
