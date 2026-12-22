<a name="can-a-collision-identify-a-whole-orbit"></a>

# Inertia at a binary collision

[Index](../INDEX.md) · [Results](../SIZE.md) · [Verification](../../CHECKING.md)

At a collision time $`\tau`$ write $`I(\tau+u^3)=\sum_{k\ge0}J_k u^k`$ in signed real $`u`$. The order of a prefix is its largest index. The number of individual coefficients queried is a separate measure of information.

<a name="what-one-collision-reveals-when-we-know-the-masses"></a>

## [Known masses and gravity](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md)

The prefix through order 20 determines the orbit up to the specified symmetries. Without the energy, two orbits can agree through order 19. The bound is uniform over mass triples.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [`sharp`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-order-20-cutoff) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwenty.md) · [`ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-much-of-one-collision-is-enough"></a>

## [Known energy as well](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md)

With energy, masses and gravity supplied, the sharp uniform order is 16. Two motions can agree through order 15 at the same collision date.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [`fixed_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFourthUniversal.lean#L51) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSharpOrders.md) · [`ThreeBody.SpatialFourthUniversal`](../../CHECKING.md#checking-one-main-theorem)

<a name="six-numbers-at-a-collision"></a>

## [Six coefficients with known masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixNumbers.md)

Orders 0, 3, 6, 8, 10 and 16 leave at most 24 motions at known masses and gravity. For every triple of distinct masses this particular list can leave all 24.

[`sharp`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTwoDozenSharp.lean#L74) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSixNumbers.md) · [`ThreeBody.SpatialTwoDozenSharp`](../../CHECKING.md#checking-one-main-theorem)

<a name="nine-measurements-at-a-binary-collision"></a>

## [Nine coefficients with unknown masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NineNumbers.md)

Orders 0, 3, 4, 6, 8, 10, 12, 14 and 16 leave at most 480 orbits. Any eight adaptive coefficient queries can leave a continuum of possibilities.

[`least`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSimilarityLeast.lean#L90) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditNineNumbers.md) · [`ThreeBody.SpatialSimilarityLeast`](../../CHECKING.md#checking-one-main-theorem)

<a name="the-first-order-that-guarantees-finitely-many-orbits"></a>

## [The least order for a finite list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteOrbits.md)

The whole prefix through order 16 leaves at most 120 orbits modulo the stated equivalences with no masses or conserved quantities supplied. The precise worst-case cardinality is open here.

[`finite_orbits`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTurningOrbits.lean#L87) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFiniteOrbits.md) · [`ThreeBody.SpatialTurningOrbits`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-a-collision-hides-a-direction-of-motion"></a>

## [The exceptional order-15 records](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FreeDirection.md)

A two-candidate test distinguishes the case of at most 240 orbits from the case allowing an interval of next coefficients when the date is free. Simultaneous realization at prescribed dates is a separate condition.

[`explicit`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPrefixDichotomy.lean#L102) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFreeDirection.md) · [`ThreeBody.SpatialPrefixDichotomy`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-many-numbers-tell-us-whether-the-motion-reverses"></a>

## [Adaptive cost of testing time reversal](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeNumbers.md)

With unknown masses, two adaptive coefficient queries cannot always distinguish reversible motions from nonreversible ones. Three fixed odd coefficients suffice.

[`minimum`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSymmetryQueriesMinimum.lean#L64) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditThreeNumbers.md) · [`ThreeBody.SpatialSymmetryQueriesMinimum`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-you-tell-if-the-whole-motion-runs-the-same-way-backward"></a>

## [Reversibility about contact](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reversal.md)

There is a single change of frame and a fixed mass-preserving permutation relating the reversed and forward motions exactly when the coefficients of orders 3, 13 and 15 vanish.

[`iff_test`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimeMirrorCheck.lean#L54) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReversal.md) · [`ThreeBody.SpatialTimeMirrorCheck`](../../CHECKING.md#checking-one-main-theorem)

<a name="one-finite-comparison-at-any-time"></a>

## [Finite comparison of entire inertia records](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AllOrders.md)

At any shared binary collision a universal finite prefix decides whether the two whole inertia records agree, even for different masses. The least universal order is unknown. This assertion compares inertia records, leaving the orbit inverse as a separate question.

[`universal`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAllRowsUniform.lean#L72) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#collision-coefficients-at-any-order) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAllOrders.md) · [`ThreeBody.SpatialAllRowsUniform`](../../CHECKING.md#checking-one-main-theorem)
