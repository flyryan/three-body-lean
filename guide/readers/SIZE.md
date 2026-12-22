<a name="could-you-recover-three-paths-from-a-single-graph"></a>

# Reconstructing the motion from its moment of inertia

[Overview](../START-HERE.md) · [Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Verification](../CHECKING.md#reading-a-collision)

Let $`I(t)=\sum_{i=1}^3 m_i\|q_i(t)-q_{\mathrm{cm}}(t)\|^2`$ be the moment of inertia about the centre of mass. At a binary collision the local expansion of this scalar function determines the entire spatial motion when the masses and gravity are known.

Take positive masses and $`G>0`$. Compare maximal motions at the **same** collision date $`\tau`$, with the third body separate. The colliding pair need not be specified.

Use the [specified continuation at every binary collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md). Triple collision ends the motion. The conclusion includes equality of maximal lifetimes and agreement both before and after the collision, up to one orthogonal transformation, translation, uniform drift and permutation of equal masses.

<a name="how-to-read-the-bend"></a>

## Sharp orders at a collision

In the real parameter $`u=\sqrt[3]{t-\tau}`$ the series converges.

```math
I(\tau + u^3) = J_0 + J_1 u + J_2 u^2 + \cdots
```

Order $`n`$ denotes the exact coefficients $`J_0,\ldots,J_n`$. The following bounds are uniform over all positive mass triples.

* **Energy given.** [Order 16 suffices](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFourthUniversal.lean#L51). For every mass triple and every real internal energy, distinct motions can agree through order 15. The early coefficients can lose information about the direction of the approaching pair. [Sharpness and the exceptional angles](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md).
* **Energy unknown.** [Order 20 suffices](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61). For some masses two motions agree through order 19. A quadratic equation leaves two candidate energies. To exclude a tie, angle and mass constraints reduce the problem to a region covered by [291 closed boxes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownBoxes.lean#L304). [Proof of the exclusion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md#why-the-last-tie-has-to-break).

Order and number of measurements differ. With the masses and gravity fixed one can [omit J₁₉](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L44) if all coefficients through 18 and $`J_{20}`$ are available. Estimating a coefficient of this order from noisy samples is a separate problem.

<a name="how-far-do-you-have-to-read-for-your-masses"></a>

## Dependence on the mass ratios

The least sufficient order is 16 for masses 3, 4, 5 and 18 for masses 7000, 41, 59. These are implications conditional on a binary collision. The [3–4–5 release from rest](ESCAPE.md) has no future collision.

Let $`q`$ be the largest mass divided by the sum of the other two. Below a sharp threshold $`D\approx11.70129`$, order 16 always suffices. At $`D`$ exactly one split of the lighter masses up to exchange requires 18. The threshold and the smaller mass fraction within that pair have algebraic degrees 401 and 802, respectively. Neither is expressible by radicals over the rationals.

[Mass calculator](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassTest.md#try-the-calculator) · [All four orders](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) · [The threshold](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalMass.md) · [Why radicals fail](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalAlgebra.md) · [Exact result](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCriticalThreshold.lean#L58)

<a name="which-details-can-you-skip"></a>

## Sparse coefficients

Determining finitely many candidates, detecting reversibility and recovering the orbit impose different requirements.

**Known masses and gravity.** Orders 0, 3, 6, 8, 10 and 16 leave [at most 24 orbits](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixNumbers.md). This is [sharp for every triple of distinct masses](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTwoDozenSharp.lean#L74). One more measurement of inertia distinguishes these candidates. For a positive collision date $`\tau`$ and sufficiently small $`0<|t-\tau|`$, the [allowable absolute error](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSampleFive.lean#L68) can be taken to be $`c|t-\tau|^{n/3}`$. The constant $`c>0`$ and the time window may depend on the record. The sharp exponent for a given mass list is one of $`13/3,5,6,19/3,20/3`$.

**Time reversal.** The whole motion agrees with its reverse about $`\tau`$, up to the same equivalences, exactly when $`J_3=J_{13}=J_{15}=0`$. Without further data two coefficient queries can fail even if chosen adaptively. [Criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimeMirrorCheck.lean#L54) · [Minimality](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeNumbers.md)

**Unknown masses and gravity.** Orders 0, 3, 4, 6, 8, 10, 12, 14 and 16 leave at most 480 orbits. Eight adaptive requests can leave a continuum. Using every coefficient through 16 reduces the bound to 120. Sharpness of these two upper bounds remains open. Allow matching of labels and the compensating change of mass and length scales. In this setting equality of entire inertia records and equality of the underlying motions are distinct questions.

[Nine queries](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NineNumbers.md) · [Lower bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSimilarityLeast.lean#L90) · [120 bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTurningOrbits.lean#L87) · [What one extra reading gives](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteOrbits.md)

<a name="what-if-the-bodies-start-apart"></a>

## Labelled distances at an ordinary instant

For fixed masses and gravity, the three lengths and their first five time derivatives determine [all three distance histories](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSideFive.lean#L37). The missing antisymmetric position–velocity product enters the third derivatives unless the triangle is equilateral. Unequal length rates then suffice at fourth order. [Agreement through fourth order can still fail at fifth](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideRecord.md#why-four-can-fail) for an equilateral launch with equal rates.

At a release from rest the three lengths and their second derivatives determine the three products $`Gm_i`$ for every noncollinear, nonequilateral triangle. The acceleration equations form a nonsingular linear system. [Solver](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixReadings.md) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeighSix.lean#L68)
