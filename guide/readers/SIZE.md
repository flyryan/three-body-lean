# Could you recover three paths from a single graph?

[Start here](../START-HERE.md) · [Illustrated paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inertia.pdf) · [Check the proofs](../CHECKING.md#reading-a-collision)

Imagine a camera that shows no individual bodies. It reports just **how spread out the masses are**. For each body, square its distance from the center of mass and multiply by its mass. Add the three answers. This is the moment of inertia, *I*.

Suppose two bodies meet at a known time τ, with the third still separate. A graph of *I* dips or bends near the meeting. Does the detailed shape of that bend identify the motion?

**Yes, given the masses and gravity.** The answer covers the whole lifetime of the motion, including the paths before the meeting. It uses Newtonian point masses in space and [one continuation through a binary collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md). Triple collision ends the motion.

## How to read the bend

Slow down the clock near the collision. If the new time is *u*, the old time is τ + *u*³. Moving from *u* = 0.1 to *u* = 0.01 brings you a thousand times closer to the meeting in physical time. The transformed graph has an ordinary convergent power series.

```math
I(\tau + u^3) = J_0 + J_1 u + J_2 u^2 + \cdots
```

**Through order 20** means the exact coefficients from J₀ through J₂₀. Twenty-one photographs would be a different experiment. All candidates are compared at the same time. The graph cannot detect a change of origin, uniform drift, rotation, reflection or a consistent exchange of equal masses. Those freedoms apply once to the entire motion.

* **If you know the total energy in the center-of-mass frame**, [order 16 always works](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFourthUniversal.lean#L51). For every positive mass list and every real energy, two motions can agree through 15. In a special approach direction the early coefficients lose the distinction between two possible directions of the colliding pair. [See the two kinds of ambiguity](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md).
* **If you do not know the energy**, [order 20 always works](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61). One mass list admits two motions agreeing through 19. Lower orders give a quadratic equation for the energy. The two roots must pass further angle and mass tests to stay tied. [Lean covers the last region by 291 boxes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownBoxes.lean#L304) and excludes every point, boundaries included. [Read the proof](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md#why-the-last-tie-has-to-break).

The **order** says how far out you must be able to read. It does not count how many readings you have to supply. For instance, with masses and gravity known, [you can skip J₁₉](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L44) if you have everything through J₁₈ and also J₂₀. No result here estimates J₂₀ from a noisy photograph of a graph.

## How far do you have to read for your masses?

For 3, 4 and 5 the answer is 16. For 7,000, 41 and 59 it is 18. These are guarantees **if** two bodies collide. The [3–4–5 release from rest](ESCAPE.md) never does.

Compare the heaviest mass to the sum of the other two. Order 16 always suffices strictly below a threshold D. At D exactly one split of the lighter pair requires 18. D is about 11.70129, so a rounded decimal cannot settle equality. The threshold and the smaller share solve polynomial equations of degrees 401 and 802 respectively. A proof using the permutations of the roots rules out formulas built from rational numbers, arithmetic and radicals for either one.

[Mass calculator](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MassTest.md#try-the-calculator) · [All four orders](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) · [The threshold](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalMass.md) · [Why radicals fail](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/CriticalAlgebra.md) · [Exact result](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCriticalThreshold.lean#L58)

## Which details can you skip?

These are three different goals.

**Shorten the list.** With known masses and gravity and a binary collision at the given date, ask for orders 0, 3, 6, 8, 10 and 16. The choices of pair, energy and directions leave [at most 24 motions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixNumbers.md). [All 24 can occur together](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTwoDozenSharp.lean#L74) for any three distinct masses. For this finite list one sufficiently accurate size reading close enough to the collision singles out the motion. The [allowed error](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSampleFive.lean#L68) depends on the record.

**Test time reversal.** Play the film backward from the collision. If and only if J₃, J₁₃ and J₁₅ all vanish, the two films agree after one allowed change of frame and labels. These odd coefficients detect the possible failures of mirror symmetry in time. Two queries can miss one, even chosen adaptively. [Test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimeMirrorCheck.lean#L54) · [Why three are necessary without further data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ThreeNumbers.md)

**Allow unknown masses and gravity.** Orders 0, 3, 4, 6, 8, 10, 12, 14 and 16 reduce the possibilities to at most 480. The equations bound the energy and angular momentum choices first. Eight requests can leave a continuum, even if later questions depend on earlier replies. Using **every** coefficient through 16 lowers the bound to 120. Neither bound is known here to be optimal. Comparisons now also allow a compensating change of scale. Agreement of the entire size graph and identification of all three paths are separate questions.

[Nine queries](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NineNumbers.md) · [Lower bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSimilarityLeast.lean#L90) · [120 bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTurningOrbits.lean#L87) · [What one extra reading gives](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FiniteOrbits.md)

## What if the bodies start apart?

If you can track all three labelled side lengths, you have more information. With fixed masses and gravity, each length and its first five ordinary time derivatives determine [all three distance histories](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSideFive.lean#L37). The proof recovers the missing motion from derivatives of the force. With an equilateral start there can be two [motions tied through order four](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideRecord.md#why-four-can-fail).

At rest a different measurement can **weigh the bodies**. Measure the three lengths and their three initial accelerations. Newton's equations become a linear system for the three masses times the gravitational constant. It is invertible for a genuine triangle with at least two different lengths. An equilateral triangle loses that distinction. [Solver](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixReadings.md) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeighSix.lean#L68)
