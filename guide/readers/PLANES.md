# Can a plane turn without a symmetry?

[Start here](../START-HERE.md) · [Check these proofs](../CHECKING.md#moving-planes) · [When is a polynomial rule preserved?](IDENTITIES.md)

Hold three pencils together as a triangle. You can tilt it at 45° and spin it without changing that tilt. Can three freely moving masses do the same under their own gravity?

All results on this page use ordinary Newtonian motion in three dimensions, with positive masses and gravity. They concern connected open intervals without collisions. Subtract the common motion of the center of mass.

## Three bodies and a fixed tilt

Use the angular momentum vector as the vertical axis. Use the smaller angle between the triangle’s plane and the horizontal plane, from 0° to 90°. Suppose that axis is nonzero and the bodies form a triangle at least once. **Only two angles can persist.**

* **0°.** The whole motion stays in the horizontal plane.
* **90°.** The plane contains the vertical axis. Two equal masses stay equally far from the third. Either reflection across the horizontal plane or a half-turn about the vertical axis swaps the two bodies and their velocities throughout the motion.

For example, put masses 1, 1 and 2 at (1,1,0), (−1,1,0) and (0,−1,0). Give the first two velocity (0,0,1) and the third (0,0,−1). Reflection across x = 0 swaps the first two. Here the angular momentum points along x, so the triangle starts at 90° and keeps that angle.

At an intermediate tilt both the in-plane and normal parts of angular momentum would have fixed nonzero lengths. In a moving frame this forces relations among the side lengths and their rates. Comparing the possible orders of vanishing of a normalized side in the resulting algebraic equations rules them all out. That algebraic zero is an auxiliary test. No physical collision occurs in the argument.

A photograph at 90° alone is insufficient. The one-instant test needs velocities too. At a temporary lineup the angle is undefined. In the 90° case the same symmetry persists across it. At zero angular momentum there is no preferred axis.

[Inclination paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inclination.pdf) · [Actual angle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/Tilt/Angle.lean#L46) · [One-instant test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/Tilt/Test.lean#L19) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/README.md#check-the-proof)

## What changes with four or more bodies?

[Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3) asks whether motion in a turning plane requires symmetry. The results below assume the motion continues indefinitely into the future. At every sufficiently late time the bodies lie in some plane. No fixed plane contains all their centered positions throughout the interval.

Draw a dot for each limit of **position divided by time**. This is a picture of escape velocities. The dots can be on a line even while the bodies themselves form a triangle or a quadrilateral.

### Different dots, with a noncentral shape

Suppose all dots are distinct. Imagine placing the masses at those dots and computing gravity. If the centered accelerations cannot all be obtained by multiplying the centered dot positions by one common number, the diagram is *noncentral*.

In this case a turning plane forces a repeated mass. One reflection, half-turn or inversion swaps equal masses throughout the motion. The proof goes beyond the dots. It checks the constant offsets left over after removing linear escape and a logarithmic correction. Coplanarity forces the offsets to respect the symmetry too.

Conversely, any mass list with a repeated entry admits some example in this class. Give two equal bodies opposite limiting velocities off an axis and put the remaining velocity dots on that axis. Opposite offsets in a third direction allow the plane to turn. The construction yields a future motion. It leaves the distant past unspecified.

[Wintner paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Wintner.pdf) · [Necessity](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/Bank/Answer.lean#L79) · [Existence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/Bank/Answer.lean#L98) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/README.md#check-the-proof)

### Four bodies, three dots forming a triangle

Put two bodies at the dot (0,0), one at (2,1) and one at (2,−1) in the velocity picture. The shared dot does **not** imply a collision. In this case the separation of its two bodies grows on the scale of time to the power 2/3.

**Which masses have to agree?** The two single dots need equal masses. If the diagram is free to vary, this is enough. The direction joining the two bodies at the shared dot becomes an axis of symmetry. The proof extracts its fixed direction from the long-term motion. A separate construction solves for a motion with the required behavior at large times.

[Turning Pair paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/TurningPair.pdf) · [Symmetry](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/Tern/Answer.lean#L34) · [Converse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/arrival/ParabolicEscape/Answer.lean#L20) · [Rebuild both](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/arrival/README.md#reproduction)

**What if all velocities are prescribed?** The two distances from the shared dot to the single dots must also agree. They do in this example. Moving (2,−1) to (2,−2) breaks the equality. A half-turn realizes every permitted triangle. Reflection is possible exactly when the two bodies at the shared dot have equal masses too.

[Limiting Triangle paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/LimitingTriangle.pdf) · [Existence criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/VelocityTriangle/Required.lean#L49) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/README.md#reproduction)

**How fast does it turn?** In the original example the single velocities add along the x-axis and differ along y. Nonzero angular momentum along x permits the half-turn. Along y it requires the reflection. Conservation of angular momentum relates the turning rate to an expanding squared length. At late times doubling the time approximately quarters the angular speed. The rate never reaches zero at finite time on the interval.

[Turning Rate paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/TurningRate.pdf) · [Criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/Rotor/Answer.lean#L15) · [Rate law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/Rotor/Answer.lean#L49) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/README.md#reproduction)

**Can I use just the masses and the six squared relative speeds?** For four distinct noncentral dots or a triangle with one shared dot, check whether they admit a planar drawing and a mass-preserving symmetry that actually moves a dot. Swapping two labels on a shared dot does not count. The exact calculator reconstructs the geometry from distances. Other cases can be inconclusive.

[Velocity Diagram paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/VelocityDiagram.pdf) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/Compass/Criterion.lean#L44) · [Run the test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/README.md#run-the-test)

## What if all the dots lie on a line?

[Follow the spacing examples](SPACING.md). They cover important central configurations that the first test leaves out. None of these results settles the full Wintner problem for arbitrary bounded motions or every possible grouping of equal velocities.
