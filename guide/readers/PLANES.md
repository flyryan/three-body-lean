<a name="can-a-plane-turn-without-a-symmetry"></a>

# Constant inclination and motion in a variable plane

[Overview](../START-HERE.md) · [Verification](../CHECKING.md#moving-planes) · [Polynomial identities](IDENTITIES.md)

For three bodies, a constant angle with the invariable plane forces either a fixed plane or a symmetry. For four or more bodies, a variable plane alone is the hypothesis of Wintner’s problem. The results here for that problem require additional escape assumptions.

Assume positive masses and gravity and ordinary collision-free Newtonian motion in three-dimensional space on a connected open interval. Work in the centre-of-mass frame.

<a name="three-bodies-and-a-fixed-tilt"></a>

## Three bodies

Let $`L`$ be the conserved angular momentum about the centre of mass and $`N`$ the cross product of two edges. Assume both are nonzero at some instant. If $`\arccos(|L\cdot N|/(\|L\|\,\|N\|))`$ is constant wherever defined, it takes one of two values.

* **0°.** All positions and velocities lie in the fixed plane perpendicular to $`L`$.
* **90°.** The plane contains $`L`$. Two equal masses remain equidistant from the third. Either reflection across $`L^\perp`$ or a half-turn about $`L`$ exchanges them, including their velocities, throughout the interval.

For example, take masses 1, 1 and 2 at (1,1,0), (−1,1,0) and (0,−1,0). The first two velocities are (0,0,1) and the last is (0,0,−1). Then $`L=(4,0,0)`$, and reflection across the plane x = 0 exchanges the equal masses.

At intermediate inclination the in-plane and normal components of angular momentum would have fixed nonzero lengths. In a moving orthonormal frame this constrains the shape ratio, the scale and the rotation in mass coordinates. The resulting differential field has a place where a normalized edge vanishes. Comparing orders in the equations excludes every possible leading balance. This zero at a valuation is auxiliary. The physical edges remain nonzero.

A right angle at one instant does not suffice. The single-state criterion uses the velocities. A syzygy makes the inclination undefined at that instant, but the fixed symmetry continues across it. If angular momentum vanishes there is no distinguished invariable plane. If the three bodies stay collinear the inclination is nowhere defined.

[Inclination paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Inclination.pdf) · [Actual angle](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/Tilt/Angle.lean#L46) · [One-instant test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/Tilt/Test.lean#L19) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/README.md#check-the-proof)

<a name="what-changes-with-four-or-more-bodies"></a>

## Four or more bodies

[Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3) asks whether a variable plane requires symmetry. From here on suppose that the interval contains a future ray and that the bodies are coplanar at every sufficiently late instant. A **turn** means that no fixed plane through the origin contains the centred positions throughout the interval.

Write $`V_i=\lim_{t\to\infty}q_i(t)/t`$ when these limits exist. Collinearity of the $`V_i`$ need not imply collinearity of the positions.

<a name="different-dots-with-a-noncentral-shape"></a>

### Distinct noncentral limiting velocities

Suppose the limits are pairwise distinct. Their configuration is noncentral if the Newtonian accelerations computed at the points $`V_i`$ are not all a common scalar multiple of the corresponding centred vectors.

In this case a turn forces a repeated mass. A fixed reflection, half-turn or central inversion permutes equal masses throughout the motion. After the leading linear and logarithmic terms are removed, coplanarity forces the constant position offsets to respect the symmetry too.

Conversely, every mass list with a repeated entry admits a turning example in this class. Two equal masses have opposite limiting velocities off an axis and the other limits lie on the axis. Opposite transverse offsets give the turn. The construction gives a future solution and imposes no past completeness.

[Wintner paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Wintner.pdf) · [Necessity](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/Bank/Answer.lean#L79) · [Existence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/Bank/Answer.lean#L98) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/README.md#check-the-proof)

<a name="four-bodies-three-dots-forming-a-triangle"></a>

### Four bodies with three noncollinear velocity limits

Let bodies 0 and 1 have the same velocity limit. Denote the two other limits relative to that common value by $`P,Q`$. For example take $`P=(2,1)`$ and $`Q=(2,-1)`$ in the plane of the velocity triangle. If the plane turns, the separation of bodies 0 and 1 grows on the scale $`t^{2/3}`$.

A turn requires equal masses at the two single vertices. With velocity limits free to vary this suffices. The limiting direction of the binary separation determines the rotation axis or the normal to the mirror. The converse is a construction with prescribed behaviour near infinity.

[Turning Pair paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/TurningPair.pdf) · [Symmetry](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/Tern/Answer.lean#L34) · [Converse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/arrival/ParabolicEscape/Answer.lean#L20) · [Rebuild both](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/arrival/README.md#reproduction)

With the velocity limits prescribed there is one further requirement, $`\|P\|=\|Q\|`$. Replacing $`Q`$ in the example by (2,−2) violates it. Every admissible triangle has a half-turn realisation. Reflection is possible exactly when bodies 0 and 1 have equal masses as well.

[Limiting Triangle paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/LimitingTriangle.pdf) · [Existence criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/VelocityTriangle/Required.lean#L49) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/triangles/README.md#reproduction)

The angular momentum is a nonzero multiple of $`P+Q`$ for the half-turn or of $`P-Q`$ for reflection. Every such multiple occurs in the eligible case. For a unit vector $`d`$ along the corresponding line and $`y=q_2-q_0`$, the signed angular rate is $`J/\|d\times y\|^2`$ with constant $`J\ne0`$. It never vanishes and is asymptotic to a nonzero multiple of $`t^{-2}`$.

[Turning Rate paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/TurningRate.pdf) · [Criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/Rotor/Answer.lean#L15) · [Rate law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/Rotor/Answer.lean#L49) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/paired/rotor/README.md#reproduction)

For four distinct noncentral limits or a triangle with one repeated vertex, the masses and six squared relative speeds suffice for the diagram test. The calculator reconstructs the planar geometry and tests for a mass-preserving symmetry moving a vertex. A permutation confined to the repeated vertex is insufficient. Other cases can be inconclusive.

[Velocity Diagram paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/VelocityDiagram.pdf) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/Compass/Criterion.lean#L44) · [Exact test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Wintner/diagram/README.md#run-the-test)

<a name="what-if-all-the-dots-lie-on-a-line"></a>

## Collinear limiting velocities

The [spacing criteria](SPACING.md) also cover central velocity configurations excluded by the first theorem. These results leave Wintner’s question open for general bounded motions and other patterns of repeated velocities.
