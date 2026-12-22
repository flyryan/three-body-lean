<a name="what-was-the-triangle-before-the-bodies-lined-up"></a>

# First syzygies, ejection and symmetry

[Overview](../START-HERE.md) · [Verification](../CHECKING.md#falls-and-close-passes) · [Close encounters](PASSES.md)

For a labelled triangle released from rest, the first syzygy is its first collinear configuration. Some results allow coincidence at that instant. The rule for the middle label concerns three distinct positions.

<a name="can-you-predict-the-middle-bead-from-the-starting-triangle"></a>

## The first middle body

For equal masses and a scalene release, the three side lengths retain their strict order through the first syzygy. The vertex opposite the longest initial side is then the middle body.

For masses 1, 2, 3 take $`q_1=(\varepsilon,4)`$, $`q_2=(-1,0)`$ and $`q_3=(1,0)`$.

For every sufficiently small $`\varepsilon>0`$, the longest side joins 1 and 2. The predicted middle body would be 3. The actual order is **1, 2, 3**, up to reversal, with three distinct positions. The proof gives no explicit upper bound on $`\varepsilon`$.

At $`\varepsilon=0`$ the longer sides initially tie. Their accelerations favour the order opposite to that at positive $`\varepsilon`$. Two velocity inequalities exclude a second crossing before alignment. Varying the height and the labelling gives an open set of scalene counterexamples for **every** positive mass triple with at least two different entries.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [Exact rule](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61) · [Open examples](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Nudge.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstMiddle.md)

<a name="can-you-run-the-fall-backward-from-the-picture"></a>

## Inverting the first-syzygy map

Fix positive masses and gravity and a negative energy. The three **labelled distances**, with scale retained, at the first syzygy determine the entire fall from rest up to a Euclidean isometry, including the time of fall. This applies at binary collision, for example to the distance triple $`(0,5,5)`$.

For three distinct terminal positions fix the middle label and its fractional position. The attainable spans form an open interval from zero to a finite cutoff. Every positive span is attainable at a binary collision. Only the equilateral release gives triple collision.

The uniqueness proof compares two falls by evaluating each rate of contraction on the other triangle. The resulting discrepancy is nondecreasing and vanishes at both ends. The comparison extends to the limiting endpoint even with divergent impact velocities.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [Identification](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReleaseCongruence.lean#L70) · [Span cutoff](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OneCutoff.lean#L56) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BrakeMap.md)

<a name="what-changes-if-all-three-start-together"></a>

## Ejection at zero energy

For three equal masses emerging from triple collision at zero energy, every nonconstant triangular shape history reaches its first syzygy in finite time. Every prescribed labelled syzygy, specified up to scale and including the binary shapes, has exactly one preceding shape history on a chosen hemisphere.

The histories run from the equilateral pole to the boundary of the shape disk and cover its interior without intersecting away from the pole. An area estimate implies finite-time alignment. A comparison argument gives uniqueness.

This is the geometric conclusion of Hsiang and Straume’s Conjecture 50. It does not assert smooth dependence on the initial longitude or the corresponding result for unequal masses.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [Physical theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L44) · [Disk in space](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L70) · [Scope](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstAlignment.md#review-boundary)

<a name="could-a-detour-cost-less-than-straight-line-ejection"></a>

## Free-time action of an Euler ejection

Fix an ordering of three positive masses in dimension at least two. Normalise the Euler configuration to unit mass norm, and write $`U,L`$ for the radial and transverse eigenvalues of its force matrix. For $`h\ge0`$, compare the expanding homothetic orbit from triple collision to any point on that ray with all absolutely continuous paths between the same endpoints of arbitrary positive duration. Minimise $`\int (T+V+h)\,dt`$, with kinetic energy $`T`$ and positive Newtonian force function $`V`$.

The Euler orbit attains the minimum **if and only if** $`8L\le9U`$, including equality. With unit outer masses this requires middle mass at least $`55/4`$, the threshold in Moeckel’s earlier isosceles result.

On the minimising side, the difference of a scalar function at the endpoints bounds the action below, with equality on the Euler ray. Otherwise a transverse variation lowers the action even at fixed duration. Negative energy is outside the theorem.

[Reading edition](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/EulerEjections-reading.pdf) · [All nonnegative energies](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Clock.lean#L153) · [Definitions and assumptions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Euler.md#precise-statement)

<a name="does-staying-nearly-isosceles-force-exact-symmetry"></a>

## Uniform proximity to an isosceles family

For equal masses, every prescribed negative energy and every $`\varepsilon>0`$, there exist complete collision-free motions with zero angular momentum and scalene initial data whose shapes remain within $`\varepsilon`$ of a single isosceles circle on the shape sphere for all time.

In a symmetric reference orbit with unit masses and $`G=1`$ the third body crosses the midpoint at relative speed $`77/20`$. Escape in both time directions persists under small perturbations. A dimension argument avoids the binary collision data and a tail estimate controls the torque.

This gives a negative answer to Moeckel and Montgomery’s Question 3 as stated. The examples are unbounded. The question restricted to bounded motions remains open here.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/NearIsosceles.pdf) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/EscapeFamily.lean#L37) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AlmostSymmetric.md)
