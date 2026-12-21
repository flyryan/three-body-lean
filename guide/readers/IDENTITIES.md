# Can one orbit tell us which equations are universal?

[Start here](../START-HERE.md) · [Which plane?](PLANES.md) · [Run the checks](../CHECKING.md#algebraic-conditions)

Imagine a three-body motion filmed perfectly for one second. Each frame tells you the positions and velocities. Suppose a polynomial in these numbers is exactly zero at **every instant**. Would it still be zero if you reran the experiment with different starting points?

The answer depends on which reruns you allow. Keep the masses and gravity positive and fixed, remove the motion of the center of mass, and work on open intervals without collisions. A **level** here means all such states with one given energy and one given angular momentum vector, including its direction. A family is preserved if, whenever a state belongs to it, the whole collision-free arc through that state belongs to it.

## When does one film suffice?

**For the full spatial level, a suitable film exists exactly when angular momentum is nonzero.** At zero angular momentum each motion stays in a plane. For instance, the height of body 1 might vanish forever on your recording. Rotate the whole experiment. The same height may now be nonzero at the same energy and still with zero angular momentum.

Fix a plane in advance and compare only positions and velocities in that plane. Now a suitable orbit exists at every energy, even when angular momentum vanishes. A nonzero angular momentum must be perpendicular to that plane.

The proof treats a proposed list of measurements as columns of a matrix. Successive time derivatives give the rows. For N linearly independent polynomial measurements, a suitably chosen launch separates them using rows 0 through N−1. The argument rules out extra conserved ratios that could keep the matrix singular. Combining the tests gives launches that work in every degree. The number of rows still depends on the list.

“Typical” has a specific meaning here. The exceptional set has measure zero in the paper’s eight spatial or six planar reading coordinates. For readings outside this set, the guarantee applies to every reconstruction that forms a triangle and for which the distance between bodies 2 and 3 is changing at launch. The theorem gives no claim that an orbit visits every neighborhood or that a finite noisy film proves an identity.

[Ordinary paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/paper/Ordinary.pdf) · [Spatial equivalence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/LevelCriterionFinal.lean#L10) · [Prescribed plane](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/PlanarAllFinal.lean#L34) · [Derivative counts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/LevelListFinal.lean#L40) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/Verification.md#rebuild-and-replay)

## What if the clock is in the picture?

A car moving one meter per second from zero satisfies the equation “distance equals time.” Its positions alone obey no such rule. Could a clock similarly reveal a hidden identity in these gravitational motions?

**One time.** The very same successful orbits still work. The polynomial may include time, yet its identity must hold for every allowed state and every real time chosen independently. A new identity would produce a ratio of state polynomials that advances at unit rate. Comparing with a limiting periodic pair would force a nonzero change over a closed cycle, which that ratio cannot have.

[Observation Time paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/ObservationTime.pdf) · [Same arc](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/lean/proof/PoleTimePhysical.lean#L12) · [Prescribed plane](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/lean/proof/PoleFlatFinal.lean#L37) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/README.md#reproduction)

**Several times.** Try three equally spaced observations at s−t, s and s+t. Fix s and the middle frame never changes. Its first coordinate alone can give an accidental equation. Let both s and t vary and that obstruction disappears.

For dates of the form s + bᵢt, the answer is exact.

* With s fixed, the rates bᵢ must be distinct and nonzero. A suitable launch can handle a prescribed countable collection of such finite lists.
* With both variables free, distinct rates suffice. Zero is allowed. Every arc that works for one state works for every such finite list.

The same spatial and planar qualifications apply. In the proof a limiting Kepler pair can have an arbitrarily short period. One revolution shifts two time arguments together, restricting which rational expressions can stay unchanged. This is a theorem about identities over varying dates. It gives no statistical independence of three snapshots.

[Several Dates paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/SeveralDates.pdf) · [Fixed origin](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/lean/proof/FastCatalogFinal.lean#L32) · [Moving origin](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/lean/proof/FastOriginFinal.lean#L15) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/README.md#reproduction)

## Which smaller families can keep an extra equation?

This is a different question. Instead of choosing a particularly informative motion, look for *every* starting state that obeys a proposed rule and ask whether the motion preserves the rule.

**Before fixing a level**, energy equal to zero is a familiar example. In the phase description with distances, a preserved irreducible family with one independent constraint must be a component of a relation in energy and angular momentum. The proof uses how the Newton equations differentiate a defining relation. The converse needs the equations to recover the actual set among regular real states.

[Centered paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Centered.pdf) · [Necessity and converse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/PhysicalResult.lean#L51-L73) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

**On the eight-dimensional level**, a proper algebraic family preserved by the motion has dimension at most six for nonzero angular momentum, seven for zero. Both limits occur at every energy. The proof separates constraints on positions from those on velocities. Counting equations on the page would be misleading. Over the reals, x² + y² = 0 forces both x and y to vanish.

[Gap paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Gap.pdf) · [Sharp bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/FrameSharp.lean#L59) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

**If every component has dimension seven**, angular momentum must vanish. The choices amount to algebraic restrictions on the orientation of the plane. For example, restrict the normal to have zero vertical component. The bodies then move in a plane containing the vertical direction. At a lineup the normal from the positions vanishes. Cross products with velocity differences retain information that positions alone lose. If all relative vectors lie on one line, even those products vanish. Membership and approximation by triangles can then give different answers.

[Fifth Constraint paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Fifth.pdf) · [Classification and limiting test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/ClosureFinal.lean#L26-L39) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

## What if they stay on a line?

Release equal masses from rest with consecutive gaps 1 and 2. The second gap initially grows. Its ratio to the first changes. Compare this with the symmetric release with gaps 1 and 1.

* **Changing ratio.** The line is fixed. Every polynomial identity on the arc holds for all states with that line, label order and energy, and velocities along the line. It cannot distinguish two otherwise allowed states merely by the sign of the outward velocity.
* **Fixed ratio.** The shape is an Euler configuration. Its changing scale and orientation follow a two-body Kepler equation. The comparison now keeps the shape, energy, angular momentum and scaled eccentricity vector fixed.

The proof rules out an algebraic rule fixing the velocity choices in the changing case by examining the equations near each of the three possible pair coincidences. This argument uses algebraic limits. The physical interval stays free of collisions.

[Collinear paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/paper/Collinear.pdf) · [One launch](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/lean/proof/LineAllFinal.lean#L12) · [Whole families](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/lean/proof/LineCatalogDescription.lean#L13) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/Verification.md#rebuild-the-lean-proofs)

[Problem 3](https://arxiv.org/pdf/1305.3191#page=3) asks for a much broader classification. This snapshot still leaves smaller noncollinear families to understand. Choosing an algebraic family separately on each level also need not give a single polynomial description across levels.
