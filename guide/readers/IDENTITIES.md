<a name="can-one-orbit-tell-us-which-equations-are-universal"></a>

# Polynomial identities of a Newtonian orbit

[Overview](../START-HERE.md) · [Moving planes](PLANES.md) · [Verification](../CHECKING.md#algebraic-conditions)

When is an ordinary arc Zariski dense in its joint level of energy and angular momentum? Equivalently, when does every polynomial in the Cartesian positions and velocities vanishing on the arc vanish throughout the level?

Fix three positive masses, $`G>0`$, energy $`h`$ and the angular momentum **vector** $`L`$. Use the centre-of-mass frame. The level consists of the real collision-free states with these data. An arc is defined on a nonempty open interval of ordinary Newtonian motion.

<a name="when-does-one-film-suffice"></a>

## Density on the joint level

**In space such an arc exists exactly when $`L\ne0`$.** At $`L=0`$ every orbit is planar. A linear equation defining that plane holds on the arc but can fail after a rotation preserving $`h`$ and $`L`$.

**In a prescribed plane** through the origin, such an arc exists for every $`h`$ and every $`L`$ normal to the plane, including zero. The comparison includes only states with both positions and velocities in the plane.

For $`N`$ polynomials linearly independent on the comparison set, there is a launch where the Wronskian of their restrictions to the orbit is nonsingular. The derivative orders $`0,\ldots,N-1`$ then suffice to test any linear combination, and fewer rows cannot suffice. The proof excludes extra rational first integrals and combines the tests across all degrees.

The exceptional set has Lebesgue measure zero in the paper’s eight spatial or six planar coordinates. Outside that set, **every** admissible lift with noncollinear positions and nonzero rate of change of the distance between bodies 2 and 3 works in all degrees. The derivative count still depends on the list. Density here is algebraic.

[Ordinary paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/paper/Ordinary.pdf) · [Spatial equivalence](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/LevelCriterionFinal.lean#L10) · [Prescribed plane](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/PlanarAllFinal.lean#L34) · [Derivative counts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/lean/proof/LevelListFinal.lean#L40) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/Verification.md#rebuild-and-replay)

<a name="what-if-the-clock-is-in-the-picture"></a>

## Polynomials involving time

One can also allow mutual distances, reciprocal distances and the time variables in the polynomial.

**One observation.** On each such dense arc, an identity in state and time holds on the product of the level with $`\mathbb R`$. An additional identity would give a rational function of state with derivative one along the flow. A limiting periodic Kepler pair would then force a nonzero increment over a closed cycle.

[Observation Time paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/ObservationTime.pdf) · [Same arc](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/lean/proof/PoleTimePhysical.lean#L12) · [Prescribed plane](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/lean/proof/PoleFlatFinal.lean#L37) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/README.md#reproduction)

**Several observations.** Consider $`s-t,s,s+t`$. For fixed $`s`$ the middle state is constant, giving extra linear equations. On an arc satisfying the one-state test, let both variables vary with all three dates on the arc. Any polynomial identity in the three states and the parameters then holds for independently chosen states on the level and arbitrary real $`s,t`$. The dates themselves remain in arithmetic progression.

More generally take a finite nonempty list of dates $`s+b_i t`$. Under the same spatial or planar hypotheses the exact conditions are as follows.

* **Fixed origin.** Fix the reference date $`s`$ on the arc. The rates $`b_i`$ must be distinct and nonzero. A single launch suffices for a prescribed countable collection of such lists.
* **Variable origin.** Distinct rates suffice and are necessary. Zero is allowed. Every arc satisfying the one-state test works for every such list.

The proof uses Kepler pairs with arbitrarily short periods. One revolution shifts two time arguments together, constraining the possible rational invariants. The conclusion concerns polynomial identities as the dates vary.

[Several Dates paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/SeveralDates.pdf) · [Fixed origin](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/lean/proof/FastCatalogFinal.lean#L32) · [Moving origin](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/lean/proof/FastOriginFinal.lean#L15) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/README.md#reproduction)

<a name="which-smaller-families-can-keep-an-extra-equation"></a>

## Preserved algebraic families

A family is preserved if it contains the ordinary arc through each of its states. A preserved polynomial family containing a dense arc contains the entire comparison set.

**Before fixing the integrals.** In the phase description with distances, an irreducible preserved hypersurface must be a component of a relation in energy and angular momentum. The proof differentiates a defining equation along the Newtonian field. The converse requires that the equations recover the family among regular real states.

[Centered paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Centered.pdf) · [Necessity and converse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/PhysicalResult.lean#L51-L73) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

**On the eight-dimensional joint level.** Every proper preserved algebraic family has dimension at most six for $`L\ne0`$ and seven for $`L=0`$. Both bounds are attained at every energy. The proof separates constraints on positions from constraints on velocities.

[Gap paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Gap.pdf) · [Sharp bound](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/FrameSharp.lean#L59) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

**Pure dimension seven.** Here $`L=0`$. Algebraic restrictions on the orientation of the plane describe the possible families. A horizontal normal, for example, selects planes containing the vertical axis. At collinearity, cross products involving relative velocities can still detect the plane. If every relative vector lies on one line, these products vanish too. Membership in the family can then differ from approximation by noncollinear states.

[Fifth Constraint paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/papers/Fifth.pdf) · [Classification and limiting test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/lean/proof/ClosureFinal.lean#L26-L39) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/Verification.md#build-the-complete-proof)

<a name="what-if-they-stay-on-a-line"></a>

## Collinear arcs

Suppose the bodies stay collinear throughout an open interval. For unit masses, $`G=1`$ and release from rest with consecutive gaps 1 and 2, the middle and right accelerations, measured to the right, are $`-3/4`$ and $`-13/36`$. The second gap has acceleration $`7/18`$ while the first contracts.

* **Varying gap ratio.** The line is fixed. Every Cartesian polynomial identity on the arc holds for all states on that line with the same label order and energy and with velocities along the line.
* **Fixed ratio.** The shape is an Euler configuration. Its changing scale and orientation follow a two-body Kepler equation. The comparison now keeps the shape, energy, angular momentum and scaled eccentricity vector fixed.

With a varying ratio the proof examines the three binary divisors to exclude algebraic determination of the velocities by the gaps. The physical arc itself stays collision-free.

[Collinear paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/paper/Collinear.pdf) · [One launch](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/lean/proof/LineAllFinal.lean#L12) · [Whole families](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/lean/proof/LineCatalogDescription.lean#L13) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/Verification.md#rebuild-the-lean-proofs)

[Problem 3](https://arxiv.org/pdf/1305.3191#page=3) asks for a broader classification. Smaller noncollinear families remain open in this snapshot. Separate algebraic descriptions on the joint levels need not give a polynomial description uniform in the integrals.
