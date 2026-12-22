<a name="can-four-escaping-bodies-turn-their-plane"></a>

# Four collinear limiting velocities

[Overview](../START-HERE.md) · [Other velocity configurations](PLANES.md) · [Verification](../CHECKING.md#moving-planes)

The 26 papers in this guide end with `FourMasses.pdf` (`3bc0efb7`). They exclude *Profiles*, *Finite Motions*, *Velocity Sites* and later extensions.

For the ordered limiting velocities 0, 1, 3, 4 along a line, the three successive gaps are 1, 2, 1. Assign the masses in that order.

Masses **1, 3, 3, 1** admit both a turning plane and a fixed plane for those velocity limits. A criterion for the existence of a turn distinguishes admissible data. It need not determine the motion.

Take positive masses and gravity, with collision-free spatial Newtonian motion on a connected open interval containing a future ray. Assume coplanarity at every sufficiently late time and pairwise distinct collinear limits of $`q_i(t)/t`$. A **turn** excludes any one fixed plane containing all relative position vectors throughout the interval. The positions themselves need not be collinear.

<a name="which-test-fits-the-data"></a>

## Spacings in a fixed order

**Equal gaps.** For velocities 0, 1, 2, 3, a turn is possible exactly when the two outside masses agree and the two inside masses agree. The assignment 1, 3, 3, 2 fails this test. After a change of time, coefficients through order ten of the vanishing tetrahedral volume force the position offsets as well as the velocities to pair up.

[Equal Steps paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualSteps.pdf) · [Necessity](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualStep/Reversal.lean#L47) · [Existence](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualStep/Criterion.lean#L55) · [Run the test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/README.md#run-the-calculator)

**Reversal symmetry.** For masses A, B, B, A, the first and last gaps must agree and this suffices. Moving the last velocity from 4 to 5 in the opening example rules out a turn. Comparison with the reversed central configuration forces symmetry even when the leading force condition is inconclusive.

For every other mass order, at most one spacing pattern survives up to scale. If each gap ranges over the same K positive values, the symmetric order admits exactly K² choices, while each other order admits at most K.

[Spacings paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/Spacings.pdf) · [Reverse order test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/LineCensus/Mirror.lean#L38) · [Other orders](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/LineCensus/Gaps.lean#L30) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/README.md#check-the-proof)

<a name="can-we-rule-out-a-turn-for-masses-1-2-3-and-4"></a>

### Exclusion for masses 1, 2, 3 and 4

For these four masses in **any** order, no spacings allow a turn.

More precisely, a single nonzero direction is perpendicular to every relative position vector on the entire interval, including earlier times and isolated syzygies. The plane in uncentred coordinates may translate.

Reversing the order gives the same case, leaving 12 orders. In each, a special transverse direction is treated separately. Two polynomials restrict the other directions to five intervals. Force bounds exclude a turn in each of the 12 × 5 cases.

The same conclusion holds if, after division by **one common positive scale**, each of the four masses differs from its assigned target 1, 2, 3 or 4 by at most 10⁻⁶⁰ in absolute value, including equality. Optimality of the tolerance is unknown. Repeated velocity limits are excluded.

[Four Masses paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/FourMasses.pdf) · [Exact masses](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/LineBox/Conclusion.lean#L43) · [Allowed changes](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/LineBox/Conclusion.lean#L48) · [Motion assumptions](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/LineOpen/Theorem.lean#L17-L29) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof)

### Unequal gaps and asymmetric masses

For velocities 0, 2, 3, 6 the calculator rules out a turn for masses 195, 52, 21, 780 and is inconclusive for 92, 16, 13, 272. Both velocity configurations are central. Later coefficients of the zero-volume constraint admit exact tests modulo 67. Elimination also excludes turns when the ratios of the first three masses to the fourth are algebraically independent over the rationals.

[Velocity Line paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/VelocityLine.pdf) · [Independent ratios](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/LinePack/Physical.lean#L16) · [Rational test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/LineTest/Verdict.lean#L62) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/README.md#run-the-calculator)

<a name="what-if-only-the-masses-are-known"></a>

## Varying the masses

Each labelled mass ranges over the same H distinct positive values, with repetition allowed. Of the H⁴ assignments, 3H²−2H admit a partition into two equal-mass pairs. For H = 2 this gives eight of sixteen assignments.

Existence of a turn for some choice of gaps requires the three mass ratios to annihilate a fixed nonzero polynomial. Counting zeros bounds the number of admissible assignments by C H³ for a constant C. Thus their proportion tends to zero. The argument gives neither explicit coefficients nor a complete list of exceptional ratios.

[Mass Grid paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/MassGrid.pdf) · [Polynomial](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/LineOpen/Theorem.lean#L41) · [Count](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/MassCount/Bounds.lean#L34) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/README.md#check-the-proof)

<a name="what-survives-for-more-bodies"></a>

## Arbitrary numbers of bodies

After subtraction of the linear and logarithmic terms of escape, each body has a constant offset. The shear specifies how the longitudinal offset varies with transverse position. Away from zeros of a finite list of coefficients, the criterion forces opposite partners of equal mass. Zero shear is one potential exception.

For more than three bodies with freely chosen limiting speeds, precisely the following mass patterns admit examples at **every** shear.

* Four bodies in two equal-mass pairs.
* Five bodies in two equal-mass pairs and one arbitrary mass at the center.
* Seven bodies with six equal outer masses and a central mass 7/4 times an outer mass.

Existence for every shear and existence at one exceptional shear are different conditions. The latter may hold for additional mass lists.

[Line at Infinity paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/LineAtInfinity.pdf) · [Finite test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/Firth/Answer.lean#L58) · [All shears](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/Firth/Realize.lean#L95) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/README.md#how-the-result-was-checked)
