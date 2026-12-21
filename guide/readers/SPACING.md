# Can four escaping bodies turn their plane?

[Start here](../START-HERE.md) · [Other velocity diagrams](PLANES.md) · [Lean checks](../CHECKING.md#moving-planes)

Plot a dot for each body's limiting velocity. Suppose the dots lie on one line at 0, 1, 3 and 4. The gaps are 1, 2, 1. Read the masses from left to right.

With masses **1, 3, 3, 1**, the plane can turn. The same velocities also allow a fixed plane. A test for the existence of a turning motion cannot tell which motion an observer will see.

These results assume positive masses and gravity, ordinary motion on an open interval extending indefinitely into the future, and coplanar positions at every sufficiently late time. The limits of position divided by time are distinct points on a line. A turn rules out any one fixed plane for all relative positions. **The velocity dots lie on a line. The bodies need not.**

## Which test fits the data?

**Equal gaps.** Put the dots at 0, 1, 2, 3. The two outer masses must agree and the inner two must agree. That suffices. Try 1, 3, 3, 2 to see the failure. The proof uses the vanishing volume of the tetrahedron made by the four bodies. After a change of clock, coefficients through order ten force the offsets as well as the velocities to pair up.

[Equal Steps paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualSteps.pdf) · [Necessity](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualStep/Reversal.lean#L47) · [Existence](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/EqualStep/Criterion.lean#L55) · [Run the test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/README.md#run-the-calculator)

**Matching masses in reverse order, arbitrary gaps.** For A, B, B, A, the outside gaps must agree and that suffices. Moving the last point of 0, 1, 3, 4 to 5 rules out a turn. A comparison with the reversed central configuration forces the symmetry even when the leading force test is inconclusive.

For any other mass order, at most one spacing pattern survives up to a common scale. There may be none. To see the difference, let each gap take one of K positive values. The symmetric mass order allows exactly K² choices, any other order at most K.

[Spacings paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/Spacings.pdf) · [Reverse order test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/LineCensus/Mirror.lean#L38) · [Other orders](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/LineCensus/Gaps.lean#L30) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/README.md#check-the-proof)

### Can we rule out a turn for masses 1, 2, 3 and 4?

**Yes.** Draw four distinct dots anywhere on a line. Label them with the four masses in any order. The dots represent the limits of each body's position divided by time. The bodies themselves need never line up.

Assume positive gravity and collision-free Newtonian motion in space on a connected open interval containing all sufficiently late times. If the four bodies lie in a plane at every sufficiently late time, **one fixed direction stays perpendicular to every difference of positions throughout the interval**. The plane can translate. Even at a momentary lineup, that same direction still works.

What rules out the one remaining gap pattern, if there is one? Reading the dots backwards gives the same case, so there are 12 orders. For each, the proof checks a special direction separately. Two polynomials leave five intervals for the direction of a transverse offset. Bounds from the force equations rule out a turn in all 12 × 5 cases.

There is room for a small error. Divide all four masses by **one common positive number**. If every quotient differs from its target 1, 2, 3 or 4 by at most 10⁻⁶⁰ in absolute value, the same conclusion holds, including equality. This is a verified allowance. Its largest possible value is unknown here. Coincident dots fall outside this test.

[Four Masses paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/FourMasses.pdf) · [Exact masses](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/LineBox/Conclusion.lean#L43) · [Allowed changes](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/LineBox/Conclusion.lean#L48) · [Motion assumptions](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/LineOpen/Theorem.lean#L17-L29) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof)

### Unequal gaps and asymmetric masses

Try dots 0, 2, 3, 6. With masses 195, 52, 21, 780 the plane cannot turn. With 92, 16, 13, 272 the published calculator is inconclusive. Both are central velocity diagrams, where gravity on the dots only changes their scale. The proof tests later terms of the zero-volume equation using exact arithmetic modulo 67. Eliminating the remaining possibilities also rules out turning whenever the three mass ratios satisfy no nonzero polynomial with rational coefficients.

[Velocity Line paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/VelocityLine.pdf) · [Independent ratios](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/LinePack/Physical.lean#L16) · [Rational test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/LineTest/Verdict.lean#L62) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/README.md#run-the-calculator)

## What if only the masses are known?

Give each labelled body a choice from the same H distinct positive masses, allowing repeats. There are H⁴ assignments. Already 3H²−2H of them can be arranged in two matching pairs. For example, if H = 2, that accounts for eight of the sixteen assignments.

For even one choice of gaps to permit a turn, the three mass ratios must satisfy **one fixed nonzero polynomial**. Counting its zeros gives an upper bound C H³ for some constant C. The fraction of assignments admitting a turn therefore tends to zero. The proof establishes existence of the polynomial. Its coefficients and an exact list of all exceptional masses remain unavailable here.

[Mass Grid paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/MassGrid.pdf) · [Polynomial](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/LineOpen/Theorem.lean#L41) · [Count](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/MassCount/Bounds.lean#L34) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/README.md#check-the-proof)

## What survives for more bodies?

One extra measurement can help. After subtracting the linear and logarithmic parts of escape, each position has a constant offset. The *shear* describes how the offset along the velocity line varies with transverse position. A finite list of coefficient tests in this shear usually forces opposite partners of equal mass. A zero in that list can leave the test undecided, for example at zero shear.

For more than three bodies, exactly these mass patterns allow examples at **every** shear when the speeds can be chosen freely.

* Four bodies in two equal-mass pairs.
* Five bodies in two equal-mass pairs and one arbitrary mass at the center.
* Seven bodies with six equal outer masses and a central mass 7/4 times an outer mass.

A conclusion for every shear leaves open what can happen at a particular exceptional shear. This distinction matters outside the four-body tests above.

[Line at Infinity paper](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/LineAtInfinity.pdf) · [Finite test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/Firth/Answer.lean#L58) · [All shears](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/Firth/Realize.lean#L95) · [Rebuild](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/README.md#how-the-result-was-checked)
