# What was the triangle before the bodies lined up?

[Start here](../START-HERE.md) · [Check these proofs](../CHECKING.md#falls-and-close-passes) · [Close passes](PASSES.md)

Imagine three marked beads held in a triangle and let go at the same instant. A camera takes a picture the first time they lie on a straight line. Astronomers call the lineup a *syzygy*. Keep the labels on the beads. Different questions require different details of that picture.

## Can you predict the middle bead from the starting triangle?

Find the longest side. Pick the bead opposite it. With three equal masses and three different side lengths, **the rule always works**. All three distances keep their order, and the first lineup has three distinct beads.

For masses 1, 2 and 3, put 2 and 3 at the left and right ends of a horizontal segment of length 2. Put 1 four units above its midpoint. Nudge 1 a little to the right **before** letting go.

```text
Start            Lineup
      1
     ·       →   1 · 2 · 3
 2 · · · 3
```

The longest initial side joins 1 and 2, so the rule predicts 3. The middle bead is **2**. The sketch shows order only. The proof works for all sufficiently small rightward shifts and supplies no numerical cutoff for the shift.

At the centered start the two long sides tie. Their initial accelerations favor the opposite order to the one created by the nudge. Two inequalities for the velocities stop the sides from exchanging places again before alignment. With a suitable height and choice of labels, every positive mass list with at least two different entries admits an open set of such counterexamples.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [Exact rule](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61) · [Open examples](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Nudge.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstMiddle.md)

## Can you run the fall backward from the picture?

Suppose you know the masses, gravity, total energy and **actual distances** at that first lineup. For every possible picture, there is just one starting triangle up to placement and reflection. The picture also determines how long the fall took. Even the record (0, 5, 5), with two beads meeting five units from the third, works. The energy must be negative, as it is for a release from rest.

Some pictures are impossible. For three distinct beads fix the middle label and its fractional position between the ends, say halfway. Enlarge the picture. There is a single cutoff for the span between the ends. Every positive smaller span works. The cutoff and everything larger fail. When two beads meet, every positive span works. All three meet together only from an equilateral start.

Why uniqueness? Compare two possible films of the fall. Measure the rate at which each triangle contracts and apply that rate to the other triangle. A combined discrepancy can only increase. It starts at zero, and identical last frames bring it back to zero. The proof controls that comparison even when impact speeds blow up. This is an existence and uniqueness result. It gives no fast recovery algorithm.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [Identification](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReleaseCongruence.lean#L70) · [Span cutoff](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OneCutoff.lean#L56) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BrakeMap.md)

## What changes if all three start together?

Take **equal masses and zero energy**. The bodies emerge from a triple collision, forming a triangle of changing shape. Record the first lineup, keeping labels and relative spacings. These alone determine the history of shapes up to that moment. No absolute scale or elapsed time comes with the answer. A first lineup in which two bodies touch is allowed.

Here is a way to draw the result. Draw a disk with the equilateral shape at its center and the possible lineups on its rim. Each route starts at the center and reaches one point of the rim. Taken together they fill the disk without crossing away from the center. A bound on the changing area forces alignment in finite time. Comparing the routes excludes a second one to the same endpoint.

This gives the geometric conclusion of Hsiang and Straume’s Conjecture 50 on one chosen hemisphere of shapes. Reflected copies have the same distances. The project leaves smooth dependence on the direction of departure and a corresponding result for arbitrary masses outside this theorem.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [Physical theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L44) · [Disk in space](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L70) · [Scope](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstAlignment.md#review-boundary)

## Could a detour cost less than straight-line ejection?

Start all three together. This time keep them on one line in the fixed proportions allowed by gravity, called an Euler configuration. Compare paths to the same endpoint, allowing the trip to take any positive time. The cost is the time integral of kinetic energy, the positive gravitational force function and a fixed nonnegative energy parameter.

For two unit outer masses, the straight path attains the minimum exactly when the middle mass is **at least 55/4**. Moeckel’s earlier isosceles result includes that number. The unrestricted test takes any positive masses in an assigned order in dimension at least two. If *U* and *L* are the radial and transverse force coefficients of the normalized Euler shape, the test is **8L ≤ 9U**, including equality.

On the winning side one number assigned to each configuration gives a lower bound on the cost of every trip by subtraction. The straight trip achieves the bound. On the other side, bending the path sideways improves it even in the original travel time. The competitors need not solve Newton’s equations. Negative energy requires a different analysis.

[Reading edition](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/EulerEjections-reading.pdf) · [All nonnegative energies](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Clock.lean#L153) · [Definitions and assumptions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Euler.md#precise-statement)

## Does staying nearly isosceles force exact symmetry?

For any tolerance and prescribed negative energy, three equal masses with zero angular momentum can stay that close in **shape** to one fixed isosceles family for all time. They have three different side lengths at time zero and never collide. The third body arrives from far away, passes close to the pair and recedes again. Three different sides at even one instant rule out exact symmetry for the whole motion.

Start with a symmetric flight. In unit masses and gravity the third body passes the midpoint at relative speed 77/20. Small changes preserve escape on both ends. The data that cause a pair collision occupy too few dimensions to fill the available choices. A bound on the remaining torque then protects the chosen motion far into both past and future.

This answers Moeckel and Montgomery’s Question 3 as posed. Whether close symmetry forces exact symmetry **for bounded motions** remains open here.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/NearIsosceles.pdf) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/EscapeFamily.lean#L37) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AlmostSymmetric.md)
