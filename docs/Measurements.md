# What can we recover from measurements?

[Project](../README.md) · [Direct collapse](DirectCollapse.md) · [Seven close passes](Seven.md) · [Proof index](ProofIndex.md)

The first experiment tracked how far the three bodies spread out. A second experiment recorded the time and distance of each close pass. In both cases, the information we can recover depends on what we already know about the bodies.

## Comparing whole histories

* **A complete size record · Lean proof.** At a collision we use the signed cube root of elapsed time as the clock. A [finite list of exact coefficients](AllOrders.md) at any shared instant settles whether two size graphs agree everywhere. If they do, all collision times agree.
* **Three distances · Lean proof.** Keep masses and gravity fixed. [Five derivatives of each length](SideRecord.md), along with its starting value, determine whether two launches give identical distances for their whole lifetimes. The fifth derivative can be necessary in space.
* **The actual motion · Lean proof.** At fixed masses and gravity there are [at most two motions](SameMotion.md) through the second derivative, up to a change of frame. For a triangle that ever has unequal sides the whole distance record identifies just one.
* **Unknown masses at rest · Lean proof.** On a triangle of positive area with at least two unequal sides, [six numbers](SixReadings.md) determine the mass at each corner if gravity is known. Use the three distances and their second time derivatives.

## How the masses affect the required order

* **Any collision angle · Lean proof.** With the masses and gravity fixed, [order 20 always identifies the motion](Twenty.md). Two can agree through 19. [Knowing the energy](AnyContact.md) lowers the required order to 16.
* **Time symmetry · Lean proof.** [Three coefficients](Reversal.md) test whether one change of frame and names makes the entire motion match its reverse. The test needs no mass measurements. [Two can fail](ThreeNumbers.md), no matter how high the chosen orders.
* **How much can the masses tell us? · Lean proof and calculator.** [One polynomial](MassTest.md) determines whether order 16, 18, 19 or 20 is needed in the worst case. You can run the test for three rational masses or two rational ratios. With both lighter masses fixed, [at most three choices of the heaviest mass require more than 18](ThreeRatios.md). For rational inputs on the split 41 to 59, [two polynomial signs suffice](TwoSigns.md).
* **All three masses · Lean proof.** [A threshold and two finite lists](Thresholds.md) determine the least order. Moving a single unit between the lighter bodies can change it from 18 to 16 even for arbitrarily large integer totals.
* **The first failure of order 16 · Lean proof.** [One exact split at the threshold](CriticalMass.md) gives way to a single expanding interval of order-18 splits. The threshold is about 11.70129 times the combined lighter mass.
* **The exact numbers · Lean proof.** [The heavy ratio and the share](CriticalAlgebra.md) have algebraic degrees 401 and 802. Neither can be built from rational numbers using arithmetic and roots.
* **All 500,000 splits · Lean proof.** [The three example counts](MillionSplits.md) follow from four exact checks per heavy mass and a proof that the interval has no gaps.
* **Finding the endpoints · Lean proof.** [The automatic search](GridSearch.md) can classify a million lighter units in 34 tests or fewer. It counts the tests even if the interval is empty.
* **The number of exceptions · Lean proof.** The [smaller share of the lighter pair](LightSplit.md) determines exactly how many real choices of the heaviest mass need order 19 or 20. For shares with denominator at most 100,000, rounding to nine decimal places always preserves enough information to determine that count.
* **An error bar on the mass ratio · Lean proof and calculator.** For the split of 41 and 59 with a rational heaviest mass, [the exact measurement budget](MassPrecision.md) depends on the denominator limit for the heavy ratio. You can also ask the calculator which orders fit one reading or [which rounding precisions always decide](Rounding.md).

## When the masses are unknown

* **Unknown masses · Lean proof.** For [aligned collisions with a slope and energy test](SharpOrders.md#when-the-masses-are-unknown), the least guaranteed order is 12 or 14 depending on how heavy the pair is.
* **Counting coefficients · Lean proof.** [Nine](NineNumbers.md) guarantee a finite list without the masses. With known masses and gravity and a known collision, [six suffice](SixNumbers.md). Both counts are minimal, even when you choose each question based on previous answers.
* **A hidden direction · Lean proof.** [The test at order 15](FreeDirection.md) checks whether a continuous range of sixteenth coefficients is possible. If the answer is no, at most 240 motions fit.
* **No mass measurements · Lean proof.** At a binary collision, [order 16 always leaves at most 120 orbits](FiniteOrbits.md). A continuum can fit through order 15. With the first 16 orders and the value known exactly, [one more size reading](FiniteOrbits.md#one-more-size-reading) can recover the complete graph.
* **Examples · Lean proof.** [Five orbits can agree through 17 and three through 19](MoreOrbits.md). If we weigh the bodies and know gravity, at most two can agree through 16. The tie can last through 19.
* **Counting orbits · Lean proof.** At any angle with unknown masses, [order 16 leaves at most two possibilities](TwoOrbits.md) with energy and angular momentum given. At nonzero slope the bound without either measurement is four.
* **Separating two orbits · Lean proof.** With the same conserved quantities, [a calculation from six coefficients](AngleTest.md) predicts whether order 17 will distinguish a pair tied at order 16.
* **Least orders · Lean proof.** [Seventeen is sharp for a changing squared cosine](SharpAngles.md), and the bound drops to 15 in part of that range. At fixed masses with equal colliding partners, the least order for energy is 12 or 14.

## What an observation can distinguish

* **Checking a collision record · Lean proof.** A [test in eleven variables](AllOrders.md#could-any-collision-produce-these-numbers) works to any order. With identical energy and angular momentum, [two mass triples agree through 23](LongMatch.md). The [measurement error threshold](LongMatch.md#what-if-the-instrument-has-a-small-error) includes the case of equality.
* **Measurement error · Lean proof.** [How much error is too much?](HiddenEnergy.md) The first difference between two predictions sets the scale. In one example, two systems with opposite signs of energy agree exactly through order 25.
* **Sampling · Lean proof.** For a fixed finite list, [two readings suffice at known accuracy](ThreeChoices.md). Choosing dates that work at every accuracy can require three.
* **Size near collision · Lean proof.** With gravity known, [two local records](ImpactRecord.md) identify all three masses when the mass outside the collision differs between the contacts and the size changes at one. This includes a launch with masses 32, 8 and 1.
* **Repeated collisions · Lean proof.** When one body recedes at least linearly and the other two stay bounded relative to each other and collide arbitrarily late, [one size graph determines the entire motion](OneGraph.md) up to labels, scale and frame. Known gravity fixes the scale. For the [unit-mass launch](OneGraph.md#an-observation-window-you-can-predict), one contact suffices.
* **One collision · Lean proof.** For a [launch with masses 3, 4 and 5](AxialContact.md), eight readings at a single contact determine the whole motion. Two escaping motions with unequal partners can agree on the first seven and differ on the eighth.
* **When eight readings fail · Lean proof.** The [sharp mass-ratio limit](AxialThreshold.md) applies across all splits of the colliding mass. Beyond it there are two escaping systems with eight identical readings at the same first collision time.
* **A finite list of proposals · Lean proof.** [One reading with positive clock and size tolerances](OrbitTest.md#how-to-tell-a-finite-list-apart) separates all different size histories on the list. The proof does not compute those tolerances.
* **Masses from the record · Lean proof.** Given total mass and gravity, [a sufficient condition](Weigh.md) allows recovery of the escaping mass and the two masses left together. It holds for both verified right triangles.
* **Long-term motion · Lean proof.** [One whole number per unit of time](SizeSamples.md) identifies the kind of final motion when the masses and gravity are known and the readings continue forever. In some cases [more precise observations](EnergyRecord.md) reveal the energy and the repeating separation of the pair with a mass factor.
* **Direct collapse · Lean proof.** Given the masses, starting triangle and motion of the center of mass, two exact measurements of how the system’s size changes can identify at most one direct launch and collision time.
* **General motion · drafts and calculations.** A [record of the system’s size](ResearchMap.md#5-how-much-can-one-measurement-reveal) can help distinguish nearby starting conditions in some cases. Symmetries and measurement errors complicate the reconstruction.
* **Seven close passes · Lean proof for the model.** [Any twelve of the fourteen readings](ReadingTable.md) identify at most one nearby state in the quadratic model. Applying this to the physical motion needs derivative bounds.

## Two derivatives at the start of a direct collapse

Fix three positive masses, gravity, the starting triangle and the motion of its center of mass. A [direct collapse](DirectCollapse.md) means that all three meet at a single point without lining up earlier. The triangle can initially be growing. The question here is which initial velocities could produce that motion.

The [moment of inertia](../ThreeBody/MomentTrace.lean#L19) $`I`$ measures the mass-weighted squared distances from the center of mass. The first derivative $`I'`$ tells us how fast that number is changing. The second derivative $`I''`$ tells us how fast its rate of change is changing. These are exact derivatives from the right at the starting instant.

| Measurement | Conclusion for direct launches |
| --- | --- |
| $`I'(0)`$ is given and is zero or negative | [Exactly one launch and time](../ThreeBody/TraceLaunch.lean#L51) |
| $`I''(0)`$ is given and is at least $`2U_0`$ | [Exactly one launch and time](../ThreeBody/TraceLaunch.lean#L56) |
| $`I''(0)`$ is below $`4E_*+2U_0`$ | [No direct launch](../ThreeBody/CurvatureRange.lean#L20) |
| $`I''(0)=4E_*+2U_0`$ | [At least one launch](../ThreeBody/CurvatureRange.lean#L20) |
| $`4E_*+2U_0<I''(0)<2U_0`$ | [At least two launches with different velocities and times](../ThreeBody/CurvatureRange.lean#L27) |
| Both readings are given, with no sign restrictions | [At most one launch and time](../ThreeBody/MomentTrace.lean#L74) |

Here $`U_0`$ is the magnitude of the initial gravitational potential energy and $`E_*`$ is the [lowest energy for direct collapse](DirectCollapse.md#why-there-is-a-lowest-energy). Both depend on the masses, gravity and starting triangle. The lower threshold [changes continuously](../ThreeBody/CurvatureRange.lean#L17) as the triangle changes.

The counts are sharper in two cases. Convert the second derivative to energy using $`e=(I''(0)-2U_0)/4`$. In the [range of the size test](NegativeEnergy.md#exactly-two-launches-from-a-size-test), [exactly two](../ThreeBody/LaunchCounts.lean#L71) launches fit. For an equilateral start [every reading has a known count](../ThreeBody/LaunchCounts.lean#L80). Below $`-2U_0`$ none fit. At $`-2U_0`$ the bodies start at relative rest. Strictly between $`-2U_0`$ and $`2U_0`$ one launch contracts and the other expands. From $`2U_0`$ upward only the inward launch works.

### Why two readings can suffice

Write $`d_0`$ for the initial inward dilation and $`e`$ for the energy relative to the center of mass. For the [physical motion](../ThreeBody/Incoming.lean#L22), Lean proves the identities

```math
I'(0)=-2d_0,\qquad I''(0)=4e+2U_0.
```

The [first identity](../ThreeBody/MomentTrace.lean#L25) is the ordinary derivative of squared size. The [second](../ThreeBody/MomentTrace.lean#L31) is the Lagrange–Jacobi identity at launch. The proof starts from Newton's equations on the open time interval and takes a one-sided limit using the initial velocity. The [first reading](../ThreeBody/TraceLaunch.lean#L26) therefore fixes $`d_0`$ and the [second reading](../ThreeBody/TraceLaunch.lean#L37) fixes $`e`$. The [direct-launch theorems](DirectCollapse.md#what-determines-the-launch) then give the table.

This result compares candidates that satisfy the direct-collapse conditions. The two readings alone cannot tell us whether an arbitrary motion ends in a collision. The proof also requires exact derivatives, which a few noisy observations of size cannot supply.

The [guide to size records](SizeRecords.md) considers what happens when the initial triangle or masses are unknown. Those extensions need separate review.

## Recovering a state from close passes

Suppose a record lists the time and minimum distance for each of seven encounters. The pair labels and the order are known. A whole encounter can go missing, leaving twelve numbers. Or a single recorded number can be wrong, with no indication of which one it is.

The proposed physical application uses a small neighborhood of the [spatial example](ResearchMap.md#4-what-happens-after-repeated-close-encounters). Fix the clock origin, units and gravity. Choose a coordinate frame to remove translations, common velocity and rotations. The twelve unknowns in the draft are three position coordinates, six velocity coordinates and the three masses. Distances cannot distinguish a reflection of the whole motion. If gravity is unknown, only its products with the masses are accessible in this formulation.

### What Lean proves

The formal theorem takes a map $`F`$ from twelve real numbers to fourteen readings. It uses the largest absolute coordinate as the norm. For each choice $`J`$ of twelve readings, a [certificate](../ThreeBody/ReadingInverse.lean#L30) supplies a linear map $`B`$ and a constant $`q<1`$. Throughout the box the derivative of $`x\mapsto x-BF_J(x)`$ must have norm at most $`q`$, and $`\|B\|\le (1-q)L`$.

A straight segment between any two states stays in the box. Integrating the derivative bound along it gives [a contraction estimate](../ThreeBody/ReadingInverse.lean#L43). The triangle inequality then gives the [inverse bound](../ThreeBody/ReadingInverse.lean#L49)

```math
\|x-z\|_\infty \le L\|F_J(x)-F_J(z)\|_\infty .
```

* If the same [two readings are missing](../ThreeBody/ReadingErrors.lean#L61), both states must fit the same twelve remaining readings.
* With [one unknown error](../ThreeBody/ReadingErrors.lean#L67), one candidate might blame the third reading and the other the eighth. They must still agree within the allowed errors on at least twelve readings. If each good reading is accurate to $`\epsilon`$, the two states differ by at most $`2L\epsilon`$. With [exact good readings](../ThreeBody/ReadingErrors.lean#L75) they coincide.
* A separate [correction bound](../ThreeBody/ReadingInverse.lean#L73) controls one update from a proposed state using the readings. It assumes the true state and the proposal are both in the box.
* If two distinct states agree on eleven readings, [one report can fit both](../ThreeBody/ReadingErrors.lean#L94) with up to two corruptions per explanation. This implication requires the pair of states to exist.

### What the numerical work still has to establish

Lean checks [all 91 choices](ReadingTable.md) of twelve readings and proves $`L=71000`$ suffices in a box of radius $`2^{-25}`$ for the stored polynomial map. The [bound for one bad reading](../ThreeBody/ReadingPolynomial.lean#L49) is $`142000\epsilon`$. For the actual encounter map the [transfer theorem](../ThreeBody/ReadingTransfer.lean#L52) requires [derivative estimates](../ThreeBody/ReadingTransfer.lean#L15) throughout the box.

The Lean proof does not supply those physical derivative estimates, check the coordinate frame, or prove existence of a state fitting an arbitrary report. It does not guarantee recovery far from the benchmark. The separate [work estimate](EncounterBudget.md) concerns computing the readings in the forward direction.

## Checking the numerical bounds

The [independent arithmetic check](data/check_readings.py) takes the [stored response coefficients](Seven.md#reproducing-the-coefficient-checks) as input. It recomputes the following numbers with exact rational arithmetic. The values in the table are rounded for reading.

For each radius the calculation checks all 91 selections. The last column is the chosen upper bound on $`\lVert B\rVert/(1-q)`$.

| Radius | Max. $`q`$ | Max. $`\lVert B\rVert/(1-q)`$ | Bound |
| --- | ---: | ---: | ---: |
| $`2^{-25}`$ | 0.216039 | 70,162.040 | 71,000 |
| $`2^{-24}`$ | 0.724844 | 199,902.322 | 200,000 |

The coordinates use body numbers 0, 1 and 2. Hold body 0 fixed in position and velocity, put the triangle in the plane $`z=0`$, and hold the initial $`y`$ coordinate of body 1 fixed. The selected coordinates are the initial $`x`$ of body 1, $`x,y`$ of body 2, the six velocity components of bodies 1 and 2, then all three masses. They correspond to the zero-based indices $`3,6,7,12,\ldots,20`$ in the file.

### What the script calculates

For a set of twelve readings, write $`A`$ for the matrix of the retained linear coefficients and $`Q`$ for the matrix of their 78 retained quadratic coefficients. The script inverts $`A`$ using rational elimination and rounds the proposed $`B`$ to 128 fractional bits. It then bounds the effect of rounding using the actual matrix $`I-BA`$. For each row it calculates

```math
\begin{aligned}
C_i &= \sum_k |(I-BA)_{ik}| + \sum_j |B_{ij}|e_{1j},\\ L_i &= 2\left(\sum_k |(BQ)_{ik}|+\sum_j |B_{ij}|e_{2j}\right),\\ H_i &= \frac{27}{4}\sum_j |B_{ij}|K_j .
\end{aligned}
```

Here $`e_{1j}`$ and $`e_{2j}`$ are the stored bounds on linear and quadratic coefficient errors. $`K_j`$ is a stored bound on the cubic and higher terms divided by the cube of the radius. The bound must hold throughout a complex neighborhood of radius $`2^{-20}`$. The factor $`27/4`$ comes from applying Cauchy's derivative estimate on a circle of radius $`r/2`$ about a point in the box of radius $`r`$. The circle stays within $`3r/2`$ of the origin. Dividing $`(3r/2)^3`$ by $`r/2`$ gives $`27r^2/4`$.

The script rounds the contribution of $`H_i`$ upward and takes the maximum of $`C_i+L_i r+H_i r^2`$ over the rows. It checks $`\|B\|/(1-q)`$ **for each selection separately**. The largest matrix norm and largest derivative bound may come from different selections.

Both calculations verify arithmetic with supplied data. The [Lean proof for the stored polynomials](../ThreeBody/ReadingForward.lean#L47) has no derivative assumption. Applying the result to actual motions would require verifying that the rows describe those encounters and establishing the [directional error estimates](../ThreeBody/ReadingResidual.lean#L23), for example by proving the complex remainder bounds used in the calculation.
