# How many numbers tell us whether the motion reverses?

[The test](#the-test) · [Why two can fail](#why-two-can-fail) · [Why the last measurement matters](#why-the-last-measurement-matters) · [Lean](#check-the-proofs)

Imagine filming three bodies as two of them collide. Play the film backward from the collision and compare it with the forward motion. Can you make them match by changing your viewpoint once and letting your camera move at a constant velocity?

**Three exact numbers from a graph of the system’s size always answer the question. Two can fail, even if you choose the second after seeing the first.** The result counts individual coefficients of the graph when the masses are unknown.

## The test

The size is the moment of inertia about the center of mass. If the collision happens at time $`\tau`$, plot size against the signed cube root of elapsed time. The graph has a convergent expansion

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots .
```

Each $`J_k`$ is one number. Reversing time changes the sign of every odd coefficient. The [time symmetry theorem](Reversal.md#three-numbers) says you need only check **orders 3, 13 and 15**. If all three vanish, the entire motion matches its reverse. The same rotation or reflection, translation and constant drift must work for the full time interval. We may exchange the labels of equal masses.

This works at any binary collision, including a later one. The proof uses the [specified continuation through a binary collision](AnyContact.md). It also covers zero angular momentum and trajectories that end at a triple collision.

### What does the lower bound allow?

Pick any positive strength of gravity and any positive time to the first collision. You may know which pair collides. We can even tell you that the motion exists for all time and has nonzero angular momentum.

Choose any order. After seeing the exact answer, choose any second order. We allow any rule for making that choice, including one that costs arbitrarily much to evaluate. [Lean proves](../ThreeBody/SpatialSymmetryQueriesMinimum.lean#L51) that two real motions can still give identical answers. Only one of them is reversible.

This counts coefficients individually. It excludes a request for the sum of the squares of three coefficients as a single question. It also leaves open which smaller tests work when you are given a specific mass list before choosing the orders.

## Why two can fail

There are two separate difficulties. A very high odd order might contain enough information to replace two lower ones. An even order might constrain the possible shapes enough to make the second answer conclusive. The proofs cover unbounded orders.

### Both orders are odd

For **any two preselected odd orders**, [the two motions](../ThreeBody/SpatialOddTestPair.lean#L50) can agree on the masses, energy, nonzero angular momentum vector and the coefficients at orders 0 and 4. Both chosen readings vanish in both motions. The mass list can depend on the orders.

The construction uses a disk of [collision data](CollisionData.md). Every point represents an asymmetric motion. On the boundary, opposite points reverse the motion and exchange the partners. The two chosen readings therefore change sign together. A continuous map from a disk into the plane with this property [has a zero](../ThreeBody/SpatialOddTestTwo.lean#L58). If the map avoided zero, its direction on the circle would wind an odd number of times, yet it would extend over the disk.

Here are details for checking the construction. In the [disk](../ThreeBody/SpatialOddTestDisk.lean#L53), a complex number $`\zeta`$ with $`|\zeta|\le1`$ sets

```math
p=\frac{\operatorname{Re}\zeta}{8},\qquad
z=\frac{\operatorname{Im}\zeta}{8},\qquad
w=\frac{1-|\zeta|^2}{16}.
```

These three entries never vanish together. The [other entries](../ThreeBody/SpatialOddTestShape.lean#L48) ensure that the components are geometrically possible and the three-number test detects asymmetry. At the joint zero of the two chosen readings, [construct a reversible companion](../ThreeBody/SpatialOddTestCompanion.lean#L51) by setting $`p=y=0`$, subtracting the old $`p^2`$ from $`V`$ and adjusting $`a`$ to preserve energy. The two sets of data give genuine Newtonian orbits with the specified first collision date.

### At least one order is even

Here we allow different mass lists in the two motions. We need symmetric and asymmetric data whose chosen even readings have the same sign, or both vanish.

We first study a [limiting recurrence](../ThreeBody/SpatialRadialLimitRows.lean#L16). The limiting parameters themselves do not represent a launch. At this limit [every even coefficient from order 4 onward is nonzero](../ThreeBody/SpatialRadialLimitPositive.lean#L54). For any two selected orders, continuity gives a common neighborhood in which their nonzero signs persist. Order 0 is positive on the physical examples and order 2 is identically zero.

<details>
<summary>Why the sign argument works at arbitrarily high orders</summary>

Write $`F`$ for the formal radius, $`B`$ for its reciprocal and $`D=u\,d/du`$. The recurrence gives

```math
\begin{aligned} FB&=1,\\ D^2F+DF-2F&=-2B^2,\\ F_0=B_0&=1,\\ F_1=B_1&=0,\qquad F_2=-\tfrac12. \end{aligned}
```

The [coefficient relations](../ThreeBody/SpatialRadialLimitRelations.lean#L22) give $`F_n\le0`$ and $`B_n\ge0`$ for positive orders. Since $`B_2=1/2`$, the term $`-F_2 B_{n-2}`$ gives strict positivity of $`B_n`$ at every higher even order. The limiting reading at order $`n+4`$ is the coefficient of $`u^n`$ in $`F^2`$. For $`n\ne2`$ that coefficient is $`4B_n/((n+4)(n+1))`$. The exceptional coefficient at $`n=2`$ is $`-1`$.

</details>

Near this limit, [a family of physical data](../ThreeBody/SpatialSymmetryQueriesPatch.lean#L51) contains a symmetric center and an arc of asymmetric points. The endpoints are related by reversal and exchange of the partners. If the other reading is odd, its value changes sign between the endpoints or is already zero. We can choose a point on the arc where it vanishes.

### Why choosing the next order after the first answer still fails

The key is to **fix the first answer before using the second order**. The [scaling lemma](../ThreeBody/SpatialSymmetryQueriesStretch.lean#L73) changes each $`J_k`$ to $`A\ell^kJ_k`$. We can choose any positive $`A`$ and sufficiently small positive $`\ell`$, keeping gravity, the colliding pair and the first collision time fixed. The masses may change.

Two scale factors let us match two nonzero readings of the same respective signs. Zeros need no adjustment. If the first order is $`m`$, replacing $`\ell`$ by $`b\ell`$ and $`A`$ by $`A/b^m`$ keeps its answer fixed. It multiplies both second answers by the same factor. This lets us [realize both motions](../ThreeBody/SpatialSymmetryQueriesPair.lean#L78) with one common first answer depending only on $`m`$. The observer must then ask the same second question in both cases.

## Why the last measurement matters

Suppose we now know the masses and want the **whole trajectory**. [Six prescribed readings](SixNumbers.md#which-six) at orders 0, 3, 6, 8, 10 and 16 leave at most 24 possible motions. A sufficiently accurate measurement of size at one nearby ordinary time distinguishes all of them.

Could a seventh coefficient replace that last measurement? **For every mass list with at least two distinct masses, one set of six answers defeats every choice of seventh coefficient.** This statement concerns the specified six orders. It leaves open what a different seven-question strategy could do.

The proof [constructs four motions](../ThreeBody/SpatialParityDate.lean#L88) with identical answers to those six questions, positive energy and nonzero angular momentum. All four exist for all time. We can prescribe the time of the first collision.

| Two motions from the four | What agrees | What separates them |
| --- | --- | --- |
| Both reversible | Every odd coefficient is zero | Order 12 |
| Both asymmetric | Every even coefficient | Order 13 |

Ask for an odd order and the first pair remains tied. Ask for an even order and the second pair remains tied. Even **all** the coefficients of your chosen parity would leave a tie. The two pairs have different energies. The six readings alone [cannot decide time symmetry](../ThreeBody/SpatialParityComparison.lean#L70) either.

The proof uses an unequal colliding pair. First [choose two opposite directions](../ThreeBody/SpatialParityAxes.lean#L73) so the part of order 16 that distinguishes them vanishes. A sign change between squared cosines $`1/4`$ and $`1/3`$ gives the required direction. Next [adjust the velocities](../ThreeBody/SpatialParityVelocity.lean#L65) for a second pair of directions. This preserves the six readings while separating the two asymmetric motions at order 13. The [comparison with a nearby size observation](../ThreeBody/SpatialParitySeventh.lean#L86) holds on the same set of answers.

## Check the proofs

[Build the project](Verification.md) or run `lake build ThreeBody.SpatialParityComparison`. Save this as `Review.lean` and run `lake env lean Review.lean` from the project root.

```lean
import ThreeBody.SpatialParityComparison
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries
open Lift
#print OddTest.At
#print Similarity.Eligible
#print OddTest.Reflects
#print Mirror.Reversible
#print OddTest.Decides
#print OddTest.three
#check Mirror.iff_test
#print OddTest.Rivals
#check OddTest.rivals
#check OddTest.least
#print RadialLimit.limit
#check RadialLimit.nonvanishing
#print SymmetryQueries.target
#check SymmetryQueries.stretch
#check SymmetryQueries.points
#check SymmetryQueries.obstruction
#check SymmetryQueries.indistinguishable
#check SymmetryQueries.minimum
#print Parity.Case
#print Parity.Pattern
#print Parity.Quartet
#check Parity.four
#check Parity.each_parity
#check Parity.seventh
#check Parity.mixed_symmetry
#print axioms Parity.seventh
#print axioms Parity.mixed_symmetry
#print axioms Mirror.iff_test
#print axioms OddTest.rivals
#print axioms RadialLimit.nonvanishing
#print axioms SymmetryQueries.obstruction
#print axioms SymmetryQueries.minimum
```

[All checked declarations](AuditThreeNumbers.md) · [Time symmetry](Reversal.md) · [Six readings](SixNumbers.md) · [All results](../README.md#all-findings)
