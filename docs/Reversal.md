# Can you tell if the whole motion runs the same way backward?

[The test](#three-numbers) · [The proof](#how-the-test-reaches-the-whole-orbit) · [The last two cases](#why-order-19-matters) · [Lean](#check-the-proofs)

Imagine watching the three bodies until two meet. Now play the film backward from the collision. Could you turn the picture around, account for the motion of the camera and make every frame match what happens next?

**Three numbers answer that question.** They all come from the same graph of the system’s size. You don’t need the masses, the energy or the directions of motion to run the test.

With unknown masses, [three is the minimum](ThreeNumbers.md). Two coefficients can fail at any orders, even if we choose the second after learning the first answer.

## Three numbers

Here size means the moment of inertia $`I`$ about the center of mass. Write $`\tau`$ for the time when two bodies collide. Use the signed cube root of the time difference as a local clock, so the graph has an ordinary convergent power series.

```math
I(\tau+u^3)=\sum_{k\ge0}J_k u^k.
```

[Lean proves](../ThreeBody/SpatialTimeMirrorCheck.lean#L54) that the following statements are equivalent.

1. $`J_3=J_{13}=J_{15}=0`$.
2. [The size graph and its entire time interval](../ThreeBody/SpatialTimeMirrorCheck.lean#L61) are symmetric about the collision.
3. [The entire three-body motion](../ThreeBody/SpatialTimeMirrorOrbit.lean#L50) matches its reverse. One fixed rotation or reflection works for all time, together with a constant translation and a constant change of velocity. You may exchange names only among bodies of equal mass.

The third statement has a precise meaning. If $`q_i(t)`$ is the position of body $`i`$ at time $`t`$, the same $`O,x,v`$ and permutation $`\pi`$ work at every time in the motion.

```math
q_{\pi(i)}(2\tau-t)=Oq_i(t)+x+tv.
```

There is no need to assume a planar orbit or a motion that lasts forever. If the motion has an endpoint on one side, the symmetry requires a corresponding endpoint on the other. The theorem uses Newtonian point masses and the analytic continuation through binary collisions. It gives no rule for continuing past a triple collision.

**A simple way to rule out symmetry.** [The first number is the ordinary slope](../ThreeBody/SpaceFlyoutCoulombImpactKnownRate.lean#L51), $`J_3=I'(\tau)`$. If the three bodies as a group are still spreading out at the instant two of them meet, the film cannot match. A horizontal tangent leaves the other two numbers to check.

## How the test reaches the whole orbit

Reversing time replaces $`u`$ by $`-u`$. Every odd coefficient changes sign. In a general analytic function the first nonzero odd coefficient can occur arbitrarily late. Newton’s equations constrain the coefficients here.

* The [contact equations](../ThreeBody/SpatialTimeMirrorThree.lean#L50) imply that when the three numbers vanish, every odd coefficient through order 16 vanishes.
* [Start two films](../ThreeBody/SpatialTimeMirrorWindow.lean#L82) equally far from the collision, one on either side. Run both toward the meeting. Both start with separate bodies, have the same masses and energy and show the same coefficients through order 16.
* [At fixed energy those coefficients identify one orbit](../ThreeBody/SpatialTimeMirrorOrbit.lean#L67). The same change of frame and names works throughout the two maximal flights. Undoing the choice of starting times gives the reflection about $`\tau`$.

This argument applies even when the individual velocities at contact are singular. It compares ordinary starting states away from contact.

## Why order 19 matters

Suppose the masses and gravity are known, and the energy is unknown. [Order 20 always identifies one orbit](Twenty.md). **Order 19 already suffices for every motion that fails the symmetry test.** If two distinct motions still agree through 19, they have different energies and [both must be symmetric](../ThreeBody/SpatialTimeMirrorCheck.lean#L71). Symmetry alone does not guarantee an ambiguous record.

The sharp examples below each have three unequal masses. Two bodies in the mass ratio $`41:59`$ meet. The third is particularly heavy. The table gives its mass divided by the combined mass of that pair. Each interval contains a mass ratio for which the stated example exists.

| Third mass divided by pair mass | Size at the meeting | First coefficient that separates the two motions |
| --- | --- | --- |
| Between 81.040 and 81.041 | [Increasing](../ThreeBody/SpatialFixedDateSharp.lean#L52) | 19 |
| Between 59.269 and 59.270 | [Symmetric about contact](../ThreeBody/SpatialFixedDateSharp.lean#L68) | 20 |

For **any specified positive wait** until the first collision, the two alternatives in each row are complete motions for all time, with different negative energies and different nonzero angular momentum magnitudes. Each row uses one fixed mass list for every wait. The initial states change with the wait. [Exactly these two orbits](../ThreeBody/SpatialFixedDateDuo.lean#L83) fit the example’s coefficients through order 16. Each additional coefficient up to the one named in the table still leaves both possibilities.

In the increasing example, normalize the size at the collision to one. The [slope is between 0.225 and 0.226](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterSlopeWitness.lean#L53). The first difference in the size graphs has order $`19/3`$ in ordinary time. More precisely, [the quotient](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterSlopeDifference.lean#L52)

```math
\frac{I_1(t)-I_2(t)}{(t-\tau)|t-\tau|^{16/3}}
```

tends to the same nonzero constant from either side. That small difference is one reason exact identifiability alone gives no guarantee about noisy measurements.

## Can 17 ever be the minimum?

For an individual record, the next coefficient can matter. Here the question concerns **all motions with one specified mass list**. [Lean rules out 17 as the worst-case minimum](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrders.lean#L63). If any two distinct orbits agree through 16, one can [change their velocity data](../ThreeBody/SpaceFlyoutCoulombImpactKnownAdmits.lean#L94) to produce a pair for the same masses agreeing through 17. This construction may change the original record.

The possibilities are [16, 18, 19 and 20](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrders.lean#L75). [Requiring a first collision on a given date](../ThreeBody/SpatialFixedDateAdmits.lean#L85) leaves the minimum unchanged for every mass list. To check a proposed minimum between 16 and 19 one can test the [remaining scalar equations](../ThreeBody/SpaceFlyoutCoulombImpactKnownLevels.lean#L42) for each possible choice of pair. A physical solution with two energies is exactly the obstruction to uniqueness.

[All four possibilities occur](MassTest.md). For any three positive rational masses, the [calculator](MassTest.md#try-the-calculator) evaluates the test with exact arithmetic.

The table gives two examples. [A second mass near 95.4551843 times the lighter pair combined also needs order 20](ThreeRatios.md#the-split-41-to-59). For the split 41 to 59 these are the only three choices requiring order 19 or 20.

## Check the proofs

Save the following as `Review.lean` in the project root.

```lean
import ThreeBody.SpatialTimeMirrorCheck
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries
open Lift
#print Mirror.Test
#print Mirror.Reversible
#check Mirror.iff_test
#check Mirror.iff_trace
#check Mirror.both
#check Mirror.nineteen
#check Resolution.third_row
#check Resolution.asymmetry
#print Resolution.Suffices
#print Resolution.Exceptional
#check Resolution.fixed_test
#check Resolution.no_seventeen
#check Resolution.mass_list
#print Dates.First
#print Dates.Tie
#check Dates.first_iff
#print Dates.Passage
#print Dates.Duo
#check Dates.Duo.exhausts
#check Dates.rising
#check Dates.stationary
#check Program.ProofBox.Cluster.Slope.exactly_nineteen
#check Program.ProofBox.Cluster.Slope.moving_sharp
#print axioms Mirror.iff_test
#print axioms Mirror.both
#print axioms Mirror.nineteen
#print axioms Resolution.mass_list
#print axioms Dates.first_iff
#print axioms Dates.rising
#print axioms Dates.stationary
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialTimeMirrorCheck
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialTimeMirrorCheck
```

Two optional [arithmetic checks](../checks/README.md) use only the Python standard library.

```sh
python3 -B checks/research/impact_slope.py
python3 -B checks/research/impact_slope_newton.py
```

The [first script](../checks/research/impact_slope.py) checks the interval certificate for the increasing example and compares the generated Lean data with the repository. The [second](../checks/research/impact_slope_newton.py) recomputes the coefficients for both examples directly from Newton’s equations at rational points near the roots. Lean proves exact agreement and separation at the roots. The [negative controls](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterSlopeControls.lean#L60) check that specific changes to the certificate fail.

[All audited declarations](AuditReversal.md) · [Order 20](Twenty.md) · [Counting measurements](NineNumbers.md) · [The full index](ProofIndex.md)
