# How many derivatives are necessary?

[Changing angle](#when-the-angle-is-changing) · [Equal partners](#when-the-colliding-bodies-have-equal-mass) · [Lean](#check-the-proofs) · [Audit](AuditSharpAngles.md)

Two bodies collide and a third passes nearby. You see one graph showing how spread out the three are. How much detail do you need to identify their motion? The answer depends on what else you know.

These are **least orders**. In each row there is a proof that the stated order always works under the listed assumptions, and an example where the previous order fails.

| Known information at a binary collision | What you want to find | Least order |
| --- | --- | ---: |
| Energy and angular momentum magnitude. The squared cosine is changing. | Whole orbit | [17](../ThreeBody/SpatialSplitSharp.lean#L51) |
| Same, with squared cosine at least one third | Whole orbit | [15](../ThreeBody/SpatialSplitFifteen.lean#L80) |
| Masses and gravity. The colliding masses are equal. | Energy | [12 or 14](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L81) |
| Same equal partners, with no energy supplied | Whole orbit | [16](../ThreeBody/SpatialSplitEqual.lean#L50) |

The graph is the moment of inertia $`I(t)`$ about the center of mass. At a collision at $`\tau`$, order $`n`$ means the value and first $`n`$ derivatives of $`I(\tau+u^3)`$ at $`u=0`$. Let $`J_n`$ denote the derivative divided by $`n!`$. All measurements here are exact.

The whole orbit includes the initial positions and velocities and the maximal motion with binary collisions regularized. [Changes of frame, labels and the choice of scale](AngleTest.md#what-counts-as-one-orbit) are accounted for. The two orbits being compared must both exist on the date in question. For the energy test alone, the two records may even be centered on different dates.

## When the angle is changing

The angle $`\theta`$ is between the limiting direction of the colliding pair and the line from their center of mass to the third body. Use the rate of $`\cos^2\theta`$ in **ordinary time**. The [angle test](AngleTest.md#the-six-coefficients) computes whether that rate is zero and which side of one third the squared cosine lies on.

### Why order 16 can miss a difference

Here is a pair of systems in which the angle is changing. Compare the mass of the colliding pair to that of the third body.

| Measurement | First system | Second system |
| --- | ---: | ---: |
| Pair mass divided by third mass | 1.982247 | 0.908638 |
| Squared cosine | 1/4 | 7/25 |
| Size at collision | 1 | 1 |
| Size slope in ordinary time | 2 | 2 |
| Centered energy | 0.182108 | 0.182108 |

The decimals illustrate one choice of parameters. In the [exact construction](../ThreeBody/SpatialSplitNumbers.lean#L54) set $`p=1`$, $`u=1/10`$ and $`a=0`$. The code uses `u` for a velocity component. In the next formula we write it as $`v`$ to distinguish it from the clock variable.

The systems have exactly the same energy and angular momentum vector. With **only the size record** there are [exactly two possible orbits through order 16 and one for each order-17 record](../ThreeBody/SpatialSplitFree.lean#L80). The difference is about $`-0.000123691`$ at coefficient 17.

This example belongs to a family. Let $`H`$ be the third body's gravitational strength divided by the cube of its distance from the pair in the first system. Let $`\Lambda=J_4`$. Throughout the family, $`H,\Lambda>0`$. The first difference is [exactly](../ThreeBody/SpatialSplitHigh.lean#L54)

```math
J_{17}^{(1)}-J_{17}^{(2)}
=-\frac{10017}{218416}H\Lambda v.
```

We can choose any nonzero $`v`$ with $`|v|\le1/10`$. The lower-order coefficients still agree. The gap at order 17 can therefore be arbitrarily small. A measurement with a fixed error margin can miss it.

[The lower bound holds at every prescribed energy and size slope](../ThreeBody/SpatialSplitFree.lean#L55), including zero. In that version we supply the two conserved quantities when counting possibilities. The two triples use the same positive gravitational constant, which we can choose. For every sufficiently short time to first collision both motions can start with all three bodies separate. They have nonzero angular momentum and exist for all time with binary collisions regularized.

### Why 14 can fail above one third

Keep all the masses fixed. Let the two colliding masses be unequal. Choose the ray along which they approach so that $`\cos^2\theta=3/5`$. Now reverse that ray. The [third angular term](../ThreeBody/SpaceFlyoutCoulombImpactRowReadings.lean#L37) contains the factor $`5\cos^3\theta-3\cos\theta`$. It vanishes in both directions. Its rate can still distinguish them.

The [two motions agree through order 14](../ThreeBody/SpatialSplitCross.lean#L80) and [differ at 15](../ThreeBody/SpatialSplitCross.lean#L95). This works for **every** unequal colliding pair, every positive third mass and [every energy and size slope](../ThreeBody/SpatialSplitFifteen.lean#L60). The upper bound at 15 already holds [at equality with one third](../ThreeBody/SpatialSweepTest.lean#L68). The example proves the sharp order for the range as a whole.

### When the graph alone suffices

The [physical sign condition](../ThreeBody/SpatialDoubleFree.lean#L41) requires nonzero size slope and either the specified energy test or zero limiting internal energy for the pair. For actual collisions satisfying it, competitors need only match the size graph. They can have arbitrary positive masses, gravity and conserved quantities. The least uniform orders remain [17](../ThreeBody/SpatialSplitSharp.lean#L69) and [15 in the upper range](../ThreeBody/SpatialSplitFifteen.lean#L95).

When the squared cosine is stationary, [two motions can agree through order 23](LongMatch.md) even with both conserved quantities given.

## When the colliding bodies have equal mass

Suppose all masses and gravity are known. Label the third body A and the colliding bodies B and C. Here $`m_B=m_C`$. A competing motion with the same masses may involve a different pair.

* If A weighs **at most eleven times** as much as B and C combined, the least order that determines energy is **12**.
* If A weighs **more than eleven times** their combined mass, the least order is **14**.

For B and C of mass one each, a third body of mass 22 belongs to the first case. At mass 23, order 13 can leave two distinct positive energies.

### Where eleven comes from

[The eighth coefficient](CollisionData.md#a-test-for-any-record-through-order-20) determines the square of a number $`a`$ proportional to the pair’s limiting internal energy. The sign can matter for the total energy. Suppose two choices with opposite signs still fit at order 12. Write $`g=G(m_A+m_B+m_C)/R^3`$ and $`h=Gm_A/R^3`$, where $`R`$ is the distance to A. Let $`z_1,z_2`$ be the cosines in the two systems. The [comparison at orders 6, 10 and 12](../ThreeBody/SpaceFlyoutCoulombImpactEnergySigns.lean#L39) forces

```math
11g+18h(z_1^2+z_2^2)=12h.
```

The two squares must be different. Their sum is therefore positive, which forces $`11g<12h`$. Cancelling common factors gives $`11(m_B+m_C)<m_A`$. This explains the strict threshold.

[Order 14 eliminates the opposite sign](../ThreeBody/SpaceFlyoutCoulombImpactEnergySigns.lean#L60) even then. [Actual motions with different positive energies](../ThreeBody/SpaceFlyoutCoulombImpactEnergyBuild.lean#L39) show that [11 can fail in every case](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L52) and [13 can fail above the threshold](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L59).

Once the total energy is known, [order 16 identifies the whole orbit](AnyContact.md). [The proof that 15 can fail](SharpOrders.md#when-the-masses-are-known) already includes every equal-partner mass triple. Together these give the [two different thresholds for energy and motion](../ThreeBody/SpatialSplitEqual.lean#L67).

With unequal colliding bodies, known masses and gravity, [a pair can agree through 19](MoreOrbits.md#two-motions-with-the-same-three-masses) if we have no energy measurement. [Order 20 always resolves the ambiguity](Twenty.md). [That last ambiguity requires symmetry in time](Reversal.md).

The right angle is special at orders 14 and 15. When it hides a direction of motion, [the possible sixteenth coefficients fill an interval](FreeDirection.md#why-a-direction-can-disappear). At order 15 this requires a compatible pair of equal masses.

## Check the proofs

Run `lake build ThreeBody.SpatialSplitEqual` with the [pinned toolchain](Verification.md). Save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpatialSplitEqual
open ThreeBody.Space.Tidal
open LongRange.Impact
open ContactSeries
open Lift
#print Double.Trial.Identified
#print TurningRay.Witness
#check TurningRay.any_energy
#check TurningRay.graph_only
#check TurningRay.sharp
#check TurningRay.sharp_free
#check Crossing.any_energy
#check Crossing.sharp
#check Crossing.sharp_free
#print PairEnergy.Sufficient
#print PairEnergy.OrbitOrder
#check PairEnergy.both
#print axioms TurningRay.sharp
#print axioms TurningRay.graph_only
#print axioms Crossing.sharp
#print axioms PairEnergy.both
```

For the precise assumptions, compare [the allowed rival motions](../ThreeBody/SpatialDoubleTrial.lean#L40), [the two moving-angle examples](../ThreeBody/SpatialSplitFlight.lean#L47), [the reversed rays](../ThreeBody/SpatialSplitOpposed.lean#L69) and [the energy comparison](../ThreeBody/SpaceFlyoutCoulombImpactEnergyOrbit.lean#L55). All new declarations appear in the [audit](AuditSharpAngles.md).
