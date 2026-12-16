# What one collision reveals when we know the masses

[Result](#how-much-do-we-have-to-measure) · [When 16 works](#a-test-using-just-the-masses) · [Proof](#why-the-last-tie-has-to-break) · [Lean](#check-the-proofs)

Two of the three bodies meet. An instrument records a single number that measures how spread out the system is. You know the three masses and the strength of gravity. Nobody tells you which two bodies collided, how much energy the system has or how it was moving.

**The shape of that one graph near the collision identifies all three trajectories.** [Lean proves exactly how far the calculation has to go](../ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61). Order 20 always works. For some masses order 19 still leaves two answers.

## How much do we have to measure?

The instrument measures the moment of inertia $`I`$ about the center of mass. At the collision time $`\tau`$, ordinary derivatives can blow up. To zoom in, set $`t=\tau+u^3`$. The graph now has a [convergent expansion](../ThreeBody/SpaceFlyoutCoulombImpactPhysicalChart.lean#L65).

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots
```

Order 20 means knowing the coefficients from $`J_0`$ to $`J_{20}`$ exactly. Each coefficient is a derivative in $`u`$ at zero divided by a factorial. Measuring the size at 21 different times would give different information.

| Information available at the collision | What is guaranteed |
| --- | --- |
| [Through order 8](MoreOrbits.md#what-we-gain-by-weighing-the-bodies) | At most two energies |
| [Through order 16](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesCover.lean#L54) | At most two complete motions |
| [Through order 19](MoreOrbits.md#two-motions-with-the-same-three-masses) | Two still fit one particular record |
| [Through order 20](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L59) | Just one motion for every mass triple |

The order-20 proof can [skip order 19](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L44). The inputs through order 16 and the three numbers $`J_{17},J_{18},J_{20}`$ suffice.

**Exactly when does 16 work?** [A threshold for each unequal split](Thresholds.md#all-positive-masses) separates 16 from the longer records. With equal lighter masses, 16 always works. The smallest heavy-to-pair ratio where 16 can fail is [about 11.70129](CriticalMass.md#the-cutoff).

**How often is the full order needed?** Hold the two lighter masses fixed. [At most two choices for the heaviest mass require 20](ThreeRatios.md) and at most one needs 19. There are exactly two and one, respectively, when the two lighter masses are 41 and 59. [Two cutoffs](LightSplit.md#the-count) give the exact count for every pair.

When does the extra order matter? [Only orbits symmetric about the collision](Reversal.md) can still be ambiguous at order 19. Three coefficients decide that symmetry. A separate [example with an increasing size graph](Reversal.md#why-order-19-matters) first becomes unique at 19.

**What counts as one motion?** The collision date is the same in both records. A common translation, constant drift, rotation or reflection changes the coordinates without affecting the measurement. Equal masses may also exchange names once for the whole motion. With these conventions the theorem identifies [the initial positions and velocities](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L66), [the entire paths and their time domains](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L59). All three names stay fixed [when the masses differ](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L71).

The paths follow Newton's equations in three dimensions with [continuation through a binary collision](../ThreeBody/SpatialFlight.lean#L26). This works at any binary collision, including a later one. A collision of all three bodies still ends the motion covered by the theorem.

## A test using just the masses

[The calculator](MassTest.md#try-the-calculator) finds the least sufficient order for any list of positive rational masses. For arbitrary real masses [one polynomial and tests at its real roots](MassTest.md#how-the-test-works) settle the question. Here is a quick sufficient condition that requires no root calculations.

If you can also take an ordinary size reading near the collision, [six exact coefficients followed by that one reading](SixNumbers.md) suffice. The required precision depends on the mass list and the observed record.

Start with the heaviest body. If it weighs at most **11 times the other two combined**, order 16 always works. It also works if the two lighter masses are equal, however heavy the third body is. In [this range](../ThreeBody/SpaceFlyoutCoulombImpactKnownLabels.lean#L42) 16 is [the smallest order that works for every collision](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L107) with those masses.

* For masses 3, 4 and 5, the largest mass is 5. The other two add to 7. The bound is 77, so order 16 is enough.
* For 1, 1 and 100, the smaller two are equal. Again order 16 is enough.
* For 1, 2 and 100, the simple test gives no answer at order 16. Order 20 works.

Those examples illustrate a sufficient test. If the unusually heavy body takes part in the collision, the obstruction is absent there too. The [possible obstruction](../ThreeBody/SpaceFlyoutCoulombImpactKnownScale.lean#L63) requires that the heavy body stay apart while the two unequal lighter ones collide.

## Why the last tie has to break

1. **Reduce the problem to energy.** With the masses and gravity known, the low orders give [a quadratic equation for the energy](MoreOrbits.md#what-we-gain-by-weighing-the-bodies). If two solutions have the same energy and agree through 16, [their entire motions agree](AnyContact.md). Only the two different roots could leave a tie.
2. **Work out how a tie could happen.** The energy of the colliding pair, after a change of units, enters one coefficient as a square. Its [two possible signs](../ThreeBody/SpaceFlyoutCoulombImpactKnownMatch.lean#L73) force different approach angles. The [mass and angle inequalities](../ThreeBody/SpaceFlyoutCoulombImpactKnownScale.lean#L42) leave only the heavy-body case above, with both approaches close to perpendicular.
3. **Rule out the remaining ties.** Substitute those two signs into the later coefficients. [Seven equalities](../ThreeBody/SpaceFlyoutCoulombImpactKnownExclusion.lean#L54) would have to hold at once. Polynomial inequalities, including a [positivity check](../ThreeBody/SpaceFlyoutCoulombImpactKnownWideP.lean#L160), restrict any candidate to [a bounded region](../ThreeBody/SpaceFlyoutCoulombImpactKnownLocation.lean#L78). Lean divides the remaining region into [291 boxes](../ThreeBody/SpaceFlyoutCoulombImpactKnownBoxes.lean#L304) and proves that every one fails at least one necessary condition. Each check covers every real point in its box, including the boundary.
4. **Check that 20 really is necessary.** In [the example that survives through 19](MoreOrbits.md#two-motions-with-the-same-three-masses), the two lighter masses are in the ratio 41 to 59. The heavy body weighs about 59.27 times as much as the pair combined. Both total energies are negative and they differ. The first difference in the recorded graph appears at order 20.

The result answers an identification question. It doesn't tell us how to estimate a twentieth coefficient from noisy data, how to compute the orbit efficiently or whether a specified launch will ever have a collision. [If the masses are unknown](HiddenEnergy.md), even order 25 can leave the sign of the energy undecided.

## Check the proofs

Start with [the exact uniform cutoff](../ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61). It quantifies over all positive mass triples at any chosen positive gravitational constant. Each comparison keeps that triple fixed. For the upper bound, inspect [the physical comparison](../ThreeBody/SpaceFlyoutCoulombImpactKnownPhysical.lean#L84) and [the exclusion](../ThreeBody/SpaceFlyoutCoulombImpactKnownExclusion.lean#L54). For the lower bound, inspect [the two launches](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownExact.lean#L71).

Save this as `Review.lean` in the [repository root](../README.md).

```lean
import ThreeBody.SpaceFlyoutCoulombImpactKnownSharp
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries.Resolution
#print Impact.FixedOrbit
#print Extra
#print Outlier
#print SixteenRange
#check Frame.impossible
#check energy_test
#check twenty_energy
#check sparse_orbit
#check twenty_orbit
#check twenty_start
#check twenty_named
#print Suffices
#check sixteen_iff
#print UniformOrder
#check worst_masses
#check sharp
#check minimum
#print axioms Frame.impossible
#print axioms sparse_orbit
#print axioms twenty_orbit
#print axioms twenty_start
#print axioms sixteen_iff
#print axioms sharp
#print axioms minimum
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpaceFlyoutCoulombImpactKnownSharp
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpaceFlyoutCoulombImpactKnownSharp
```

The optional [second calculation](../checks/README.md#the-order-20-cutoff) uses exact fractions and a different order of subdivision. It keeps the known pair when it omits the last test and rejects it when order 20 is included. The Lean proof has no Python dependency.

[All audited declarations](AuditTwenty.md) · [Other measurements](Measurements.md) · [Related work](References.md)
