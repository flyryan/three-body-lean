# What a collision reveals about the masses

[Two-contact theorem](../ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L75) · [Worked example](#two-different-pairs) · [Initial readings](#measurements-away-from-contact) · [Check in Lean](#check-in-lean) · [Audit](AuditImpactRecord.md)

Suppose you can see only a graph of the system’s size, its moment of inertia about the center of mass. The positions of the individual bodies are hidden. Could you tell which bodies collided, or how much they weigh?

**In one example, two short stretches of this graph identify all three masses without a known total.** They also tell us which mass stayed out of each collision and give the total energy and the magnitude of the angular momentum.

A stretch of graph means the exact function on an interval around a collision. It contains far more information than a single reading of the size at that time. The proof extracts particular limits from it.

## Two different pairs

Take [three bodies on a line](../ThreeBody/SpaceFlyoutCoulombImpactRunInput.lean#L40) with the gravitational constant set to one. At time zero the middle body moves to the right at speed 100.

| Body | Mass | Position | Velocity |
|---|---:|---:|---:|
| A | 32 | −2 | 0 |
| B | 8 | 0 | 100 |
| C | 1 | 1 | 0 |

[Lean proves](../ThreeBody/SpaceFlyoutCoulombImpactRunOrbit.lean#L94) that this motion exists for all real times under the [binary continuation rule](Spatial.md). It includes the following two contacts. The bounds are part of the theorem. The approximate times come from a [separate numerical calculation](#independent-numerical-check).

| Pair | Lean time bound | Numerical time |
|---|---|---:|
| A and B | −0.02 ≤ t < 0 | −0.01980308 |
| B and C | 0 < t ≤ 0.01 | 0.00994972 |

The first pair leaves mass 1 outside. The second leaves mass 32 outside. The moment of inertia is at most 360/41 at the earlier contact. At the later contact it exceeds 1320/41 and is increasing. These inequalities are enough for the [inverse calculation](../ThreeBody/SpaceFlyoutCoulombImpactRunOrbit.lean#L72).

Any other physical motion with the same gravity and the same size graph near those two times must have the masses 32, 8 and 1. The mass **8** must participate in both contacts. The total energy is $`1320000/41-440/3`$ and the angular momentum is zero. The competing bodies need not be assumed to lie on a line. Their names are arbitrary.

## What the general theorem requires

Use three positive point masses in space. The time and size units are fixed. A binary contact means that two bodies coincide while the third remains apart. The **outside mass** is the mass of that third body. Equal masses cannot be distinguished by name.

* **Known masses and gravity, energy unknown.** At [any one binary collision](Twenty.md), order 20 identifies the entire orbit. This is the least order that works for every choice of the three masses.
* **Known masses, gravity and energy.** At [any one binary collision](AnyContact.md), the derivatives through degree 16 in a cubic clock determine the entire motion in space. This [order is optimal](SharpOrders.md#when-the-masses-are-known).
* **Two ranges of collision angles.** The [fourth angular polynomial](SharpOrders.md#two-ranges-of-angles) provides a test for recovering the whole orbit and masses when that information is missing.
* **No extra data.** At any binary collision, [at most 120 orbits fit through order 16](FiniteOrbits.md). This includes cases where the size graph has zero slope and neither energy nor angular momentum is known.
* **One order earlier.** [The two-sign test](FreeDirection.md) separates a finite list from a continuous range of possibilities for the next coefficient.
* **Choose the orders.** [Nine fixed coefficients](NineNumbers.md) suffice for a finite list. Eight can fail even if we know the date of the first collision.
* **All angles with unknown masses.** With energy and angular momentum known, [the order-16 data leave at most two possible orbits](TwoOrbits.md). The bound is attained.
* **Resolving a tie.** Given both conserved quantities, [the next derivative separates two orbits](AngleTest.md) exactly when the squared cosine of the angle at collision has nonzero rate. [Order 17 is sharp](SharpAngles.md).
* **Testing the input.** [Eleven real numbers](AllOrders.md#could-any-collision-produce-these-numbers) determine which collision records are physically possible at any order. Examples with [19](CollisionData.md) and [23](LongMatch.md) matching orders give exactly two orbits with the supplied conserved quantities.
* **Known masses and gravity.** One contact gives the [outside mass and the magnitude of angular momentum](../ThreeBody/SpaceFlyoutCoulombImpactSingle.lean#L60) if energy is known. Knowing the magnitude instead gives the [energy](../ThreeBody/SpaceFlyoutCoulombImpactSingle.lean#L71). At [two contacts with different sizes](../ThreeBody/SpaceFlyoutCoulombImpactDouble.lean#L37) both are recovered, even if the same pair meets twice. If the colliding bodies have equal mass, [energy and the orbit follow from a single contact](SharpAngles.md#when-the-colliding-bodies-have-equal-mass).
* **Unknown masses, known gravity.** If the outside masses differ and at least one contact has nonzero slope on the size graph, [two contacts determine all three masses](../ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L75). Neither the total mass nor the identity of either pair is an input. Different sizes at the two contacts also give the energy and angular momentum magnitude.
* **Three distinct outside masses.** [Three contacts then recover all three masses](../ThreeBody/SpaceFlyoutCoulombImpactSurvey.lean#L77) at known gravity without a slope condition. If two of the sizes differ, [the energy and angular momentum magnitude follow](../ThreeBody/SpaceFlyoutCoulombImpactLabelsThree.lean#L73). This part is conditional on the three types of contact occurring.
* **Gravity may differ.** Under the two-contact hypotheses the [mass lists must be proportional](../ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L49). If the competing gravity is $`G'`$, its masses have a common scale factor $`r>0`$ with $`(G')^2r^5=G^2`$. The energy and angular momentum comparison at different sizes still holds.

A [test on the graph itself](../ThreeBody/SpaceFlyoutCoulombImpactMixed.lean#L75) characterizes the two-contact hypothesis. The two size records need only agree locally around each specified contact. The competing motion must exist at both times.

For a [physical example of the scaling](SameMotion.md#a-different-ambiguity-for-a-single-size-graph), doubling every length and velocity, dividing each mass by four and multiplying gravity by 32 preserves the entire size graph.

## Why contact is informative

Write $`I(t)`$ for the moment of inertia and $`S(t)=I''(t)/2`$ away from contact. The positions and $`I`$ have finite limits. The second derivative grows without bound as the separation of the colliding pair goes to zero. This divergence has a measurable coefficient.

Suppose masses $`b,c`$ meet at $`\tau`$, with mass $`a`$ outside. Put $`u=t-\tau`$. The first [two limits](../ThreeBody/SpaceFlyoutCoulombImpactFinite.lean#L36) are

```math
\begin{aligned}\eta&=\lim_{t\to\tau}u^2 S^3=\frac{2G^2(bc)^3}{9(b+c)},\\ \beta&=\lim_{t\to\tau}\frac{(u^2 S^3-\eta)S}{3\eta}.\end{aligned}
```

The leading coefficient increases strictly with either mass in the colliding pair. At fixed masses it identifies the outside mass. For unknown masses, a second contact gives a second coefficient of the same form.

Write $`I_0=I(\tau)`$, $`d=I'(\tau)/2`$, $`E`$ for total internal energy, $`J`$ for angular momentum about the center of mass, and $`T=a+b+c`$. Define

```math
\omega=GT\left(\frac{a(b+c)}{T}\right)^{3/2}.
```

The [balance at contact](../ThreeBody/SpaceFlyoutCoulombImpactRecord.lean#L64) is

```math
\begin{aligned}10I_0\beta-d^2={}&18EI_0+\|J\|^2\\&+8\omega\sqrt{I_0}.\end{aligned}
```

Once the masses are known, two different values of $`I_0`$ give two linear equations for $`E`$ and $`\|J\|^2`$.

### Where the third mass comes from

The next [two limits](../ThreeBody/SpaceFlyoutCoulombImpactCubic.lean#L36) use $`L=S-\beta`$ and $`B=(u^2L^3/\eta-1)L^2`$.

```math
\begin{aligned}\delta&=\lim_{t\to\tau} B,\\ \gamma&=\lim_{t\to\tau}\frac{B-\delta}{3uL} =-\frac{\omega d}{I_0^{3/2}}.\end{aligned}
```

When $`d\ne 0`$ this gives $`\omega`$ directly. Let $`\eta_1`$ and $`\eta_2`$ correspond to the two outside masses $`a,b`$ in that order. Take $`\omega`$ from the first contact. With $`x=a/c`$ and $`y=b/c`$ the [third equation](../ThreeBody/SpaceFlyoutCoulombImpactCalibrationTwo.lean#L45) becomes

```math
\frac{2\omega^2}{9\eta_2}=(1+y)^2\left(1+\frac{xy}{1+x+y}\right).
```

Try increasing $`c`$ while holding both leading coefficients fixed. Each of $`a,b`$ must decrease, so both ratios decrease. The right side strictly decreases while the left side is fixed. This proves [uniqueness](../ThreeBody/SpaceFlyoutCoulombImpactCalibrationTwo.lean#L71). The physical launch supplies existence.

## What one late contact can tell us

At one contact of nonzero slope, the [local calculation](../ThreeBody/SpaceFlyoutCoulombImpactAmbiguity.lean#L88) leaves at most two candidates for the energy and squared angular momentum. The sign of the pair’s internal energy is the issue. Sometimes the other choice would make the square of the angular momentum negative. Then [only one candidate survives](../ThreeBody/SpaceFlyoutCoulombImpactLate.lean#L42).

Suppose one body eventually recedes at least linearly while the other two stay a bounded distance apart and collide arbitrarily late. [Every sufficiently late contact](../ThreeBody/SpaceFlyoutCoulombImpactOneLate.lean#L49) passes this test. In the example with three unit masses, one such observation identifies the energy and zero angular momentum. With gravity $`245/968`$, [all three masses must be one](../ThreeBody/SpaceFlyoutCoulombImpactBlindExample.lean#L66). No total mass is needed. [Seven local quantities](LateWeights.md#the-seven-quantities) suffice for this inference. In this particular example [any positive-time contact](OneGraph.md#an-observation-window-you-can-predict) identifies the entire motion, including the first.

## Measurements away from contact

For any pair of launches from distinct positions the [finite comparison theorem](FiniteRecord.md) relates measurements at the start to the whole size record. [A single finite order](../ThreeBody/SpatialSignalTests.lean#L33) works for both examples here.

* In the [32, 8, 1 example](../ThreeBody/SpatialSignalImpact.lean#L22), a competing ordinary launch at the same gravity that matches the starting value of $`I`$ and enough derivatives must have the same lifetime, masses up to relabelling, outside masses at both contacts, energy and angular momentum magnitude.
* In the [unit-mass example](LateWeights.md#an-example-with-no-total-mass-supplied), the same finite comparison fixes all three masses at known gravity. It even identifies [the whole motion](../ThreeBody/SpatialSignalIdentified.lean#L64), with the usual freedom to choose labels and a reference frame. [The full graph theorem](OneGraph.md#what-the-theorem-says) applies to recurrent colliding pairs during escape with arbitrary positive masses.
* In the [unequal-mass example](AxialContact.md#three-different-masses), any positive-time collision of the pair identifies the masses and motion from eight exact measurements.

The same conclusions hold from matching size readings at distinct times accumulating at any shared interior instant. That instant can itself be a collision. The theorem leaves the necessary derivative order unspecified. It gives no error tolerance for a short sequence of noisy samples.

## Check in Lean

Run `lake build ThreeBody.SpatialSignalImpact` from the repository root. Save the following as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialSignalImpact
open ThreeBody.Space.Tidal.LongRange.Impact

#print Excluded
#print Ordered
#print OneTest
#print Shuttle.Reads
#print Readings
#check one
#check two
#check two_masses
#check survey_iff
#check Survey.constants
#check example_one
#check uniform_order
#check two_from_readings
#print axioms Shuttle.mixed_example
#print axioms shuttle_readings
#print axioms repeated_readings
```

`Shuttle.mixed_example` proves existence and the local inverse result together. `uniform_order` supplies the common hypothesis of `shuttle_readings` and `repeated_readings`. The [audit](AuditImpactRecord.md) lists the declarations.

## Independent numerical check

Use Python 3.12 with [python-flint 0.9.0](../checks/requirements.txt). From the repository root run

```sh
python3.12 -B checks/research/collision_readout.py
```

The [script](../checks/research/collision_readout.py) uses interval arithmetic in a coordinate that stays regular at the collision. It brackets contact from each side, checks conserved quantities, repeats the integration with different steps and polynomial orders, and compares the limits with nearby samples. The runs with orders 158 and 152 gave overlapping time intervals for both contacts. This check is separate from the Lean proof. The more precise decimal times in the script’s output are numerical results.
