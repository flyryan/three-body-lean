# What can one measurement reveal about three bodies?

[Project](../README.md) · [Measurements in Lean](Measurements.md) · [Run the checks](../checks/README.md#recovering-motion-from-size) · [Mathematical drafts](drafts/README.md#reading-the-motion-from-its-size)

Imagine a recording with just one number at each instant. Take each body’s distance from the center of mass, square it, multiply by the body’s mass and add the three results. That number is the **moment of inertia** $`I(t)`$. It measures spread. It does not record which way the triangle faces.

How much of the motion does that number reveal? The answer depends on the quality of the record. Even if the observer does not know the masses, the instrument still has to supply the *mass-weighted* quantity. The reconstruction arguments about individual launches below use exact data in known units.

## Comparing two whole graphs

**Lean proof.** At any time when both systems have three distinct positions, compare the value of $`I`$ and its derivatives through order $`N`$. [One finite order works for every pair of launches](FiniteRecord.md). Agreement fixes the entire size graph, every binary collision date and the full interval of existence, even for systems with different masses. The smallest such order is unknown. The question of recovering the individual bodies comes later.

[One comparison covers ordinary times and binary collisions](AllOrders.md) with a common choice of clock.

There is a sharper answer when we measure the distances separately and keep the masses and gravity fixed. [Five derivatives of each distance](SideRecord.md) plus the lengths themselves suffice. If any two sides have different lengths at the start, three derivatives suffice.

If the masses are unknown, measuring each side separately also allows a [six-reading mass test at release from rest](SixReadings.md). It requires a triangle with positive area and at least two different side lengths.

[The identification theorem](SameMotion.md) distinguishes the actual motions behind the three graphs. For the single size graph, if gravity is unknown a [continuous scaling](SameMotion.md#a-different-ambiguity-for-a-single-size-graph) preserves even the complete record.

## The seven types of final motion

If the motion lasts forever and the masses are known, [the growth of this one number](FinalMotion.md) distinguishes all seven long-term outcomes. It can reveal the mass of an escaping body even if the other pair also separates. [Lean checks the full equivalence](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105). This uses limits of the record and leaves open the detailed history of the triangle.

The same classification follows from [one whole number at each integer time](SizeSamples.md). A different test uses [two intervals](EnergyRecord.md) to identify the energy and, in certain escaping systems, the repeating pattern of the separation multiplied by the square root of the reduced mass. It allows drift in the measurement.

**Lean proof.** In [both right triangles](Weigh.md#three-tests), knowing the total mass and gravity lets us identify the three masses up to a swap within the pair. This also gives the actual limiting distance pattern in physical units. The [general comparison](Weigh.md#what-makes-the-late-record-informative) allows an unknown linear drift and an offset.

## Identifying a launch that ends in direct collapse

Suppose we know the starting triangle, masses and center motion, and that all three bodies will meet without first lining up. In this class of motions, [the first two derivatives of size squared](Measurements.md#two-derivatives-at-the-start-of-a-direct-collapse) pick out **at most one** set of starting velocities and one collision time. The first derivative gives the rate of shrinkage and the second determines the energy.

The restriction to direct collapse is important. Matching those two numbers alone cannot establish that an arbitrary motion will collapse.

## One number every six time units

Imagine taking just one reading of the system’s size at times **1, 7, 13, 19** and so on. Give the reading one of three labels according to which interval contains it. In this example, the endpoints are excluded.

| Label | Range of the reading |
| --- | --- |
| 1 | 1.1306 to 1.1310 |
| 2 | 1.1339 to 1.1343 |
| 3 | 1.1372 to 1.1376 |

**Research draft.** For [one choice of unequal masses and positions](drafts/inertia_alphabet.md), changing the exact starting velocities alone would let these labels follow any infinite sequence. For example, **3 1 1 2** would mean a high reading, two low ones and a middle one. The energy and angular momentum stay fixed across all the choices.

The draft builds on [prescribed lineups](LineupSequences.md#could-we-keep-the-starting-triangle-fixed). Different crossings take slightly different amounts of time. The construction uses two additional crossings per reading to keep the clock on schedule. The [calculation](../checks/README.md#checking-prescribed-lineups) checks the local times, the size ranges and the arithmetic of the clock adjustment. The argument that this schedule can continue indefinitely still needs review.

**Why it matters for prediction.** Two launches could agree to many decimal places and still give different readings much later. The draft proposes that the number of input digits needed in the worst case grows in proportion to the number of readings, even at a fixed accuracy. A [separate finite version](drafts/inertia_alphabet.md#precision-complexity-and-rational-finite-records) uses rational velocities for a nearby choice of fixed parameters and guarantees the readings only through the requested time.

## How many derivatives might be enough more generally?

Here the goal is to recover **the state of the system**, a stronger demand than comparing two size records.

**Research drafts.** Start at a time when no two bodies coincide. Include $`I`$ itself and every derivative up to the stated order. An entry of 7 means eight exact numbers, from $`I`$ through its seventh derivative.

| Additional information | Plane | Space |
| --- | ---: | ---: |
| Known masses | 7 | 9 |
| Known masses and either energy or squared angular momentum | 6 | 8 |
| Known masses and both quantities | 5 | 7 |
| Unknown masses | 10 | 12 |
| Unknown masses and either quantity | 9 | 11 |
| Unknown masses and both quantities | 8 | 10 |

The [known-mass argument](drafts/generic_inertia.md) and [unknown-mass argument](drafts/mass_inertia.md) propose these as sharp orders for **generic** recovery. In this statement, generic means an open dense set of states in the specified problem. Exceptional states can behave differently. In the unknown-mass version the masses also vary.

An earlier test could distinguish nearby states in a calculation. The stronger question is whether *any* distant alternative could produce exactly the same readings. These drafts claim uniqueness among all such competitors, within the plane for the planar problem or in space for the spatial problem.

The record cannot locate the center of mass or detect a common velocity, a rotation or a mirror reflection. Relabeling identical masses has no visible effect. When masses are themselves unknown, a common relabeling of the masses and bodies also gives the same record.

## When two bodies meet

At a two-body collision, ordinary time derivatives can diverge. Instead write the record as a series in the signed cube root of time from the collision. Each degree adds another coefficient to compare.

**Lean proof.** At [two contacts with different outside masses](ImpactRecord.md), knowing gravity and having a nonzero slope at one contact suffice to identify the masses from local size records. If the two sizes differ, we also get the energy and angular momentum magnitude. [One example](ImpactRecord.md#two-different-pairs) uses masses 32, 8 and 1. Recovering the full relative state is a separate question.

**Lean proof.** With a linearly escaping body and a bounded pair that collide arbitrarily late, [the size graph identifies the whole orbit](OneGraph.md). At known gravity it gives all three masses, positions and velocities up to a fixed choice of frame and labels. With gravity free there is an additional scale.

For a [countable list of proposed motions](OrbitTest.md#what-changes-for-an-infinite-list), a single exact reading distinguishes all distinct size histories outside a countable set of times, whenever both candidates are alive.

**Lean checked.** With the size record alone at any binary collision, [the first order giving a finite list is 16](FiniteOrbits.md). At most 120 orbits fit. One sufficiently accurate nearby size measurement then determines the complete graph.

[At orders 14 and 15](FreeDirection.md) we can distinguish the records that give a finite list from those compatible with a continuous range of sixteenth coefficients.

Without the masses, the smallest **number of coefficients** needed for a finite list is [nine](NineNumbers.md). The smallest **highest order** is [16](FiniteOrbits.md). The same nine choices attain both.

**Lean checked.** With known masses and gravity and a known collision, [six exact coefficients](SixNumbers.md) leave at most 24 orbits. [One more reading with limited error](SixNumbers.md#how-accurate-must-it-be) selects a single orbit.

**Lean checked.** [Five orbits can look the same through order 17](MoreOrbits.md) and three through 19. With the masses and gravity known, order 16 leaves at most two orbits and the tie can persist through order 19.

**Lean checked.** With the masses and gravity known, [order 20 is the smallest order that always identifies the orbit](Twenty.md). The proof can omit the coefficient at order 19. Some mass triples require [only order 16](Twenty.md#a-test-using-just-the-masses).

**Lean checked.** [At most three choices of the heaviest mass](ThreeRatios.md) require order 19 or 20 when the lighter pair is fixed. The bound is sharp for the split 41 to 59.

**Lean checked.** [Three coefficients test whether the entire orbit has time symmetry](Reversal.md). With masses and gravity known, only symmetric motions can still be ambiguous at order 19. [Two can fail](ThreeNumbers.md) if the observer does not know the masses.

**Lean checked.** [The mass calculator](MassTest.md) gives the smallest order guaranteed to work at every binary collision for a given list of rational masses. It also accepts two rational ratios.

**Lean checked.** With masses, gravity and total energy known, [order 16 suffices](AnyContact.md) at every binary collision and [15 can fail](SharpOrders.md#when-the-masses-are-known). There are also results [without known masses](SharpOrders.md#two-ranges-of-angles) under extra conditions. At every angle with only energy and angular momentum supplied, [order 16 gives at most two possible orbits](TwoOrbits.md). At nonzero slope with neither supplied, the bound is four. If the colliding bodies have equal mass, [energy need not be supplied](SharpAngles.md#when-the-colliding-bodies-have-equal-mass).

For two orbits matching through 16 with the same energy and angular momentum magnitude, [a test from six coefficients](AngleTest.md) tells us whether order 17 separates them. The [least uniform order is 17](SharpAngles.md) when the squared cosine is changing.

[Lean checks which collision records are possible at every order](AllOrders.md#could-any-collision-produce-these-numbers). In [one example](CollisionData.md), two global motions with different masses have the same energy and angular momentum vector. Both match through order 19. Order 20 identifies each uniquely given those conserved quantities.

[Two more examples](LongMatch.md) agree through 23. The first difference is of order eight in ordinary time. These are examples with different masses and fixed conserved quantities.

When energy and angular momentum are unknown, [even the sign of the energy](HiddenEnergy.md) can remain ambiguous through order 25. One pair in that note has every mass between 10% and 77% of the system total.

### Earlier computer-assisted arguments

The drafts below describe the earlier calculations. For the current Lean proofs see [the finite list](FiniteOrbits.md) and [the known-mass result](Twenty.md).

* [Without known masses](drafts/binary_identification.md), degree 14 is proposed to suffice in a generic case. Degree 16 would leave a finite list in every case.
* With known masses, degree 16 would leave at most two possibilities. Knowing the energy or the magnitude of angular momentum as well would remove that ambiguity.
* With only the masses known, the [degree-20 argument](drafts/binary_uniqueness.md) aims to eliminate every remaining ambiguity. The [example calculation](../checks/research/verify_binary_cutoff.py) checks a pair of histories that agree through degree 19 and differ at degree 20.

The [replays](../checks/README.md#recovering-motion-from-size) check symbolic elimination, the real bounds in the remaining cases and the example. The deduction from the physical collision equations to those algebraic tests needs independent review. The degree refers to a series in a transformed time variable. Recovering those coefficients from noisy observations is a separate problem.

## When all three meet

**Research drafts with coefficient checks.** Suppose two motions have identical exact size records around an ordinary time, and one reaches triple collision. With [known masses](drafts/collapse_inertia.md), the proposed result would determine the entire relative motion up to the symmetries above, even with earlier two-body collisions.

If the shape also changes, the [mass recovery argument](drafts/collapse_masses.md) proposes recovering all three masses as well. A triangle that keeps exactly the same shape as it shrinks can lose the information needed to distinguish its masses. The [calculation](../checks/research/verify_collapse_inertia.py) checks coefficient identities and compares two series calculations. It does not establish the global uniqueness claim.

## When all three escape

The [escape draft](drafts/hyperbolic_inertia.md) treats three distinct limiting velocities. Viewed as three points with the bodies’ masses, they must avoid the special balanced configurations that can keep a fixed shape. Under that condition the draft proposes recovering the masses and relative motion from an exact size record over an ordinary open time interval. A [separate calculation](drafts/escape_computation.md) treats selected rational data at large times.

The [seven-pass reconstruction](Measurements.md#recovering-a-state-from-close-passes) asks a different question. It starts with the times and distances of encounters, including which pair came close, and seeks a nearby state.
