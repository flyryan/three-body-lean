# The three-body problem

**Give three point masses their starting positions and velocities. Can we predict what happens next?** Start them at three distinct points under Newtonian gravity. If we can read the inputs to increasing precision, we can calculate the positions to any requested accuracy before a possible triple collision. We use [one specific rule](docs/Spatial.md#what-counts-as-continuing-the-motion) to continue through a two-body collision. We still lack a general test for whether all three will collide, and some guaranteed calculations would take far too long to run.

I work in AI and use this problem to [test successive models](#why-im-sharing-this). I’m looking for mathematicians to check the physics behind the formal statements and tell me which results are already known.

[**Mathematical guide**](guide/START-HERE.md) · [All 32 papers](papers/README.md) · [Proof index](docs/ProofIndex.md) · [Experimental work](experiments/README.md) · [What remains open](#how-close-are-we-to-a-general-solution)

## Read the papers

### Three new papers with Lean proofs

* **[When can the plane turn in a four-body escape?](papers/turning/Turning.pdf)** (7 pages). For four distinct collinear limiting velocities, a large enough middle gap gives an exact symmetry test. With masses that cannot form two equal pairs, at most 672 classes of turning motions remain across all gaps and orders.

  [Proofs and hypotheses](papers/turning/README.md#find-the-proofs) · [TeX](papers/turning/Turning.tex) · [Package](papers/downloads/Turning.zip)
* **[Polynomial identities and velocity choices on a three-body escape](papers/escape/Escape.pdf)** (19 pages). Suppose the limiting velocity triangle is noncollinear and nonequilateral. If the three distances differ at one instant, the polynomial identities of the orbit are exactly those of its energy and angular momentum level, restricted to the fixed plane for planar motion. How many velocities can occur at the same positions?

  [Lean statements](papers/escape/Statements.md) · [TeX](papers/escape/Escape.tex) · [Package](papers/downloads/escape-715.tar.gz)
* **[Three distances at prescribed rates](papers/prescribed/Prescribed.pdf)** (6 pages). Given the initial positions and feasible rates, which derivative of the three lengths settles their entire histories? The sharp orders are 2, 3, 4 and 5, depending on the shape and rates.

  [Least order in Lean](papers/prescribed/Separated.lean#L5625) · [TeX](papers/prescribed/Prescribed.tex) · [Package](papers/downloads/Prescribed.zip)

**Status key** · **Lean checked** means the formal results in these three papers passed independent builds, axiom checks and fresh kernel replay. Human review is open. **Experimental** covers [unfinished proofs, numerical tests and alternative arguments](experiments/README.md), each with its own checks and gaps. [Verification and downloads](papers/README.md#reproduce-the-results) are separate from the main library build.

### Earlier papers

The [simplified guide for mathematicians](guide/START-HERE.md) covers 26 papers through *Four Masses*. The [complete index](papers/README.md) also includes the three later turning-plane papers and the three above.

Each PDF explains the question and the argument. These research drafts have not been peer reviewed.

* **[Which polynomial identities can one three-body orbit detect?](albouy/problem3/ordinary/paper/Ordinary.pdf)** (12 pages)

  Suppose a polynomial in positions and velocities vanishes throughout a short stretch of one orbit. Can that force it to vanish for every centered state with the same energy and angular momentum? In space, such an orbit exists exactly when angular momentum is nonzero. Within a prescribed plane, zero angular momentum works too. The full classification of exceptional families remains open. [Conditions and examples](albouy/problem3/ordinary/README.md)

* **[Does the observation time add a polynomial identity?](albouy/problem3/time/ObservationTime.pdf)** (8 pages)

  The same orbits still work if the equation can use the time of observation. The conclusion then holds for every allowed state and every real time, chosen independently. [Proof and scope](albouy/problem3/time/README.md)

* **[Which polynomial equations can several observations of one orbit detect?](albouy/problem3/dates/SeveralDates.pdf)** (12 pages)

  Suppose an equation holds at three equally spaced dates as you vary both the starting date and the spacing. For the orbits above, any such polynomial equation still holds when you choose the three states independently. Fix the middle date instead, and even one coordinate of the middle state gives an extra equation. [Which schedules work](albouy/problem3/dates/README.md)

* **[Which equations hold when three bodies stay on a line?](albouy/problem3/line/paper/Collinear.pdf)** (23 pages)

  Suppose the gaps change proportion. Every polynomial equation in positions and velocities that holds along a short arc holds for all states on that line with the same order, the same energy and velocities along the line. A fixed proportion gives a Kepler motion. Together these rules [classify the preserved algebraic families that stay collinear](albouy/problem3/line/README.md). The noncollinear case remains open.

* **[Must a turning plane have a symmetry?](papers/reading/Wintner.pdf)** (21 pages)

  Four or more bodies escape with distinct, noncentral limiting velocities. If they stay in a plane that changes orientation, two masses must agree and one symmetry acts throughout the motion. Every list with a repeated mass allows examples. [Scope of the answer to Wintner’s question](albouy/Wintner/README.md)

* **[What if two of four bodies have the same limiting velocity?](albouy/Wintner/paired/TurningPair.pdf)** (8 pages)

  Suppose the three distinct limiting velocities form a triangle, and the bodies stay coplanar at late times. If the plane changes orientation, the *other* two bodies must have equal masses. A fixed half-turn or reflection exchanges them throughout the motion. [Precise assumptions and proof guide](albouy/Wintner/paired/README.md) · [Constructing a motion for every such mass list](albouy/Wintner/paired/arrival/README.md)

* **[When the escape velocities lie on a line](albouy/Wintner/shear/LineAtInfinity.pdf)** (11 pages)

  Suppose more than three bodies have distinct limiting velocities on a line and stay in a turning plane. Outside a finite list of [exceptional shears](albouy/Wintner/shear/README.md#the-finite-test), there must be four, five or seven bodies, with equal masses at opposite points. The paper constructs examples for every permitted mass pattern.

* **[Four equally spaced escape velocities](albouy/Wintner/steps/EqualSteps.pdf)** (14 pages)

  Read the four masses in order along the velocity line. A turning plane is possible exactly when the two ends match and the two interior masses match. The [calculator](albouy/Wintner/steps/README.md#run-the-calculator) covers central diagrams at this spacing, including a case the earlier test left open.

* **[Four escape velocities on a line](albouy/Wintner/uneven/VelocityLine.pdf)** (16 pages)

  The gaps can be arbitrary. If the positions stay coplanar at late times, then for almost every choice of masses the plane has a fixed orientation throughout the motion. [The precise condition and calculator](albouy/Wintner/uneven/README.md) also explain two rational examples with unequal gaps that the earlier tests left open.

* **[One equation for four masses](albouy/Wintner/uneven/masses/MassGrid.pdf)** (11 pages)

  Suppose the four limiting velocities are distinct points on a line. Give each body the same list of possible masses. As that list grows, the fraction of assignments that admit a turning plane tends to zero, even when the gaps can be chosen afterward. [See the bounds and examples](albouy/Wintner/uneven/masses/README.md).

* **[Four masses and three gaps](albouy/Wintner/uneven/masses/spacing/Spacings.pdf)** (10 pages)

  Read the masses along the line of limiting velocities. For the order A, B, B, A, a turning plane is possible exactly when the two outside gaps agree. For any other order there is at most one candidate spacing pattern up to scale. [What the counts tell us](albouy/Wintner/uneven/masses/spacing/README.md).

* **[Can masses 1, 2, 3 and 4 keep turning?](albouy/Wintner/uneven/masses/spacing/box/FourMasses.pdf)** (15 pages)

  No, if the bodies separate with four distinct limiting velocities on one line. When they are eventually coplanar, a single fixed normal works throughout the collision-free motion. The proof covers [all twelve orders up to reversal](albouy/Wintner/uneven/masses/spacing/box/README.md) and a small interval of nearby mass ratios.

* **[How many motions can turn?](albouy/Wintner/uneven/masses/spacing/profiles/Profiles.pdf)** (25 pages)

  Suppose four bodies escape with distinct limiting velocities on a line and their masses cannot be paired by equality. If the plane keeps turning, [two bounds](albouy/Wintner/uneven/masses/spacing/profiles/README.md) apply. Half shear leaves at most 96 late motions up to the stated changes of coordinates and scale. Zero shear leaves at most 36 shapes of the speed and offset data. Existence in either case remains open.

* **[Which masses allow infinitely many turning motions?](albouy/Wintner/uneven/masses/spacing/profiles/finite/FiniteMotions.pdf)** (17 pages)

  For four bodies escaping with distinct limiting velocities on one line, there is a continuum of different turning motions exactly when the masses split into two equal pairs. Every other list leaves [at most 672 late motions](albouy/Wintner/uneven/masses/spacing/profiles/finite/README.md), counting together motions related by a change of frame, time origin or Newtonian scale. It remains open whether any unpaired list admits even one.

* **[Which spacings force a fixed plane?](albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/VelocitySites.pdf)** (24 pages)

  Change the three gaps between four limiting velocities on a line. With gaps 2, 1, 3 a turn is impossible for all positive masses. With gaps 2, 3, 2 a turn is possible exactly when the masses read the same backwards. [One polynomial](albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md#one-polynomial-for-all-masses) restricts the possible gaps even when the masses vary.

* **[Can four prescribed velocities give a turning plane?](albouy/Wintner/diagram/VelocityDiagram.pdf)** (8 pages)

  Draw the four limiting velocities as points. Can you exchange labels, preserving every mass and distance, and move at least one label to a different point? For four distinct noncentral velocities or a triangle with one point shared, that symmetry and coplanarity are necessary and sufficient. [Try the exact test](albouy/Wintner/diagram/README.md#run-the-test) with four masses and six squared relative speeds.

* **[Which velocity triangles allow a turning plane?](albouy/Wintner/paired/triangles/LimitingTriangle.pdf)** (8 pages)

  Now choose all four limiting velocities in advance. The two bodies at the single vertices must have equal masses, and the two sides from the shared vertex must have equal lengths. These tests suffice. [One snapshot tells a half-turn from a reflection](albouy/Wintner/paired/triangles/README.md#what-one-snapshot-reveals).

* **[How fast can the plane turn?](albouy/Wintner/paired/rotor/TurningRate.pdf)** (6 pages)

  Keep that velocity triangle fixed. Angular momentum can lie on one of two perpendicular lines, with zero excluded. One line requires a second mass equality. The plane never stops turning at a finite time. Its angular speed falls like the inverse square of time, with [any positive leading coefficient](albouy/Wintner/paired/rotor/README.md).

* **[Which conditions stay true as three bodies move?](albouy/problem3/papers/Fifth.pdf)** (21 pages)

  Fix energy and the full angular momentum vector. Can a polynomial rule cut the eight-dimensional set of starting states down to seven dimensions and still hold throughout the motion? Only at zero angular momentum. When every component has dimension seven, the rule selects planes of motion, with a separate test when the bodies line up. [Exact scope and examples](albouy/problem3/README.md)

  Two companion papers explain [why an extra rule costs at least two dimensions at nonzero angular momentum](albouy/problem3/papers/Gap.pdf) (34 pages) and [what a single condition can say before fixing the conserved quantities](albouy/problem3/papers/Centered.pdf) (9 pages).

* **[Can a Newtonian triangle keep a fixed tilt?](papers/reading/Inclination.pdf)** (8 pages)

  Only at 0° or 90° to the plane perpendicular to angular momentum. At 90° two equal masses must stay equally far from the third. [Statement and proof](albouy/Inclination/README.md)

* **[Escape without a later binary collision](papers/reading/Escape.pdf)** (8 pages)

  In the 3–4–5 and 36–77–85 triangles, set each mass equal to the length of the opposite side. Release all three from rest. The lightest escapes, the other two stay together and no pair ever collides.

* **[Which body is in the middle at the first alignment?](papers/reading/FirstMiddle.pdf)** (5 pages)

  Start at rest with three unequal side lengths. For equal masses, the body opposite the longest side ends up in the middle. For every other choice of masses, the rule can fail.

* **[Reconstructing a fall from its first syzygy](papers/reading/FirstSyzygy.pdf)** (13 pages)

  When three bodies released from rest first line up, measure the distance between each pair. With the masses and energy known, those distances reveal the starting triangle and the duration of the fall.

* **[The first alignment after triple ejection](papers/reading/FirstAlignment.pdf)** (9 pages)

  For three equal masses leaving one point at zero energy, the relative spacing of the labeled bodies at the first lineup determines all earlier triangle shapes, up to reflection.

* **[Almost isosceles for all time](papers/reading/NearIsosceles.pdf)** (8 pages)

  Three equal masses can start with three unequal sides and stay arbitrarily close to an isosceles shape forever. This unbounded flyby leaves the question open for bounded motion.

* **[A sharp free-time criterion for Euler ejections](papers/reading/EulerEjections-reading.pdf)** (4 pages)

  As three bodies expand from one point along a line, can a detour lower the action? At any nonnegative energy, the masses and their order decide, even if the travel time can vary.

* **[Sharp reconstruction thresholds for three-body motion at a binary collision](papers/reading/Inertia.pdf)** (19 pages)

  How far must we expand the moment of inertia to recover the motion? Given the masses and gravity, **order 16** is the minimum for every fixed total energy. Without the energy, **order 20** is the smallest order that works for all mass lists.

The **Euler paper** is the corrected reading edition. It restores a missing square in the balance equation on page 2 of [version 1](https://github.com/flyryan/three-body-lean/blob/00abdc9e562e88338ad99d4ce6254f8f7d09ad11/papers/EulerEjections/v1/EulerEjections-v1.pdf). The theorem and its Lean proof are unchanged.

## Key findings

How spread out are the three bodies? Measure each body’s distance from their common center of mass. Square each distance, multiply by that body’s mass, then add the three results. This number is the **moment of inertia**. Plot it over time and you get the **size graph** used below.

* **A prediction for all future time.** Release [Burrau’s three bodies](docs/Burrau.md) from rest. Their masses and the lengths of the opposite sides of the triangle are 3, 4 and 5. The lightest escapes. The heavier two stay together, and no pair ever collides. [Lean checks the calculation and the entire remaining future](docs/Kernel.md). A [second triangle](docs/RightTriangle.md#reproduction) offers a shorter test.
* **A thousand close passes from one state.** At time 72 in Burrau’s triangle, we can already [bound the distance between the heavier bodies at time 1,000](forecasts/README.md). Lean counts 1,079 closest approaches in between, without following the motion step by step.
* **One whole number per unit of time.** Take the square root of the moment of inertia at each whole unit of time and round down. If the motion continues forever, [the infinite list](docs/SizeSamples.md) distinguishes [all seven kinds of final motion](docs/FinalMotion.md). The observer needs the masses and gravity. A [more precise record](docs/EnergyRecord.md) can also reveal the energy and the repeating separation of a pair, even when the observer has no list of masses.
* **A finite test for an entire history.** At any one time, [a finite list of exact measurements](docs/AllOrders.md) of how spread out the bodies are tells whether two size graphs will ever differ. Even the dates of collisions agree if the list matches. The rule covers ordinary times and collisions. The shortest list that works at every observation time is unknown.
* **What one collision reveals.** If two bodies collide, how much of the size graph identifies the whole motion? With the masses and gravity known, Lean proves two [exact thresholds](papers/reading/Inertia.pdf). The minimum order is [16 at every fixed total energy](ThreeBody/SpatialFourthUniversal.lean#L65) and [20 across all mass lists when the energy is unknown](ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L65).
* **One more reading near the collision.** With known masses and gravity, [six exact coefficients](docs/SixNumbers.md) of the size graph at a binary collision leave at most 24 motions, allowing for changes of reference frame and exchanges of equal masses. All 24 are possible for any three distinct masses. [One sufficiently accurate size reading nearby](docs/SixNumbers.md#one-more-measurement) selects the whole trajectory. We still need a practical way to calculate that tolerance.
* **When to measure.** To choose between a fixed finite list of predictions, [two size readings can be as informative as watching continuously](docs/ThreeChoices.md) on a short interval. If the same dates have to work at every accuracy, the worst case takes three.
* **Weighing the bodies.** With gravity and a total mass of 12, [Burrau’s size record](docs/Weigh.md) tells us the escaping mass is 3 and the other two are 4 and 5. If we can observe the three distances separately at release from rest, [six exact readings](docs/SixReadings.md) give the mass at each corner of a triangle with positive area and at least two unequal sides.
* **The motion from three distances.** Keep masses and gravity fixed. The distances and their [first five derivatives at launch](docs/SideRecord.md) determine all three distance graphs. In a plane three derivatives suffice. [The graphs also fix the actual motion](docs/SameMotion.md) up to a change of reference frame, with one exception. A triangle that stays equilateral can hide which way it turns.
* **Four questions from the literature.** [Compare each question with its Lean statement](docs/Questions.md). They concern first alignments, nearly symmetric triangles, the middle body in a lineup and the least action of a straight expansion. The [Euler criterion](docs/Euler.md) has a short proof that works for unequal masses.
* **Near misses and exact collisions.** In [one family](docs/Collisions.md), two bodies pass closer and closer forever without touching. For a nearby launch, we can [identify the 19,640th pass as the closest for all time](docs/Precision.md). A tiny change in velocity can instead produce an exact collision.
* **A near triple collapse.** [All three distances are between four and five millionths](docs/NearCollapse.md#four-millionths-apart) at exactly 0.666666666. All started above four. Lean proves there is no earlier collision and no future triple collapse.
* **When do we need more information at a collision?** With known masses and gravity, the first 17 coefficients of the size graph always identify the motion below a sharp threshold. The threshold is a ratio of about 11.70129 between the heaviest mass and the other two combined. At that exact ratio, [only one split of the lighter masses](docs/CriticalMass.md) requires a longer record. [Lean proves](docs/CriticalAlgebra.md) that neither the exact ratio nor that split can be expressed using fractions, arithmetic and roots.
* **Exactly two launches collide.** Fix the positions, energy, momenta and initial expansion rate in [one example](docs/VelocitySphere.md). The allowed velocities form a sphere. At its two poles, collisions repeat forever. At every other point, all three bodies miss each other forever. Even when all the velocities are rational, [how we supply them to a computer matters](docs/FixedData.md).
* **Which pairs collide forever?** If one body escapes at least linearly and the other two stay a bounded distance apart, [a test of their masses, starting positions and velocities](docs/Recurrence.md) settles whether they collide infinitely often. The answer confirms [a possibility Jacques Lévy raised in 1943](docs/LongRange.md#what-lévy-suggested) under these assumptions.
* **What collisions reveal.** In a [system with masses 32, 8 and 1](docs/ImpactRecord.md), the graph of a single size measurement near two collisions identifies all three masses, the two pairs that meet, the energy and the magnitude of the angular momentum. The observer knows gravity and needs no total mass.
* **A general rule for following the motion.** [The proof in three dimensions](docs/Spatial.md) specifies how to continue through a two-body collision. A [convergent series](docs/Series.md) gives positions up to a possible triple collision. [Try the solver](checks/README.md#forecasting-from-positions-and-velocities).

[Main results verified in Lean](#main-results-verified-in-lean) · [Questions for independent review](#questions-for-independent-review)

<details>
<summary><strong>Examples in plain language</strong></summary>

**How far can we follow three bodies under gravity?** Give three point masses any distinct starting positions and any velocities in space. [Lean proves there is a unique longest motion](docs/Spatial.md) under explicit rules for two-body collisions. It includes the instant of contact. If the motion ends in finite time, all three bodies meet. With nonzero angular momentum it lasts forever, in both directions.

**Can we prove that one body escapes and the other two never collide?** Start three bodies at rest in a right triangle. For masses and opposite sides [3, 4 and 5](docs/Burrau.md) or [36, 77 and 85](docs/RightTriangle.md), the lightest body escapes. The two heavier bodies stay together. Lean checks the motion through each close pass and the argument for every later time. The [shorter proof](docs/RightTriangle.md#reproduction) has 410 steps and takes about two minutes to check after the library build on the machine used here.

**How far apart are the surviving bodies much later?** In Burrau’s triangle the separation is below 0.284 at time 999.8682, between 0.647 and 0.803 at time 1,000 and above 1.095 at time 1,000.2983. [One state at time 72](forecasts/Estimate.md) suffices. For 36–77–85 the state at time 67 gives [six distance bounds and all 33 turns through time 200](forecasts/Second.md).

**Does a steady escape mean the speeds settle down?** In both triangles, each body sees the other two speed up and slow down forever. Lean checks [the whole range from 4 to 19 for Burrau and from 5 to 50 for the second triangle](docs/Speeds.md#two-checked-examples). Each relative speed takes every value in its range during every sufficiently late interval as long as one orbit of the remaining pair.

**Can we tell what the pair is doing without seeing it?** In [both right triangles](docs/Weigh.md#three-tests), yes. The system’s moment of inertia reveals the energy and the repeating pattern of the pair’s separation, including the timing. Knowing the total mass and gravity lets us give the separation in distance units and recover all three masses up to interchanging the members of the pair.

**Can the escaping body still get closer?** Yes. In both triangles, one of the two long distances [keeps switching between growing and shrinking](docs/Reversals.md). This happens in every sufficiently late orbit of the remaining pair.

**Can a program tell from the starting data?** [Try the escape search](docs/Detector.md#try-two-starting-triangles). It eventually confirms escape whenever one body recedes at least linearly and the other two stay between fixed positive distances. Lean also proves that [the pair approaches one specific orbit](docs/Kepler.md), down to where they are on it at a given time. An unsuccessful run leaves the question open.

**Can we tell if the pair will keep colliding?** Yes, once we know [one body escapes and the other two stay together](docs/Bounded.md). The pair must move along their shared line. The third body must either stay on that line or, for equal inner masses, in the plane halfway between them. [Lean proves that checking the geometry at launch is enough](docs/Recurrence.md#what-to-look-for). In [three examples](ThreeBody/SpaceFlyoutLiterals.lean#L63), the pair collides at least once every 3.75 time units.

**What if we don’t know whether anyone escapes?** At zero or positive energy, [collisions at arbitrarily late times force one body to escape](docs/LateReturns.md). If the three starting positions form a triangle with three unequal sides, those late collisions are impossible. There could still be an early collision.

**Can two bodies miss each other forever by smaller and smaller distances?** Yes. We can [choose the three masses, total energy and magnitude of angular momentum](docs/Integrals.md) and still find such launches. The bodies never touch. Late in the motion, doubling the elapsed time makes the closest passes about sixteen times closer. [A simple example](docs/NearMisses.md) shows how it works.

**How close can two bodies pass again and again?** Two bodies start one unit apart. In [one launch](docs/VelocitySphere.md#what-happens-at-every-later-time) they come within 0.0000002376 units on every close pass. Lean proves they always stay more than 0.0000002374 units apart. Both bounds come from the initial sideways speed.

**Can we choose which pass ends in a collision?** In [one equal-mass family](docs/Collisions.md), yes. Every numbered pass has exactly one sideways launch that produces a collision. Each of these launches gives just one collision. As the pass number grows, the launch velocities converge to one where the pair always misses.

**Which way did we miss that limiting velocity?** A small error [in one direction](docs/Spacing.md) leaves a gap roughly proportional to the square of the error. The same error in the opposite direction brings the bodies much closer. Lean checks exactly how close they can get.

**How likely is a very close pass?** Pick the sideways velocity uniformly in the same experiment. For very small distances, [reducing the target distance by a factor of eight](docs/Chance.md) roughly halves the chance the bodies will ever come that close. This holds even after removing all launches that collide.

**How precise is the forecast?** In [an interval one trillionth wide](docs/Precision.md), exactly 22 sideways velocities cause a collision. At the midpoint, the pair comes closest between times 30,849.6538 and 30,849.6551 and stays apart forever. Draw a velocity uniformly from this interval and the [chance of coming closer](docs/Risk.md) than $`10^{-34}`$ times the initial distance is between 0.08730392% and 0.0887128%.

**We can also calculate where the bodies are.** Lean checks [one convergent series for the entire flight](docs/Series.md). Choose a time inside that flight and say how much position error you can tolerate. A finite calculation can meet that tolerance, even at the exact instant two bodies collide.

**[Try the Lean program](checks/README.md#forecasting-from-positions-and-velocities)** with masses, positions, velocities, a time and a tolerance. It gives nine coordinates in your original frame. With nonzero angular momentum, the [automatic calculation](docs/Cartesian.md) is guaranteed to finish at every finite time. At zero angular momentum, an [exact test](docs/Safety.md) can still guarantee an answer for a chosen time before computing any of the motion.

**Could we have missed a close pass?** For [three unequal masses](docs/Twelve.md), two pairs took turns coming close. They alternated for twenty visits. Then the same pair came close twice more. By time 49 the Lean program had [checked all 27 visits](docs/LongRun.md). The closest was the ninth, when B and C came within 0.000415 units. The [proof](ThreeBody/SpatialLongConfirm.lean#L67) explains how checking the motion between samples rules out any extra visits. The bodies spend [about 10.686% of the time](docs/Crossings.md) below the threshold of 0.6.

**How much can we tell from two measurements?** In the [seven-pass experiment](docs/Ribbon.md), multiply all three starting velocities by any number from −2 to 2. Every choice produces the same sequence of seven close passes through time 12. At a fixed calibration [any two exact readings](docs/Secants.md) determine that number. Every single time or distance can fit two very different launches.

**Will all three meet at the earliest possible time?** The [starting data decide](docs/Endpoint.md). Two examples have the same zero energy, zero angular momentum and lower time bound. At time 2/3 the straight line collapses. The triangle keeps moving. Lean checks the test for [negative energy](docs/RadialTime.md) and [zero or positive energy](docs/PositiveTime.md). A collapse after the bound can still be hard to recognize.

The series can be slow. [Starting a new series at each step](docs/Steps.md) can cut the work dramatically. Lean bounds how much rounding error builds up each time. With nonzero angular momentum, we can [bound the number of series terms before tracing the motion](docs/Plan.md). The bound can be far too large to guide a real calculation.

Place three bodies of known positive masses at the corners of a triangle. Fix the velocity of their center of mass and choose a future time for them to meet. **Exactly one set of starting velocities brings all three to the same point at that time without first lining up.** [Lean checks the proof](ThreeBody/PhysicalLaunch.lean#L22).

If you choose an energy instead of a time, **two different launches can work**. Take [a triangle with masses 17, 26 and 41](docs/NegativeEnergy.md#two-launches-with-opposite-starts). At energy −35/8, exactly two launches lead directly to collapse. One starts by shrinking and arrives before 1.11 time units. The other starts by expanding and takes more than 6.145.

Now start with the velocities. Will the three bodies ever meet? For an equilateral triangle there’s an [exact test for direct collapse at every energy](docs/RadialLaunches.md). At zero or positive energy the [test also covers earlier lineups](docs/StartingData.md). The [Lean program](docs/ExactLaunch.md) can test your own triangle using exact fractions. Some inputs still return `undecided`.

A list of fractions and a program that gives better and better estimates carry different information. Even if the true velocities are rational and the estimates eventually become exact, [there is no general decision rule for that kind of program](docs/NearCollapse.md#what-if-all-the-velocities-are-rational).

What if you just let go? Pick the body opposite the longest side of a triangle with three different side lengths. **For equal masses, that body always ends up in the middle when the three first line up.** For every unequal choice of masses, Lean proves there are [starting triangles where this prediction fails](docs/FirstMiddle.md).

A single picture can also tell you how the bodies got there. Suppose they started from rest and have yet to line up. Given their masses, their three positions and the time since release, [you can recover their starting positions and every velocity](docs/Snapshots.md). Knowing the total energy in place of the time works too. If the picture shows three distinct bodies at their first lineup, there’s a [minimum wait you can approach but never reach](docs/ArrivalTimes.md). Every later time works.

How far apart can they be when they first line up? Pick the middle body, put it anywhere between the other two and keep the proportions fixed. At a given negative energy, **[there is exactly one size cutoff](docs/OneCutoff.md)**. Every smaller lineup comes from exactly one starting triangle up to rigid motion. At the cutoff you can get arbitrarily close. Above it, even that is impossible.

What if all three bodies are moving apart? **They can line up while every pair keeps getting farther apart.** In [an example with masses 3, 2 and 1](docs/MovingLineup.md), even the area starts out growing. Lean proves they first line up between 1199/1200 and 1 time unit, with the heaviest body in the middle.

The [proof index](docs/ProofIndex.md) links all 21993 audited Lean declarations in the library to their source. The [two escape calculations](docs/Verification.md#choose-a-check) have separate builds and audits. The [solver](checks/README.md#predicting-positions) lets you try a two-body collision and seven close passes. The [drafts](docs/drafts/README.md) explore how many launches work when the bodies can line up before they collapse.

</details>

## How close are we to a general solution?

[Sundman gave a convergent series in 1912](docs/ResearchMap.md#what-already-existed) for nonzero angular momentum. [Heggie treated collisions of any pair](docs/References.md#continuing-through-two-body-collisions) in one system of equations. The [formal proof here](docs/Spatial.md) covers arbitrary angular momentum up to a possible triple collision. The [series theorem](docs/Series.md) gives positions to any requested accuracy throughout that flight, including at a two-body collision. The [executable calculation](docs/Cartesian.md) now starts from the physical inputs. Three questions remain central.

1. **Will all three bodies meet?** At zero or positive energy [a search can confirm every complete future](docs/Future.md). It may run forever when a triple collision occurs. A [general decision rule is impossible](docs/NearCollapse.md) if the velocities come from programs that give estimates of any requested accuracy, even if they eventually give the exact fractions. A general test with exact fractions given at the start remains open. Negative energy [allows longer histories](docs/CollisionCounts.md#what-about-a-different-triangle).
2. **How much work will a reliable forecast take?** For nonzero angular momentum, [guaranteed bounds](docs/Plan.md) can be enormous. A [recent result on computational complexity](docs/Prediction.md#two-limits-on-prediction) gives a reason to expect hard cases even with rational inputs. For specific cases we still want practical estimates from the starting data. The [27-visit run](docs/LongRun.md) took 1,888 steps. The [advance estimate for seven encounters](docs/EncounterBudget.md) needs additional bounds.
3. **What happens after all three meet?** Newton’s point-mass equations become singular. The [six-directions argument](docs/PeriodicMotion.md#three-related-claims) suggests six outgoing motions can fit the same incoming collapse, even at exactly zero angular momentum. Choosing a continuation would require more physics.

[One whole number per unit of time](docs/SizeSamples.md) distinguishes [all seven types of final motion](docs/FinalMotion.md) if we know the masses and gravity and the motion lasts forever. The test uses limits of an infinite record. We still need a way to certify which limit will occur from a finite observation.

[Exact derivatives at launch](docs/FiniteRecord.md) let us compare two complete size records with a finite test. We can recover the motion from [one size graph for a recurrent colliding pair during escape](docs/OneGraph.md) or from [three distance graphs in much broader circumstances](docs/SameMotion.md). Knowing what a record determines still leaves the cost of making a prediction open. We lack a practical guarantee for predicting the first collision date or the final outcome of an arbitrary launch.

[Try the Lean comparison](docs/OrbitTest.md#run-the-examples) to tell whether two rational sets of starting data describe the same motion. The test accounts for changes of names, frame and scale without computing a trajectory.

We can [recognize escape with a bounded pair](docs/Bounded.md), [classify the repeating motion the pair approaches](docs/Radial.md) and [tell whether collisions continue forever](docs/Recurrence.md). A search that has found nothing so far leaves open whether the departing body will return. Even a proof of finitely many collisions can leave open whether there is **one**. We can [answer that question for a whole sphere of velocities](docs/VelocitySphere.md). It remains open for arbitrary explicit fractions. When a program supplies increasingly precise approximations, [a general decision method is impossible](docs/FixedData.md), even for rational velocities.

The [snapshot theorem](docs/Snapshots.md) recovers one stretch of motion under a specific assumption. All three bodies were at rest together, and there was no earlier lineup. An arbitrary set of starting velocities need never have such a history.

The [research map](docs/ResearchMap.md) explains the difference between predicting positions, counting encounters and deciding whether a collision occurs.

## Main results verified in Lean

Lean is a program that checks each step of a mathematical proof against its definitions and assumptions. Whether those definitions capture the intended physics and whether the results are new are questions for [independent review](#questions-for-independent-review).

Expand a topic to see the claims, assumptions and links to the proofs.

<details>
<summary><strong>Triple collapse and the first lineup · Questions 1–5</strong></summary>

### 1. How many launches lead directly to collapse?

**Lean checked** · [Proof and assumptions](docs/DirectCollapse.md) · [Newton’s equations and endpoints](ThreeBody/Incoming.lean#L22) · [Definition of a launch](ThreeBody/Incoming.lean#L33)

A **launch** is a set of starting velocities. In a **direct collapse**, all three bodies meet without first lining up. They can spread apart before falling together. The results use the energy measured relative to the center of mass.

* Pick any positive time for the collision. **Exactly one set of starting velocities works.** Small changes in the triangle or the time change the answer continuously. [`physical_time`](ThreeBody/PhysicalLaunch.lean#L22) · [`physical_graph`](ThreeBody/PhysicalLaunch.lean#L89)
* Specify the energy instead. At zero or positive energy, **exactly one launch and collision time** fit. There is also exactly one launch and time for any prescribed nonnegative rate of shrinkage of the mass-weighted squared size. [`physical_energy`](ThreeBody/PhysicalLaunch.lean#L51) · [`physical_dilation`](ThreeBody/PhysicalLaunch.lean#L58)
* Every triangle has a **lowest energy for direct collapse**. Below it, no launch works. At the minimum, at least one works. At every energy strictly between the minimum and zero, **at least two different launches** work and arrive at different times. The minimum varies continuously with the starting triangle. [Energy range](ThreeBody/DirectRange.lean#L59) · [Two launches](ThreeBody/DirectRange.lean#L50) · [Continuity](ThreeBody/EnergyFloor.lean#L69)
* A [size test](docs/NegativeEnergy.md#exactly-two-launches-from-a-size-test) identifies a range of negative energies where **exactly two** direct launches work. It applies to every triangle, including ones with three different sides and masses. [Proof](docs/TwoLaunches.md) · [Full count](ThreeBody/TwoNegative.lean#L62) · [Unequal masses](ThreeBody/UnequalLaunch.lean#L62)
* Give both energy and the rate of change of size. **At most one** direct launch fits, even when the bodies start by moving apart. Some combinations may give none. [`Collapse.measure_unique`](ThreeBody/LaunchReadings.lean#L52)

Once the masses and starting triangle are known, the [first two derivatives of the system’s squared size](docs/Measurements.md#two-derivatives-at-the-start-of-a-direct-collapse) tell us how fast that size is changing and how much energy the system has. [`Trace.direct_unique`](ThreeBody/MomentTrace.lean#L74)

Lean checks the [change of coordinates in both directions](ThreeBody/RestoreFall.lean#L77) between the proof and the physical positions and velocities. The direct count excludes launches with earlier lineups.

### 2. Will a given set of starting velocities lead to collapse?

**Lean checked** · [Starting data and examples](docs/StartingData.md) · [Assumptions at collisions](ThreeBody/TotalApproach.lean#L30)

At **negative energy**, the [earliest-time test](docs/RadialTime.md#what-decides-the-answer) works for any three distinct positions, including a line. In the frame of the center of mass, every velocity must be the same multiple of its position, and every acceleration must be another common multiple. Both tests together decide collapse at the time given by the formula. [Two examples](docs/RadialTime.md#same-time-estimate-different-outcomes) have identical energy, angular momentum, size and growth rate but give different answers. [Lean proves both outcomes](ThreeBody/SpatialEndpointTwins.lean#L39). With rational inputs you can [run the exact test](checks/README.md#testing-the-collapse-time). It detects [a change in the fortieth decimal place](docs/RadialTime.md#a-change-in-the-fortieth-decimal-place) in one triangle.

For the question of **direct collapse** with no earlier lineup, start with an **equilateral triangle**. For direct collapse, every pair must move along the line between them, with all three sides changing by the same fraction per unit time. The rule works for any positive masses.

* At **negative energy**, the sides can shrink, stay momentarily at rest or grow. In the [worked example](docs/RadialLaunches.md), reversing the velocities makes the trip about ten times longer. [Test and proof](ThreeBody/RadialDecision.lean#L73) · [Exact times](ThreeBody/UnitNegative.lean#L95)
* At **zero or positive energy**, the sides must shrink. Here the test also decides whether a collision can occur with earlier lineups allowed. [Test and proof](ThreeBody/Equilateral.lean#L84)

For **any triangle with unequal sides**, a direct collapse requires the shape to become more equilateral. [Lean bounds how fast it must change](docs/ShapeRate.md). In the 17–26–41 example, a third proposed launch has the right energy and zero angular momentum. All three sides are shrinking. The shape improves too slowly, so [that launch cannot work](ThreeBody/SlowTriangle.lean#L94) without a lineup first.

**Which way do the sides turn?** Pick the side of middle length and look along it from the end farther from the third body. The line of sight [must start turning away from the third body](docs/Turning.md). This holds for any masses. In the 17–26–41 example, a stronger rule for individual sides rules out [every common multiplier of the proposed velocities](ThreeBody/TurnExamples.lean#L32).

For example, masses 1, 2 and 5 at the corners of a triangle with all sides of length one [meet at exactly one sixth of a time unit](docs/StartingData.md#a-collision-at-exactly-one-sixth-of-a-time-unit) with the specified velocities. An arbitrarily small change can prevent the collision even when the system is still shrinking and has zero angular momentum. [`UnitTriangle.exact_launch`](ThreeBody/UnitTriangle.lean#L97) · [`UnitTriangle.perturbed`](ThreeBody/UnitTriangle.lean#L72)

For **any starting triangle**, [nonzero angular momentum](ThreeBody/Sundman.lean#L94) rules out triple collision. At zero or positive energy the bodies must [shrink fast enough](ThreeBody/RadialEquality.lean#L65). If they do meet, [the time lies between two numbers](docs/PositiveTime.md) we can compute before following the motion. Only a pure contraction can meet the lower bound. Only an equilateral start can reach the upper bound. These tests leave open whether a general triangle that passes them actually collapses.

[Try these tests in Lean](docs/ExactLaunch.md). The program checks the proposed velocities and counts direct launches at the same energy. In [one example](ThreeBody/ExactExamples.lean#L29) it rules out the supplied velocities and proves that exactly two others work. In [another example](ThreeBody/TurnExamples.lean#L57), at least two launches work at the given energy. Whether the proposed one works is still open.

### 3. If all three bodies start at rest, which one ends up in the middle?

**Lean checked** · [Proof and example](docs/FirstMiddle.md) · [Exact statement](ThreeBody/LongestSide.lean#L61) · [Literature](docs/References.md#a-distinct-initial-condition)

Link, Osburg, Scholz and Quaschner [proved that equal masses keep the original side order](https://arxiv.org/pdf/2611.41774#page=3). They [asked about unequal masses](https://arxiv.org/pdf/2611.41774#page=20).

Under Newtonian gravity, **every unequal mass triple** admits [a family of counterexamples](ThreeBody/Nudge.lean#L62). Side 1–2 starts longest, so the prediction picks body 3. At the first lineup, side 1–3 is longest. Body 2 is in the middle. [The bodies stay separate](ThreeBody/FirstLine.lean#L62) and small changes to the starting positions preserve the outcome.

[Lean checks the equal-mass case](ThreeBody/EqualFirst.lean#L76) through the exact instant of alignment. For a single pair of sides, [order is guaranteed before alignment](ThreeBody/OrderingIff.lean#L67) precisely when the two masses at the ends they don’t share are equal.

For masses 1, 2 and 3, the [worked example](ThreeBody/BoxCrossing.lean#L44) starts one billionth of a unit away from a symmetric triangle. Lean puts the crossing strictly between **0.000375 and 0.000548** time units. This [shorter example](docs/SideOrdering.md#a-specific-release) measures how soon the two shorter sides can exchange order.

**One starting angle makes a close pair collide.** Fix the masses and the distance between two of them. Place the third far enough away, at a fixed distance from their center of mass. Release all three from rest. [Exactly one angle](docs/Angles.md#the-unique-collision-angle) makes the pair meet when the three first line up. Either side of that angle puts a different member of the pair in the middle. This holds for all positive masses.

**Two similar starts can put opposite bodies in the middle.** Put two unequal masses one unit apart and a third far away, directly across from their center of mass. Release them. Now repeat with the distant mass equally far from both, keeping its distance from the pair’s center of mass fixed. Once the third mass is sufficiently far away, the heavier member ends up in the middle in the first experiment and the lighter one in the second. As the third body moves farther away, the first gap divided by the second [approaches 49](docs/Angles.md).

### 4. Can we recover a whole fall from one picture?

**Lean checked** · [Two falls to the same triangle](docs/Snapshots.md) · [First lineup](docs/BrakeMap.md) · [Collisions](docs/BinaryLineups.md) · [Impossible lineups](docs/MissingLineups.md) · [The three boundary curves](docs/LineupBoundary.md) · [Exact size cutoff](docs/OneCutoff.md) · [Possible times and energies](docs/ArrivalTimes.md) · [A close pair](docs/ClosePair.md)

Three bodies of masses 3, 2 and 1 started from rest. In your picture they form a 3–4–5 triangle. You know which body is which, and they have never lined up. Can you tell how fast each body is moving?

**Yes, if you also know how long ago they were released.** For any positive time, [exactly one fall](ThreeBody/DatedSnapshot.lean#L48) fits the observed positions. This works for any triangle and any three positive masses. If you know the total energy instead, [the same holds throughout the allowed energy interval](ThreeBody/TimeEnergy.lean#L24). A longer fall to the same triangle means more kinetic energy when the picture is taken.

What happens if the picture catches the [first lineup](ThreeBody/FirstContact.lean#L26)? The line leaves some ambiguity about orientation. The [entire history](ThreeBody/ReleaseCongruence.lean#L70) is still determined up to translation, rotation and reflection whenever such a fall exists.

* **A collision.** Choose which pair meets and how far away the third body is. [Every positive elapsed time works](ThreeBody/DatedCollision.lean#L47), even if all three meet. At fixed negative energy [existence for binary collisions was known](https://arxiv.org/pdf/1109.1089#page=3). Lean checks [uniqueness for each labeled pair](ThreeBody/AllBinary.lean#L62).
* **Three separate bodies on a line.** Every choice of middle body and gap ratio has [one limiting span](ThreeBody/OneCutoff.lean#L56). With equal unit masses, equal gaps, gravity 1 and energy −5, energy conservation allows a span up to 1. The [calculated cutoff](docs/OneCutoff.md#an-example-with-equal-masses) is about 0.506. Lean proves the threshold exists and is unique. The decimal is a separate numerical estimate. If you fix the positions and let the energy vary, there’s [one lower limit on the time](ThreeBody/DelaySufficient.lean#L72). The limit is positive and falls continuously to zero as two bodies come together.
* **Two bodies nearly touching.** Keep the span of the photograph fixed. In the limit as one gap shrinks, making it 16,384 times smaller cuts the lower time limit by a factor approaching 8. [Lean proves the exponent is 3/14](ThreeBody/PairExponents.lean#L74).

Try lowering the top of the starting triangle toward the base. You might expect the wait for a lineup to shrink to zero. **It always tends to a positive time** if the three starting positions stay distinct and converge to a line at the same energy. In [one example](docs/LineupBoundary.md#why-the-time-matters), a body starts 40% of the way along the base and is only 3.31% of the way along it by the limiting time. Lean proves that the [limiting record determines the starting distances](ThreeBody/ClosedLineups.lean#L36). The numbers come from a separate interval calculation.

### 5. How long can moving bodies avoid a lineup?

**Lean checked** · [Starting data](ThreeBody/InitialLineup.lean#L28) · [Time estimate](docs/LineupTime.md) · [Expanding example](docs/MovingLineup.md) · [Comparison](ThreeBody/TimeComparison.lean#L27)

Start with three bodies forming a triangle. Allow any velocities with **zero total angular momentum** about their center of mass. If the energy is negative, [the motion is unique up to a first lineup](ThreeBody/InitialLineup.lean#L28). The masses and energy alone give a deadline. The positions have well-defined limits even if two bodies collide or all three meet.

For unequal masses, the deadline is earlier than the one in [Tsygvintsev’s Theorem 2.1](https://arxiv.org/pdf/2211.02512#page=4). For masses 1, 1 and 0.001, with gravitational constant 1 and energy −1, the limit drops from about 3.142 to **2.228 time units**. Lean verifies that the [upper bound falls by more than 29.1%](ThreeBody/TimeExample.lean#L64). The actual event may happen much earlier. [Starting from rest](ThreeBody/ReleaseTimer.lean#L41) cuts the new limit in half.

The two energy-only formulas [agree exactly for equal masses](ThreeBody/TimeComparison.lean#L22). A [further estimate](ThreeBody/FreeTimer.lean#L51) uses the initial velocity directions and speeds.

At **any energy**, two rates calculated from a triangle’s positions and velocities can [warn of a lineup](docs/MovingLineup.md#a-warning-that-can-be-checked-before-a-collision). Every finite first lineup triggers the warning before it happens. The [time](ThreeBody/ImpactTime.lean#L38) and [positions](ThreeBody/ImpactContinuity.lean#L26) at that lineup change continuously as the starting data vary within the zero-angular-momentum condition.

</details>

<details>
<summary><strong>Expansion, least action and symmetry · Questions 6–8</strong></summary>

### 6. What if the bodies start together and fly apart?

**Lean checked** · [First alignment](docs/FirstAlignment.md) · [Existence proof](docs/Existence.md) · [Physical statement](ThreeBody/PhysicalAlignment.lean#L23)

Start three equal masses together and let them fly apart at zero total energy. If they form a triangle that changes shape, they eventually line up. **Every first lineup determines exactly one earlier sequence of shapes**, even when two bodies meet at the lineup. Each shape keeps the body labels and ignores position, rotation and scale. The description uses one orientation of the triangle. [`Uniform.planar`](ThreeBody/PhysicalAlignment.lean#L44) · [`Uniform.spatial`](ThreeBody/PhysicalAlignment.lean#L47)

Picture a disk with the equilateral triangle at its center and every lineup on its rim. Each route from the center follows a different history. Away from the center, each shape tells you which route you’re on and what fraction of the time has passed. This correspondence is continuous in both directions, including at the rim. [`Uniform.planar_disk`](ThreeBody/PhysicalAlignment.lean#L66) · [`Uniform.spatial_disk`](ThreeBody/PhysicalAlignment.lean#L70)

You can specify a lineup using just the three labeled distances. A zero distance identifies the pair that met. [`Uniform.planar_line`](ThreeBody/PhysicalLineup.lean#L73) · [`Uniform.spatial_line`](ThreeBody/PhysicalLineup.lean#L77) · [`Uniform.same_pairs`](ThreeBody/BinaryLineup.lean#L41)

This is the project’s formulation of [Hsiang and Straume’s Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=71). The [first-alignment note](docs/FirstAlignment.md#review-boundary) explains how the disk corresponds to one hemisphere of the authors’ shape sphere.

### 7. When does a straight path minimize action?

**Lean checked** · [Euler proof](docs/Euler.md) · [What counts as a competing path](ThreeBody/Physical.lean#L36)

Three bodies start together and move apart along a line, keeping the same ratio between the gaps. Can another path reach the same positions with lower *action*? Moving fast and spending time close together both add to this cost. Competing paths may bend into space and take different amounts of time.

With equal outer masses, the straight path wins or ties exactly when **the middle mass is at least 13.75 times either outer mass**. Below that, a bent path costs less even in the same amount of time. [`Outer.sharp`](ThreeBody/Symmetric.lean#L82) · [`Euler.destabilize`](ThreeBody/Necessity.lean#L82)

The number 13.75 [already appears in the symmetric problem](docs/References.md#the-earlier-threshold-in-the-isosceles-problem). The proof here allows paths that break symmetry and gives a criterion for arbitrary positive masses at any nonnegative energy. [`Gaps.all_energies`](ThreeBody/Clock.lean#L153)

### 8. Can a triangle stay almost symmetric forever?

**Lean checked** · [Explanation and diagram](docs/AlmostSymmetric.md) · [Physical assumptions](ThreeBody/EscapeBodies.lean#L26) · [Counterexample](ThreeBody/EscapeExample.lean#L45) · [Family theorem](ThreeBody/EscapeFamily.lean#L37) · [Original question](https://arxiv.org/pdf/1412.2263#page=17)

Pick any tolerance, however small. Three equal masses can stay that close to an isosceles shape for their entire history, even though at one instant **all three sides have different lengths**. The motion obeys Newton’s equations for all time. There are no collisions. Angular momentum is zero and you can prescribe any negative energy.

**The starting conditions have room to vary.** Keep the energy and zero angular momentum fixed. A [whole neighborhood of starts](ThreeBody/EscapeFamily.lean#L37) works in the center-of-mass frame. The starting triangles cover [an open patch on the shape sphere](ThreeBody/EscapeFamily.lean#L22). One positive lower bound on the distance between any two bodies holds throughout the neighborhood for all time.

This answers [Moeckel and Montgomery’s Question 3](docs/References.md#almost-isosceles-motion) as written. One body comes from far away, passes close to the other two, then escapes again. On both ends, the pair takes up less and less of the picture. The proof also covers the close pass. **The case where all three stay in a bounded region remains open here.**

</details>

<details>
<summary><strong>Calculating positions and checking close passes · Questions 9–15</strong></summary>

### 9. What happens when two bodies collide?

**Lean checked** · [Explanation and diagram](docs/Spatial.md) · [Physical rules](ThreeBody/SpatialFlight.lean#L26) · [Theorem](ThreeBody/Spatial.lean#L35) · [Uniqueness](ThreeBody/Spatial.lean#L40)

The gap between two bodies falls to zero. At the instant they meet, **neither has a finite velocity**. The other body keeps moving smoothly. Near contact, an eightfold decrease in the time remaining cuts the gap by a factor approaching four. [Lean proves the exact limit](ThreeBody/SpatialContactLaw.lean#L16) for every pair and every choice of masses.

Imagine an arrow pointing from the first body to the second. The rule here keeps its limiting direction the same on both sides of contact. It preserves the internal energy and allows no kick to the third body or the center of mass. Under these conditions every admissible motion with the given start is part of the same longest flight. This covers repeated encounters, including changes of pair.

You can even [start the problem at a collision](ThreeBody/SpatialBinaryStart.lean#L27). Supply the positions, internal energy, the direction of that arrow, and the velocities of the remaining body and the center of mass. There is no need to invent a speed for either colliding body.

### 10. Can one formula cover the whole flight?

**Lean checked** · [Explanation and examples](docs/Series.md) · [Series](ThreeBody/SpatialFormula.lean#L50) · [Finite position test](ThreeBody/SpatialForecast.lean#L62) · [Every real time at nonzero angular momentum](ThreeBody/SpatialForecast.lean#L78)

Imagine two bodies colliding at noon. Their speeds grow without limit, yet we want their positions at noon. The series gives us a clock alongside the positions. Find one reading definitely before noon and another definitely after. Bring the readings closer together and bound how much the positions could vary in between.

The [test](ThreeBody/SpaceCertificate.lean#L50) checks that the time lies between those readings and that we have enough terms to meet the requested accuracy. **A passing test exists exactly for times inside the flight.** If the search keeps failing, we cannot tell whether it needs more work or whether the flight already ended at a triple collision.

[Three exact examples in Lean](ThreeBody/SpatialCaseProof.lean#L42) cover all three possible colliding pairs. An [executable Lean search](docs/Search.md) takes approximate coefficients and finds positions just before, at and just after each impact. It chose 64 terms for each of the nine queries and checked the answer with fractions. A [separate interval calculation](checks/README.md#checking-a-rational-forecast) supplied the coefficients. These are short tests. Far from the starting point, one series can require an enormous number of terms.

Lean can also [generate the coefficients](docs/Arithmetic.md). An independent calculation gave the same fraction for all 936 entries through order eight. We then [ran twelve searches from the transformed starting states alone](docs/Dyadic.md#twelve-forecasts). This time the collision examples started at contact. Lean generated more coefficients whenever the time search needed them. A separate calculation confirmed all twelve answers.

### 11. Can we keep the errors under control if we restart the calculation?

**Lean checked** · [Explanation and graph](docs/Steps.md) · [Error after each step](ThreeBody/SpaceTightChain.lean#L41) · [Positions at a chosen time](ThreeBody/SpatialAdaptive.lean#L73) · [Reproduce the calculation](checks/README.md#moving-the-center)

A series can require more and more terms as the bodies travel. Starting a fresh series nearby helps, but each restart carries forward the rounding errors from the previous calculation. **We can set a limit on those errors in advance for any number of steps**, even if two bodies collide along the way.

Take twenty equal steps on the auxiliary clock. To guarantee 80 bits of absolute accuracy in the state at the end, [one error test requires 135,687,317,688 terms](ThreeBody/SpaceTightCost.lean#L32) from the original center. Moving the center needs at most **1,820 terms** in total. Both calculations describe the same instant. The amount of ordinary time covered can be tiny. Finding the positions at a time you choose [takes another test](docs/Steps.md#getting-positions-at-a-given-physical-time).

### 12. How long can a close encounter hold up the calculation?

**Lean checked** · [Explanation and numerical test](docs/Horizon.md) · [Size bound](ThreeBody/SpatialHorizonFloor.lean#L43) · [Advance through a collision](ThreeBody/SpaceMeterCubic.lean#L52) · [Time bound](ThreeBody/SpatialHours.lean#L59)

The solver uses a second clock that lets it slow down the motion near a collision. With nonzero angular momentum we can bound how far that clock must run **before computing the trajectory**. The calculation needs the starting data and a time limit. It can handle any number of close passes and exact collisions of two bodies.

For the [seven-pass example](docs/Seven.md), twelve ordinary time units give an upper bound of about $`5.42\times10^{4674}`$ on the second clock. We can turn that time limit into a [budget for finding all three positions](docs/Plan.md). The [proof in Lean](ThreeBody/SpatialTotalTerms.lean#L49) counts the series terms needed for a search that tries every candidate interval.

For example, ask where the bodies are at time 12 within one millionth of a distance unit. The [bound on the number of steps](docs/Plan.md#what-happens-on-the-seven-pass-input) has **4,682 digits**. The guarantee applies even at a collision. It leaves a large gap between knowing a search will succeed and predicting how long it will actually take.

For a whole sequence of times, we can [reuse one table of series coefficients](docs/Reuse.md). In the seven-pass example, once that table is built, **19,651 clock comparisons narrow each search to four intervals**. The same table would cover every instant from −12 to 12. Its guaranteed size still rules out building it in practice.

### 13. Can we run the proof on ordinary starting data?

**Lean checked** · [What the program guarantees](docs/Cartesian.md) · [Rational inputs](ThreeBody/SpatialInputProgram.lean#L59) · [Computable inputs](ThreeBody/SpatialFullReturn.lean#L18) · [Run it](checks/README.md#forecasting-from-positions-and-velocities)

The [program](RunPositions.lean) takes the three masses, the strength of gravity, the starting positions and velocities, a time and a position tolerance. It selects its own coordinates, generates the coefficients and restores the motion of the center of mass. The tolerance applies to the distance between each predicted position and its true position.

If angular momentum is zero, a triple collision can end the motion. For every time before that endpoint, [a sufficiently high search limit works](ThreeBody/SpatialLimited.lean#L38). If the calculation stops at a lower limit without an answer, we still do not know whether the requested time is reachable.

At zero or positive energy, [one successful forecast can rule out every future triple collision](docs/Future.md). Compute a deadline from the starting positions, gravity and masses. If the motion reaches that time, it exists for the whole future. Every such motion eventually passes the search, but a failed attempt with a finite limit leaves the question open.

To check a time before calculating a trajectory, [run the input tests](checks/README.md#testing-the-whole-future). In a set of 495 starting states the tests guaranteed 419 requested times. They also ruled out any future triple collision in 300 cases, including 66 with zero angular momentum. The two questions are different. The bodies can reach the requested time and still collide later.

For the [seven-pass starting data](docs/Cartesian.md#the-seven-pass-input), the automatic series program is guaranteed to return positions at time 12 to within one millionth of a distance unit. A [faster calculation using Newton’s equations](docs/Twelve.md) passed all 478 steps. The final position error is below $`6\times10^{-24}`$ for each body. The [encounter check](docs/Encounters.md) also accounts for the motion between steps.

![Closest distances on 27 visits through time 49. B and C make the closest pass on visit nine.](docs/data/long-visits.svg)

The same starting data give [13 visits by time 24 and 27 by time 49](docs/LongRun.md). For the longest run, Lean checked how a successful test bounds each body’s final position and velocity to within $`10^{-50}`$. The program checked 1,888 steps. A second calculation started from the same position curves and estimated the errors independently.

How much can we change the starting data before the visits change? The [same pairs come close in the same order](docs/Transport.md) for every combination of changes up to $`2^{-41}`$ per input through time 12. For all 27 visits through time 49, we can allow $`2^{-62}`$ per input. All 22 numbers can vary independently, including the masses and the strength of gravity. The largest safe changes remain unknown.

Predicting the exact timing is harder. We tested [formulas for the seven times and distances](docs/Predictions.md). Every prediction stays within a quarter of its stated error allowance when we multiply the starting velocities by the same number within about $`2.24\times10^{-41}`$ of one.

![Distances between all three pairs. The seven approaches fall below the shaded threshold of 0.6. The fifth is closest.](docs/data/seven-passes.svg)

[Try the full calculation](checks/README.md#following-the-orbit-to-time-12). It uses a proposed series of steps and can stop if the error gets too large. We still need a way to predict a practical budget before tracing the path.

In [twelve short tests](docs/Cartesian.md#what-we-ran), all 36 position vectors passed a separate check using Newton’s equations in the original coordinates. Two of the four systems had zero angular momentum.

For several times at once, [run the shared table program](checks/README.md#many-times-in-one-run). On the seven-pass starting data it found positions at seven times between $`-8\times10^{-8}`$ and $`8\times10^{-8}`$. It used three different centers. All 21 positions passed a separate check to within $`10^{-20}`$ per body. These are short tests near the start of the motion.

### 14. What if the requested time is the exact instant of a collision?

**Lean checked** · [Six starting points](docs/Impact.md) · [Proof](ThreeBody/SpaceReadOffset.lean#L70) · [Run the test](checks/README.md#reconstructing-a-collision)

Take a collision with a known answer. Move a short distance away from it and record the positions and velocities while all three bodies are apart. Now give the solver those data and the time back to contact. **It can recover the impact positions to any positive tolerance.** We proved this for three families of inputs, one for each possible pair, starting on either side of the collision. We [ran all six cases](docs/Impact.md#returning-to-contact) and asked for an error below $`10^{-26}`$. The largest error was below $`1.31\times10^{-36}`$.

**What happens after the collision?** We [followed all six paths through contact](docs/Passage.md). In one example the first two bodies start about 3.64 × 10⁻²² units apart. They meet, then separate by about 0.00458 units. [Lean checks the error bound for each successful answer](ThreeBody/SpaceLocalCartesian.lean#L66). A separate program checked all 36 sets of positions, including the six at contact. We also tested a [second way of carrying the calculation through contact](docs/Crossing.md#testing-the-round-trip).

The solver was given the impact time. Finding the time of an unknown collision is still a separate question.

### 15. Can we reconstruct the start from the close passes?

**Lean proof and program run** · [All starting speeds in the experiment](docs/Ribbon.md) · [Working backwards](docs/Recovery.md) · [Try it](checks/README.md#checking-the-full-speed-range)

The first pass takes place at time 1.8793464531 to ten decimal places for two launches in opposite directions. The fourth pass takes place about 0.000020 time units earlier in one than in the other.

![Two different launch speeds fit the rounded first time. The fourth time distinguishes the launches.](docs/data/two-times.svg)

If the other inputs stay fixed, [any two exact readings](docs/Secants.md) uniquely identify the multiplier. With rounded readings the [program](RunMeasurements.lean) gives an interval. Up to six of fourteen entries can be wrong, even if we do not know which six. If we lose four readings and know which four, we can still tolerate three mistakes among the remaining ten. The [full rule](docs/Secants.md#missing-readings-and-mistakes) is sharp.

An [adaptive calculation](docs/Refine.md) distinguished launches whose multipliers differ by about $`8\times10^{-28}`$. The first estimates overlapped. After two more calculations, the possible ranges were disjoint even with six measurements replaced by arbitrary numbers. The other eight measurements were unusually precise, each within $`2^{-168}`$.

**What if twelve starting quantities can change together?** In the [stored quadratic model](docs/ReadingTable.md), any twelve of the fourteen exact readings identify at most one nearby state. Lean checked all 91 choices, including the loss of an entire encounter. Applying this result to the actual motion still requires bounds on how the readings change across the whole region.

</details>

<details>
<summary><strong>Escape and the motion of the remaining pair · Questions 16–23</strong></summary>

### 16. Can a finite calculation establish permanent escape?

**Lean checked two exact right triangles and small changes to all 18 starting coordinates.** In [Burrau’s triangle](docs/Burrau.md), the [1967 numerical solution](https://articles.adsabs.harvard.edu/pdf/1967AJ.....72..876S) predicted which body gets away. The hard part is following the exact starting triangle through the near collisions and excluding any later collision within the remaining pair.

![Burrau’s triangle from release to escape](docs/data/burrau.svg)

**3–4–5 triangle.** The [planar theorem](BurrauKernel.lean#L163) keeps every pair at least 1/2,500 apart for all time. From time 72 onward, masses 4 and 5 stay between 1/648 and 2 units apart. Mass 3 is at least 32 units from their center of mass at time 72. [That lower bound increases by 1.75 per unit of time](BurrauTiming.lean#L16). The heavier pair [traces a fixed ellipse ever more closely](docs/Ellipse.md). After time 72, any two units of time suffice to visit every direction.

[The full kernel run](docs/Kernel.md#reproduction) checks 3,896 steps through time 72, then joins their proofs to the argument for all future times. The final theorem has no numerical assumption. Rebuilding this large example takes a separate command after the library build. A [short Python calculation](checks/burrau/README.md) gives a second way to check the outcome. See also [other proposed proofs](docs/References.md#burraus-pythagorean-triangle).

When every position and velocity component varies independently, [a separate calculation](docs/Early.md) covers changes as large as $`2^{-55}`$ in each of 18 coordinates. It includes out-of-plane motion. Lean checks the inference from the output bounds to escape. The finite calculation for this wider range runs outside the kernel.

**36–77–85 triangle.** [Lean checks 410 steps to time 67](docs/RightTriangle.md#reproduction). Mass 36 escapes. Masses 77 and 85 stay together. All three distances stay at least 1/1,000. [The same proof](RightTriangle.lean#L21) allows a change of up to $`2^{-152}`$ in each coordinate of the positions and velocities.

### 17. Can one observation establish escape for other masses?

**Yes, when either of [two tests](docs/Escape.md) succeeds.** Both work for any positive masses in three dimensions. One uses the energy of the whole system. The other estimates how much energy and angular momentum the departing body can still transfer to the pair. Enough remaining sideways motion keeps the pair from colliding.

[Lean checks the difference](docs/Escape.md#comparison-with-lemma-6) from the September report’s Lemma 6. The energy allowance is half as large. The additional angular momentum check rules out a later binary collision. [Examples in both directions](docs/Escape.md#where-the-tests-give-different-answers) show why these tests cover different starting data.

### 18. How often do we have to look to catch an escape?

**Once per unit of time suffices for a particular kind of escape.** Suppose the pair stays between two fixed positive distances from some time onward and the third body’s distance from their center of mass grows at least linearly. Then [six comparisons of the positions and velocities](docs/Detection.md#the-six-comparisons) eventually pass at every observation. [One success](ThreeBody/SpaceFlyoutEquivalence.lean#L69) proves escape and rules out every future collision.

[Burrau’s triangle passes at time 72](Observations.lean#L23). The [36–77–85 triangle fails at time 67](Observations.lean#L38), even though the two tests above already prove escape at that moment. By time 162 the six comparisons succeed and keep succeeding. Lean proves that [without computing another 95 units of motion](docs/Detection.md#two-right-triangles).

This gives a way to recognize that outcome as we follow a trajectory. We still lack a general deadline for a successful observation. [Slower escape and repeated returns](docs/Detection.md#a-bound-when-this-outcome-fails) remain possible when this test never succeeds.

### 19. Can we start with the launch instead of waiting for an observation?

**Yes.** [Run the program](docs/Detector.md) with the masses, gravity, starting positions and velocities. It calculates the observations and tries different levels of precision. [Lean proves that some finite stage succeeds exactly when the specified escape occurs](ThreeBody/SpaceFlyoutRational.lean#L86). No assumption about total energy or total angular momentum is needed. The proof gives no practical limit on the work required.

On [two sample launches](checks/examples/escape.txt), the first passes immediately. The second sits exactly on the boundary of a strict inequality. A later measurement settles it. Lean’s kernel [evaluates the first launch](ThreeBody/SpatialKeplerExample.lean#L49). The later measurements are [runs of the verified program](docs/Detector.md#what-the-kernel-checks).

### 20. How quickly do the escaping body and the pair settle into their final motion?

The [velocity of the escaping body relative to the pair](docs/PairEnergy.md) approaches a fixed nonzero vector. The energy within the pair approaches a fixed negative number. At late times, doubling the time since launch halves the bound on the velocity error and divides the bound on the energy error by eight. [Lean verifies both rates](ThreeBody/SpatialKeplerResult.lean#L30) for every orbit recognized by the search.

**If the pair stays a positive distance apart, its orbit keeps time.** One [periodic two-body motion](docs/Kepler.md) predicts the relative position and velocity. Doubling the time divides the eventual upper bounds on both errors by four. [The proof for both right triangles](Orbits.lean) includes small changes to their starting data. It gives no numerical value yet for the final phase or error constants.

### 21. Can we prove escape when the other two bodies keep colliding?

**Yes, even if they collide infinitely often.** Put three equal masses on a line. The two on the left start at rest one unit apart. The other starts 24 units from their midpoint, moving away at unit speed. With unit gravity, [Lean proves that body escapes](docs/Ejection.md#infinitely-many-collisions). The pair stays at most 20/13 apart. Every open interval of four time units after launch contains a collision.

[Four comparisons](docs/Ejection.md#four-polynomial-comparisons) detect this kind of escape for any positive masses when the total energy in the center-of-mass frame is negative. [The launch test succeeds](ThreeBody/SpaceFlyoutSeparation.lean#L34) on the example. The original search requires a positive minimum distance within the pair, so [it can never succeed on these starting data](ThreeBody/SpaceFlyoutSeparation.lean#L75).

### 22. Can we tell which two bodies will stay together?

**The closest pair at launch can give the wrong answer.** Put three equal masses on a line. B and C are one unit apart, both at rest. A starts three quarters of a unit beyond C and moves away at speed 2.5. With unit gravity, [A escapes and B and C stay less than 1.05 apart](docs/Work.md). After time two they collide at least once every three time units.

The [proof](ThreeBody/SpatialEscapeMinimum.lean#L89) finds the best distance cutoff for one family of escape tests. In [an exact example](ThreeBody/SpatialEscapeEquality.lean#L35), two energy comparisons both land on equality. Allowing equality proves escape immediately. Requiring strict inequalities would miss it at launch for every cutoff.

[One search from the starting data](docs/Bounded.md#reproduction) covers negative, zero and positive energy. It eventually confirms escape whenever A pulls away at least linearly and B and C stay within a fixed distance of each other. B and C can collide. A separate proof is needed to tell whether they do.

### 23. Can two measurements prove escape without identifying a body?

**At negative energy, a big enough change in the longest distance proves that somebody escapes.** The longest side can belong to different pairs at the two times. In [one checked example](docs/Bounded.md#two-measurements-without-naming-the-escaping-body), an initial diameter of at most 25 and a later diameter of at least 47 within 33 time units suffice, given bounds on the masses, energy and gravity. A reading of 46 leaves the test inconclusive.

</details>

<details>
<summary><strong>Collisions, near misses and changes in speed · Questions 24–28</strong></summary>

### 24. Can we predict each close pass if the distances shrink toward zero?

**Yes, for an escaping body with a bounded pair whose relative angular momentum tends to zero.** [Every sufficiently late cycle](docs/Radial.md#when-the-limiting-motion-is-a-line) has exactly one closest approach and one farthest point. A fixed schedule predicts when both happen. Doubling the time divides the bound on the timing error by four and the upper bound on the closest distance by sixteen. The closest distance may be zero.

### 25. Can a program always tell a collision from a near miss?

In [one family](docs/Axis.md), a sideways speed of exactly zero produces a collision before time 4. Every nonzero speed in the stated range prevents contact forever. Halving a small speed cuts the closest distance to about a quarter.

**How we specify the speed matters.** Given a fraction, the answer is immediate. If a program supplies the speed to any requested precision, [Lean proves no algorithm can always decide](docs/Names.md) whether the pair collides before time 4. Even a guarantee that the speed is a fraction with a power of two in the denominator is insufficient.

### 26. How close can two bodies get without ever touching?

**Name any positive distance. B and C will pass closer than that infinitely often without touching.** Place B and C one unit apart and A 500 units from their midpoint. Give all three the same mass. Send A outward [along the specified direction](docs/NearMisses.md#starting-positions-and-velocities) at any speed of at least one. Give B and C [opposite sideways velocities](ThreeBody/SpatialAverageExample.lean#L59). With the right choice the distance at closest approach tends to zero. All three avoid contact at every future instant.

[The angle of escape](docs/Torque.md) explains the rate. In this example, the pair comes closer and closer to moving along a line. That line meets the escape direction at an angle that is neither zero nor a right angle. Multiply the distance at each closest pass by the fourth power of the elapsed time. At unit launch speed, [the result tends to a number between 0.04 and 0.06](ThreeBody/SpatialAverageExample.lean#L65).

### 27. Do energy and angular momentum tell us how close the passes can get?

**Even together they give no positive lower bound.** Choose any three positive masses and any total energy. In a plane you can also choose [any signed angular momentum](ThreeBody/SpatialAverageLevels.lean#L30), including zero. For [motion that leaves the plane immediately](ThreeBody/SpatialAverageLevels.lean#L50), choose any positive magnitude of angular momentum. In each case one body can escape while the other two make infinitely many near misses.

We can also [choose the starting separation](docs/GapScale.md) of the pair if it is small enough. For this family, the constant in the closest-pass formula lies between two multiples of the **seventh power** of that starting separation. The multipliers depend only on the masses and gravity. We can make the constant arbitrarily small by choosing new starting conditions with the same energy and angular momentum magnitude.

### 28. What keeps changing during a permanent escape?

**It matters where the observer sits.** From the center of mass of the remaining pair, the escaping body approaches a fixed velocity. From the two moving bodies, [both relative speeds can settle down](docs/Speeds.md#when-both-speeds-can-settle-down) in just one geometry. The pair must approach a circle and the escaping body must leave perpendicular to that circle’s plane.

For [both right triangles](Orbits.lean#L47) the speeds keep changing within finite bounds. For the [shrinking near misses](ThreeBody/SpatialPassageExample.lean#L56), all three speeds exceed any chosen bound together, infinitely often. In both situations the two long distances divided by time approach the same positive number. This distinction [matters when reading a summary of the classical classification](docs/Speeds.md#comparison-with-the-literature).

There is a second effect if we track **only the distances**. In every sufficiently late interval of one limiting period, [A gets closer to one companion while moving away from the other](Orbits.lean#L66). At another time both distances grow. The same companion sees A approach in every such interval, at more than 8 distance units per unit time for Burrau and more than 22 in the second triangle. [Lean checks the local highs and lows of that distance](docs/Reversals.md#what-the-observer-measures).

</details>

<details>
<summary><strong>Choosing launch velocities and measuring their effect · Questions 29–33</strong></summary>

### 29. Can we calculate the launch that produces those near misses?

**Yes, for the equal-mass example in question 26.** If A leaves at speed one, the sideways velocity of C relative to B is about **−0.000001804**. Lean proves [exactly one value between −0.01 and 0.01](docs/Tuning.md#what-is-unique) gives the required limit. Change it even slightly within that interval and the late passes stay a positive distance apart.

The [short estimate](docs/Tuning.md#run-the-examples) gets within 0.0000000005. A [more precise calculation](docs/Wave.md) uses just the initial positions and the specified speed or energy. In the speed-one example it narrowed the answer to an interval less than $`7\times10^{-26}`$ wide. Lean proves the guarantee for every successful calculation. The specific numbers come from running the program.

### 30. What happens if we change the sideways velocity?

Choose the first, tenth or millionth pass. In the equal-mass family in question 29, there is [exactly one sideways velocity](ThreeBody/SpatialTuneResults.lean#L46) that makes B and C collide on that pass. The velocities decrease toward the launch where B and C keep missing each other by smaller and smaller distances. All other velocities in the tested interval keep the pair a positive distance apart for the entire future.

**We can also bound the closest distance over all future time.** Find the nearest collision velocity or the limit of those velocities. If the difference from the starting velocity is $`d`$, the [greatest lower bound on separation](docs/Collisions.md#how-close-can-they-ever-get) lies between $`0.246d^2`$ and $`0.254d^2`$.

**How much does a small error matter?** Near the limiting velocity, halving that difference makes the smallest future gap about a quarter as large. [Lean gives the exact multiplier](docs/Sensitivity.md#one-multiplier-for-all-three) and explains how the prediction changes when we aim for a particular pass.

For [an exact rational example](docs/Collisions.md#an-example-with-exact-starting-data), start B and C one unit apart and set the sideways velocity to −0.000001805. With A leaving at speed one, B and C pass within $`10^{-18}`$ units of each other infinitely often. They always remain more than $`2\times 10^{-19}`$ units apart. The proof uses ideal point masses.

### 31. Can we choose how close the bodies will get?

**Yes, in the same family.** Choose a gap up to 0.000024750625 times the pair’s starting distance. For any positive target in this range, [exactly two starting velocities](docs/Aiming.md#two-answers-to-an-exact-question) give that gap on a particular pass. There are also exactly two velocities for which the successive gaps tend to the target. In this second case, the lower velocity guarantees that the pair always stays at least 96% of the target distance apart.

In [one fully checked example](docs/Aiming.md#an-example-checked-in-lean-including-the-numbers), both starting speeds can vary. Every sufficiently late close pass comes within 4% of $`2^{-50}`$ times the starting distance. [A separate calculation](docs/Aiming.md#results-from-running-the-program) targeted $`2^{-152}`$. Its numerical output depends on the Lean runtime.

### 32. How close together are the collision velocities?

Double a large pass number and the space between consecutive collision velocities falls to about an eighth of what it was. [Lean proves the exact multiplier](docs/Spacing.md#how-far-apart-are-the-collision-velocities).

That explains why the direction of a small velocity error matters. Below the limiting velocity, halving the error cuts the closest distance to about a quarter. Above it, the closest distance can be zero. Even if we exclude collisions, [the full range of ratios to the cube of the error](docs/Spacing.md#what-happens-after-a-small-error) is possible in the limit.

### 33. Can we predict the final rotation or choose it in advance?

Let the pair start at rest and send the distant body outward. It pulls a little more strongly on one member of the pair, enough to leave them rotating. [A calculation from the starting data](docs/Spin.md) bounds their final angular momentum. We can also work backward from a desired rotation or a desired gap on late passes.

For a gap of $`10^{-24}`$ times the initial distance, [a program run](docs/Spin.md#an-example-with-room-to-round) found two small intervals of launch velocities. The width test gives an error of at most 1.1% throughout either interval. The lower one also keeps the pair apart forever. Lean proves the accuracy test. The printed intervals rely on the runtime.

</details>

<details>
<summary><strong>Collision risk and the timing of close passes · Questions 34–40</strong></summary>

### 34. How often does the pair get very close?

Choose the sideways velocity uniformly between −0.01 and 0.01. [The chance of a visit within a small distance](docs/Chance.md#the-cube-root-law) is approximately proportional to the cube root of that distance. Lean proves the exact limiting ratio. The calculation counts each starting velocity once, regardless of the number of visits.

Exact collisions and the single launch with shrinking gaps occupy [zero length on the velocity axis](docs/Chance.md#could-exact-collisions-explain-the-result). The same answer holds if we keep only flights with positive clearance throughout the future.

### 35. Can we tell which pass will be closest?

[The starting velocity gives a complete answer](docs/Closest.md) for the escaping family. There can be a single closest pass, a tie on two consecutive passes or no closest instant. In the last case every pass comes closer than the last one. The gap may stay above a positive limit.

Between any two consecutive collision velocities, [one setting gives the largest possible clearance](docs/Closest.md#how-much-room-is-there-between-collisions). It puts the two passes in a tie. That setting lies between 49.6% and 50.4% of the way across the interval.

### 36. How long does it take to see a close approach?

Pick a tiny target distance. Among the launches that ever get that close, [Lean proves how many will have done so by a given time](docs/Waiting.md) as the target shrinks. Making the target 64 times smaller roughly doubles the time needed to see half the successes. It also cuts the number of successful launches to about a quarter.

[The same curve](docs/Waiting.md#a-clock-set-by-one-orbit) applies when counting passes. Each launch counts once, even if the pair returns often. At any one finite distance these limits give no error bar or deadline for every flight.

### 37. Can we predict the closest pass nearly 20,000 passes in advance?

For [a particular set of velocities](docs/Precision.md#set-up-the-launch), the two bodies come closest on the **19,640th pass**. This is the minimum over every instant in their future. Across a wider range of inputs, [22 distinct settings](ThreeBody/WaveSevenResults.lean#L25) produce a collision and 21 more give two equally close passes. The [calculation](checks/moments/README.md) covers every outward speed in the stated range.

The [probability bounds](docs/Risk.md) allow errors in both velocities. Lean checks the numbers in the [order-five](docs/Boxes.md) and [order-seven](docs/Precision.md#how-the-forecast-works) proofs. The separate [higher-precision estimates of the limiting velocity](docs/Spin.md) still rely on running the evaluator.

### 38. What if some velocities are more likely than others?

With a continuous probability density positive at the limiting velocity, the [chance of success changes in proportion to the density there](docs/Sampling.md). Among successful launches the waiting-time curve keeps the same limit. Lean proves [exactly when that conclusion persists](docs/Sampling.md#an-exact-test-for-less-regular-sampling) for a much wider class of distributions.

[A counterexample](docs/Sampling.md#a-counterexample-where-collisions-have-probability-zero) assigns zero probability to every individual velocity. It still changes the distance dependence from a cube root to a fourth root. Almost every success then happens on the first pass as the target shrinks. Among the remaining late successes, [doubling a late deadline leaves one quarter still to come](docs/Sampling.md#what-survives-even-when-the-test-fails).

### 39. When will the pair make its closest passes?

[Every closest time](docs/Windows.md#predicting-the-times) grows like the inverse square root of the launch error as the velocity approaches the limiting value from above. Reduce the error by a factor of four and the wait roughly doubles. A [ten-unit observation window](docs/Windows.md#why-a-short-observation-works) gives a prediction even without knowing exactly where the pair is in its orbit.

Measure the [first and last times](ThreeBody/SpatialProfileQuarter.lean#L28) the separation is at most a quarter of the distance that the closest passes approach in the long run. Their ratio, last divided by first, tends to **√3**. The proof includes velocities that lead to an actual collision. [See the curve and its limits](docs/Windows.md).

### 40. Can a velocity reading be too imprecise to choose a pass?

Yes. [One reading](docs/Precision.md#how-much-precision-does-the-forecast-need) is consistent with the 19,640th pass alone, the next pass alone or a tie. [Lean proves that both answers are needed](ThreeBody/SpatialNoiseResults.lean#L32). Every launch covered by this reading avoids collision.

A device may also [change the velocity it delivers](docs/Risk.md#how-a-device-could-change-the-probability-of-exact-contact). An adjustment of at most $`10^{-18}`$ that sends many requests to the same velocity can raise the collision probability from zero to 44 in a million. This is the largest possible value under those assumptions.

</details>

<details>
<summary><strong>Repeated encounters and final motion · Questions 41–46</strong></summary>

### 41. Can the same energy and momenta give different collision histories?

Yes. For [a range of launches that lead to escape](docs/Recurrence.md#can-the-energy-and-momenta-settle-it), start with a pair that collides repeatedly forever. Keep every mass and position, the energy and both momenta fixed. [Arbitrarily small velocity changes](ThreeBody/SpatialKickRelease.lean#L63) can reduce the number of collisions to a finite number. The same body still escapes.

### 42. If the pair comes closer and closer, how can it keep missing?

The distant body’s gravity can leave the pair just enough sideways motion to miss on every late pass. [The direction and offset of the departing body](docs/LongRange.md#how-close-are-the-near-misses) determine which estimate applies. The proof examines distances proportional to $`t^{-4}`$, $`t^{-6}`$ and $`t^{-8}`$ at successive closest approaches. [When all the applicable terms vanish](docs/LongRange.md#why-the-symmetry-must-be-exact), an exact symmetry forces repeated collisions.

### 43. Can repeated close encounters tell us who escapes?

**At zero or positive energy, yes.** If the same pair comes within one fixed distance at arbitrarily late times, [the third body must escape and the pair must stay together](docs/LateReturns.md#even-a-bounded-return-is-enough). For rational inputs, [a search from the starting data](ThreeBody/SpaceFlyoutCoulombScreen.lean#L99) eventually confirms every case of arbitrarily late collisions at these energies. A general deadline for an answer remains open.

### 44. What can we tell if we only know how spread out the bodies are?

Suppose we know the masses and gravity, and the solution lasts forever. [The moment of inertia over time](docs/FinalMotion.md) distinguishes all seven long-term outcomes. It also gives the mass of the body that separates from a pair, even if that pair slowly drifts apart. Equal masses can leave the identity ambiguous. [The example with masses 3, 4 and 5](docs/FinalMotion.md#example-with-masses-3-4-and-5) shows the calculation.

### 45. Can a tiny sideways motion prevent every collision?

[Yes, in this family](docs/VelocitySphere.md). Start with two equal masses one unit apart and a third far away. Hold the energy, momenta and initial expansion rate fixed. Exactly two velocity choices produce a collision, and both produce one in every 13 time units. Everywhere else the pair misses forever. Double the sideways speed and the closest distances are about four times as large.

### 46. If the velocities are rational, can a computer always tell whether the pair collides?

[It depends on the input](docs/FixedData.md). In this example, given the actual fractions, one numerator settles the question. Given a program that supplies those fractions to any requested accuracy, even deciding contact in the next 13 time units can be impossible. The estimates can eventually become exact without telling us when.

</details>

<details>
<summary><strong>What measurements of size and distance reveal · Questions 47–56</strong></summary>

### 47. Can we throw away most of the measurements?

[Yes, for the seven outcomes](docs/SizeSamples.md). At each nonnegative integer time record just the whole-number part of the square root of the moment of inertia. With the masses and gravity known, the entire list determines the final motion. Any finite number of readings can be wrong. No fixed number of readings is claimed to suffice.

### 48. Can the record reveal the energy without a list of masses?

[Sometimes](docs/EnergyRecord.md). Suppose the true inertia grows beyond every bound and stays there. Compare consecutive changes over two time intervals whose lengths differ by a factor of √2. If either comparison keeps varying without approaching a finite limit, exactly one energy fits. This takes continuous observations at arbitrarily late times. Lean checks it for [two right triangles](Readings.lean) and [a motion with repeated collisions](ThreeBody/SpaceFlyoutCoulombEchoCases.lean#L60).

### 49. Can two size records agree at first and then split at a collision?

[No](docs/FiniteRecord.md). If they agree on any open time interval, they agree throughout their lifetimes, including through binary collisions. In fact, the starting value and enough exact derivatives already settle this comparison. The same finite number of derivatives works for every pair of launches from distinct positions, even if the masses differ.

### 50. If the escaping body slows to zero, does the pair settle into a predictable orbit?

[Yes](docs/SlowPair.md). If one body goes to infinity while the other two remain a bounded distance apart, the pair approaches a unique periodic relative motion with a fixed timing. Even a straight-line limit that repeatedly reaches zero separation is possible. The actual bodies can miss each other on every pass.

### 51. Can we weigh all three bodies from the size graph?

[In certain cases](docs/Weigh.md). We need the total mass and gravity. The test uses the growth of the graph and its smaller, repeated variations. It identifies the escaping mass and the two masses left together, up to interchanging those two. Lean checks [both right triangles and their nearby launches](Readings.lean#L41). For these examples a finite number of exact derivatives at launch already suffices. We don’t yet know how short that list can be.

### 52. What if I measure all three distances separately?

[Their first five derivatives and starting values](docs/SideRecord.md) determine the three graphs, the lifetime of the motion and which bodies collide when. Compare launches with the same masses and gravity. If any two of the three sides differ in length at the start, order three suffices. [An exact test](docs/SideRecord.md#run-the-test-in-lean) uses the starting positions and velocities alone.

### 53. Can we weigh the bodies before we know which one will escape?

[Yes, from six readings](docs/SixReadings.md) if the bodies start from rest, form a triangle with positive area and have at least two unequal sides. Measure the three lengths and their second derivatives right as the bodies begin to move. Given gravity, these determine the mass at each corner. [The solver](docs/SixReadings.md#run-the-solver-in-lean) can also tell us when no set of positive masses fits.

### 54. Can we identify which bodies collided from a graph of the system’s size?

[Yes, in certain cases](docs/ImpactRecord.md). Suppose the mass left out of the collision differs between two contacts and the size is changing at one of them. The exact graph near each contact identifies the three masses and the mass left out each time, given gravity. [One worked example](docs/ImpactRecord.md#two-different-pairs) has the mass 8 collide with 32 and then with 1. Two isolated size readings would give much less information.

### 55. Can two different motions look the same in all three distance graphs?

[Only in one case](docs/SameMotion.md#when-are-there-two-motions), if the masses and gravity stay fixed and we identify motions related by one fixed change of reference frame. A triangle that stays equilateral can turn in either direction. Even after measuring just the lengths and their first two derivatives, [at most two motions fit](docs/SameMotion.md#why-two-is-the-most-we-can-get). With unknown masses and known gravity, [six measurements at rest or fifteen in motion](docs/SameMotion.md#if-the-masses-are-unknown) identify the masses and the motion for any triangle of positive area with at least two unequal sides.

### 56. How can a single size graph reveal all three bodies?

Suppose one body recedes at least linearly while the other two stay within a bounded distance and collide arbitrarily late. The graph bends sharply near each collision. [Seven exact quantities](docs/LateWeights.md#the-seven-quantities) describe that bend and give the masses from arbitrarily late matches, assuming known gravity. [An eighth quantity](docs/OneGraph.md#why-the-eighth-quantity-helps) tells us which unequal partner approached from which side in this setting. The complete graph determines the whole motion up to labels, a reference frame and one scale if gravity is unknown.

</details>

<details>
<summary><strong>Identifying orbits from a collision or a short observation · Questions 57–58</strong></summary>

### 57. Can we identify the orbit from just one collision?

**Yes, if we know the three masses and gravity.** Two bodies meet while the third stays separate. A single graph of the moment of inertia tells us how widely the masses are spread. Its shape near the collision determines the full motion up to a change of frame and exchanges of equal masses. We don’t have to know which bodies met.

Ordinary time derivatives can blow up at the collision. Write $`t=\tau+u^3`$, where $`\tau`$ is the collision time. Expand $`I(\tau+u^3)`$ in powers of $`u`$. A record through order 16 gives the exact coefficients from the constant term through $`u^{16}`$. Some terms always vanish. Each coefficient describes the graph at the same instant.

#### Known masses and gravity

The [19-page paper](papers/reading/Inertia.pdf) gives both theorems on page 2. Lean checks the minimum in each case.

| What else do we know? | Minimum guaranteed order | Why the preceding order can fail |
| --- | --- | --- |
| Total energy in the center-of-mass frame | [16 for every mass list and every energy](ThreeBody/SpatialFourthUniversal.lean#L51-L67) | For each choice, [two motions agree through 15](docs/SharpOrders.md#when-the-masses-are-known) even with the same pair and time of first collision. See page 9. |
| No separate energy measurement | [20 to cover all mass lists](ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L47-L66) | For one fixed list of unequal masses, [two motions with different energies agree through 19](docs/MoreOrbits.md#two-motions-with-the-same-three-masses). See pages 10–12. |

**What breaks the tie at 20?** The size graph adds two contributions. One comes from the distance between the colliding bodies and the other from the distance between their center of mass and the third body. In the example on page 10 their differences cancel through order 19. At order 20 they cancel only partly. With [the total energy known](docs/AnyContact.md#what-to-measure), the two motions are already distinguishable.

**When does 16 work without the energy?** Some mass lists need [fewer than 20 orders](docs/Twenty.md#how-much-do-we-have-to-measure). Divide the heaviest mass by the sum of the other two. Order 16 works exactly when this ratio is below [the threshold for that split](docs/Thresholds.md#all-positive-masses) or the two lighter masses are equal.

**Where does 16 first fail?** [The lowest threshold](docs/CriticalMass.md#the-cutoff) is about 11.70128794. At that exact threshold, only one split needs 18. The smaller body has about 48.617872% of the combined lighter mass. Just above it, [one interval of splits needs 18](docs/CriticalMass.md#just-above-the-cutoff) and every other split still gives 16. Lean gives rigorous bounds to 120 decimal places for the heavy ratio and 60 for the split.

**Can we write the threshold exactly?** Yes. [Divide 11 by a specified root of a polynomial](docs/CriticalAlgebra.md). Lean proves that the smallest possible polynomial degree over the rationals is 401 for the heavy ratio and 802 for the smaller share. Neither number can be built from rational numbers with arithmetic and roots, even if intermediate steps can use complex numbers.

**How quickly does that interval grow?** Divide a million units between the two lighter bodies. Of the 500,000 possible splits, [six require order 18](docs/MillionSplits.md) if the heavy body has 11,701,288 units. Give it another 12 and the count rises to 78. Lean checks all the splits by proving where the interval begins and ends. A [search in Lean](docs/GridSearch.md) finds the full interval in at most 34 tests, even when we have no proposed endpoints.

**Can we calculate the answer for a particular mass list?** [Enter the three masses](docs/MassTest.md#try-the-calculator). With 3, 4 and 5 the answer is 16. With 7000, 41 and 59 it’s 18. The calculator uses exact rational arithmetic and also accepts [two ratios](docs/MassTest.md#two-ratios-are-enough) that cover some irrational masses.

**How often do we need the last two orders?** Fix the two lighter masses. [At most three choices for the heaviest mass](docs/ThreeRatios.md) require going past 18. [The smaller body’s share of the combined lighter mass](docs/LightSplit.md#the-count) tells us the exact count. With 41 and 59 the exceptional orders are 20, 19 and 20, in that order. With 417 and 583 just the two 20s remain. With 42 and 58, order 18 always suffices.

**What if we know only the first few digits of the split?** Keep the heaviest mass at 15 times the sum of the others. If the lighter masses are integers with a known, sufficiently large total, [an error smaller than half a mass unit is necessary and sufficient](docs/Thresholds.md#integer-masses-for-the-lighter-pair) to guarantee the right order for every split. With real masses, [even a procedure that keeps asking for more digits can get stuck](docs/Thresholds.md#arbitrary-real-masses).

**Can rounding hide the difference?** Suppose the two lighter masses are positive integers totaling at most 100,000. For a single reading of that share, [rounding to 29 binary places works, 30 can fail, and 31 or more always works](docs/LightSplit.md#what-rounding-changes). At 30 places two shares that need different counts land in the same rounding interval.

**How hard is it to tell 16 from 18?** With masses 41, 59 and a rational third mass at least 59, [a single threshold decides](docs/TwoSigns.md). The simplest polynomial with rational coefficients that vanishes there has degree 29. On the full range, two polynomial signs suffice. No single polynomial sign works even if we allow a higher degree.

**What if the mass measurement has an error bar?** Divide the heaviest mass by 100. Suppose the resulting fraction has a denominator of at most a million in lowest terms. An absolute error of at most $`2^{-38}`$ in this ratio [always lets us choose the right order](docs/MassPrecision.md). Twice that absolute error can leave both answers possible. [Try a measurement](docs/MassPrecision.md#try-a-reading) to see which fractions fit.

**What if the instrument rounds the ratio directly?** [The first two precisions that work tell us every precision that works](docs/Rounding.md). With a denominator limit of two million, 34 binary places suffice, 35 through 40 can each fail, and 41 or more always suffice. Keeping the earlier readings preserves the answer.

#### Time reversal

**Would the motion look the same in reverse?** [Three numbers in the size graph tell us](docs/Reversal.md#three-numbers). If the coefficients at 3, 13 and 15 all vanish, one change of frame and a possible exchange of equal masses make the whole motion match its reverse about the collision. If any one is nonzero, [order 19 already identifies the orbit](docs/Reversal.md#why-order-19-matters) when we know the masses and gravity.

**Could we test that with fewer numbers?** With unknown masses, [two coefficients can fail](docs/ThreeNumbers.md#why-two-can-fail). This holds for any choice of orders, even if we choose the second after seeing the first answer.

#### How many readings and how many possible motions?

**How many different motions could explain the same measurements?** When the two colliding bodies weigh the same, [as many motions as there are real numbers](docs/FiniteOrbits.md#infinitely-many-motions-through-order-15) can agree through order 15. They can even share the same energy, angular momentum vector and collision date. At 16, [the list always drops to 120 or fewer](docs/FiniteOrbits.md), even if we don’t know the masses, gravity or any conserved quantities.

**How many numbers do we need without the masses?** [Nine exact coefficients](docs/NineNumbers.md) at orders 0, 3, 4, 6, 8, 10, 12, 14 and 16 leave at most 480 orbits. A continuum of possibilities can remain after any eight questions, even if you choose each order based on earlier answers and know the exact time of the first collision.

**What if we know the masses and gravity?** [Six exact coefficients](docs/SixNumbers.md#which-six) at orders 0, 3, 6, 8, 10 and 16 always give a finite list. Five can fail. We assume every candidate has a binary collision then. If we also know the energy and angular momentum, [three or four suffice](docs/SixNumbers.md#if-you-already-know-more).

**Why take a size measurement after those six readings?** In a [four-orbit example](docs/ThreeNumbers.md#why-the-last-measurement-matters), every possible seventh coefficient leaves at least two motions tied. A nearby size measurement can still distinguish them. The example works whenever at least two masses differ.

**How precise must one extra reading be?** For masses 3, 4 and 5, the worst-case error allowance shrinks by a factor of 100,000 when you measure ten times closer to impact. [Five different rates occur](docs/SixNumbers.md#how-accurate-must-it-be) across all possible mass lists. Only the final reading can have error in this test.

**Can we tell which records leave infinitely many possibilities?** Yes. With the numbers through 15, [two checks on the measurements](docs/FreeDirection.md) decide whether order 16 can vary over a whole interval. If neither check passes, at most 240 orbits fit at the collision date. The ambiguity comes from a direction of sideways motion that the size graph can hide.

**Can we see several of those possibilities?** [Five motions agree through order 17](docs/MoreOrbits.md#five-motions-one-record), each with different masses, energy and angular momentum. Three other motions agree through 19. Even if we weigh all three bodies and know gravity, [two motions can still match through 19](docs/MoreOrbits.md#two-motions-with-the-same-three-masses).

#### Unknown masses and the limits of measurement

**What if we don’t know any of the masses?** Through order 16, [there are at most two possible orbits](docs/TwoOrbits.md#how-many-orbits-fit) if we know the energy and angular momentum magnitude. [Two different mass triples](docs/TwoOrbits.md#two-escaping-systems) produce this ambiguity. In each case the third body escapes while the pair stays together. When the size graph has a nonzero slope at the collision, knowing either energy or angular momentum suffices for the bound of two. Knowing neither leaves at most four possibilities.

**What happens when the size graph is flat at the collision?** A zero slope makes the problem harder. Even with the energy given, [three orbits can fit through order 17](docs/ThreeChoices.md#three-orbits-fit-the-same-collision-record). The same is possible with the full angular momentum vector given instead. Four is the upper bound for each. We don’t know whether four can occur.

**What would one more reading buy us?** Once we know the numbers through order 16 exactly, [one sufficiently accurate nearby measurement](docs/FiniteOrbits.md#one-more-size-reading) picks out the whole size graph, including every collision date. We don’t yet know how much precision to ask of the instrument. Different orbits can also draw the same graph.

**Can one more derivative tell the two apart?** Draw one line through the colliding pair and a second from the pair’s center of mass to the third body. If the squared cosine of the angle between those lines is changing at collision, order 17 settles the question. If its rate is zero, the same two orbits still fit. With energy and angular momentum given, [six coefficients of the graph let us check this](docs/AngleTest.md#the-six-coefficients) without seeing the lines. [Examples show exactly why 16 can fail and 17 works](docs/SharpAngles.md#when-the-angle-is-changing).

**How long can a tie last?** Even with the energy and angular momentum given, [two orbits can match through order 23](docs/LongMatch.md). In one, the colliding bodies have a mass ratio above 100,000 to 1. In the other, the ratio is below 2 to 1. Order 24 settles these examples. We don’t know what order always suffices.

**How accurate would a measurement have to be?** For those two alternatives we know the [exact threshold over short intervals](docs/LongMatch.md#what-if-the-instrument-has-a-small-error). Halving the observation window calls for roughly 256 times better absolute accuracy.

**Can the graph tell us the sign of the energy?** With only the collision date, the identity of the pair and the gravitational constant, [orders 0 through 25 can agree exactly for opposite signs of energy](docs/HiddenEnergy.md). Order 26 distinguishes the two examples in that comparison. We also know [how much measurement error is tolerable](docs/HiddenEnergy.md#what-applies-to-other-motions) for any two given predictions that agree at one instant and differ elsewhere.

**How often do we have to measure?** Suppose we already have a finite list of possible motions and know the maximum error in each size reading. Over a sufficiently short interval, [the center alone or the two endpoints](docs/ThreeChoices.md#choosing-when-to-measure) preserve every decision we could guarantee by watching continuously. [Three equal masses on a line](docs/ThreeChoices.md#where-one-reading-fails) show why one date can fail. If the dates must work at every accuracy, we may need both endpoints and the center.

#### What the colliding pair can tell us

**What if the two colliding bodies have equal mass?** Suppose we know the masses and gravity. We can now recover the energy from the size graph. The [least order is 12 or 14](docs/SharpAngles.md#when-the-colliding-bodies-have-equal-mass), depending on how heavy the third body is. The whole orbit requires 16 in the worst case.

**What if we only have a list of measurements?** [Eleven numbers](docs/AllOrders.md#could-any-collision-produce-these-numbers) must account for all of them. If a different candidate works for each finite beginning of the list, one real motion can produce the entire list. [Try it with three equal masses](docs/AllOrders.md#try-three-equal-masses).

Additional information about the motion can settle the question. In a [launch with three unit masses](docs/OneGraph.md#an-observation-window-you-can-predict), seven exact quantities at any positive-time collision of the bounded pair identify both the motion and the masses up to scale. An independent calculation puts the first collision at about 3.262.

With unequal partners, [two different motions can agree on all seven](docs/AxialContact.md#why-the-eighth-reading-matters). In a [launch on a line with masses 3, 4 and 5](docs/AxialContact.md#three-different-masses), **eight** quantities identify the entire orbit. Lean guarantees such a collision in every open interval of length 4/3 from launch onward. [Interval arithmetic](checks/research/axial_record.py) puts the first at about 0.371. Six quantities are limits from nearby times. We still need error bounds for noisy measurements.

How heavy can the pair be? With the same alignment, slope and energy assumptions, the eight readings work for **every split** of the pair’s mass up to about **6.71935 times the mass of the third body**. Above the [exact cutoff](docs/AxialThreshold.md#the-exact-boundary), some splits fail. At 6.72, [two distinct systems](docs/AxialThreshold.md#two-numerical-checks) have the same first collision time and give all eight readings exactly. Their size curves differ when observed for longer. The [ninth reading](docs/AnyContact.md#if-the-masses-are-unknown) also agrees for these systems.

With those same assumptions, [the least order guaranteed to work](docs/SharpOrders.md#when-the-masses-are-unknown) is **12** up to and including the cutoff, and **14** above it. The higher order also works for [many tilted collisions](docs/SharpOrders.md#two-ranges-of-angles). Near the cutoff, two different launches can produce such similar graphs that measurement precision becomes a serious issue.

### 58. Can one measurement tell several proposed orbits apart?

**Yes, if the list is finite and the size histories differ.** In any common time interval of positive length, there is [a rational observation time with room for error](docs/OrbitTest.md#how-to-tell-a-finite-list-apart) in the clock and the reading. The proof leaves the actual error limits unknown. For a countable list, one exact reading works outside a countable set of times. [Different orbits can have identical size histories](docs/OrbitTest.md#why-the-orbit-and-the-size-graph-can-disagree), so the distinction matters.

</details>

## How to check the proofs

For the three new papers use the separate checks for [turning planes](papers/turning/README.md#replay-the-proof), [escape identities](papers/escape/README.md#reproduce-the-proof) and [prescribed rates](papers/prescribed/Verification.md). Their declarations are outside the library totals below.

With Git and [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/flyryan/three-body-lean.git
cd three-body-lean
./verify.sh
```

The [verification script](verify.sh) builds the main library and replays its **4588 proof modules** in Lean’s kernel. The [proof index](docs/ProofIndex.md) links all **21993 named declarations** in the library’s axiom audit to their source, including the [supporting steps](docs/AuditCoverage.md) in larger proofs.

**The one-orbit proofs have a separate build.** Start with the [equations in positions and velocities](albouy/problem3/ordinary/Verification.md#rebuild-and-replay). Reuse that build for [one observation with time](albouy/problem3/time/README.md#reproduction) or [several dates](albouy/problem3/dates/README.md#reproduction). The [collinear classification](albouy/problem3/line/Verification.md#rebuild-the-lean-proofs) also uses the first build. All four proofs have had separate AI-assisted checks and fresh Lean kernel replays.

**The [turning-plane proof](albouy/Wintner/README.md#check-the-proof) has a separate build.** Its 781 modules include the four-body case and examples for every number of bodies above three. Some modules are shared with the constant-inclination proof. The [four-body result with a repeated limiting velocity](albouy/Wintner/paired/README.md#reproduction) has a separate check using the same environment. The [construction](albouy/Wintner/paired/arrival/README.md#reproduction) adds 33 modules to that build. The [prescribed triangle and one-snapshot tests](albouy/Wintner/paired/triangles/README.md#reproduction) use both builds. The [angular momentum check](albouy/Wintner/paired/rotor/README.md#reproduction) builds on the triangle and determinant tests.

The [velocity diagram test](albouy/Wintner/diagram/README.md#run-the-test) builds its own 990-module dependency set, including the exact checks for rational inputs.

The [collinear velocity proof](albouy/Wintner/shear/README.md#how-the-result-was-checked) includes the offset test and constructions for every real shear.

The [equal-spacing check](albouy/Wintner/steps/README.md#how-the-result-was-checked) includes the full turning-plane criterion and tests the mass and velocity calculator in any label order.

The [uneven-spacing check](albouy/Wintner/uneven/README.md#what-is-checked) covers independent mass ratios, a rational example, and fixed-plane motions that realize the prescribed velocities. A separate extension checks the calculator.

The [mass count](albouy/Wintner/uneven/masses/README.md#check-the-proof) uses one polynomial for all spacings. It gives an open dense set of mass lists forcing a fixed plane and a lower bound from genuine turning motions.

[The spacing check](albouy/Wintner/uneven/masses/spacing/README.md#check-the-proof) counts possible assignments when the gaps are also chosen from a list. It gives an exact test for the order A, B, B, A, including equal masses.

[The four-mass proof](albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof) rules out a turn for masses proportional to 1, 2, 3 and 4 in every order, including the central spacing patterns that the count leaves open.

[The general test](albouy/Wintner/uneven/masses/spacing/profiles/README.md#when-is-a-turn-possible) asks when a prescribed velocity diagram allows a turn. Outside three exceptional shear values, the two outer masses must agree, the two inner masses must agree and the two velocity pairs must have a common midpoint. These conditions also suffice.

[The finite list theorem](albouy/Wintner/uneven/masses/spacing/profiles/finite/README.md#why-672) bounds the two missing scales at zero shear. For unpaired masses it gives at most 576 late motions there and 96 at nonzero shear, for any fixed positive gravitational constant.

The [spacing theorem](albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md#a-sharp-spacing-threshold) gives a sharp cutoff for the middle gap. Above it and at equality, every turn has the same reversal symmetry at all times. The [paper](albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/VelocitySites.pdf) also treats gaps close to 2, 1, 3 and gives exact tests on a dense set of rational inputs.

**The [three papers on preserved algebraic conditions](albouy/problem3/Verification.md) have a separate build.** The full proof has 848 mathematical modules. The two smaller packages overlap with that proof. Each package has had two separate AI-assisted checks and fresh Lean kernel replays. The [review guide](albouy/problem3/Verification.md#check-the-hypotheses) explains which parts of Problem 3 are covered.

**The [constant-inclination proof](albouy/Inclination/README.md#check-the-proof) has a separate build.** Its 78 modules start from the Newton equations in three dimensions. The package includes the proof, the statement audit and the paper source.

**The two escape calculations need additional builds.** [Start with the 36–77–85 triangle](docs/RightTriangle.md#reproduction) for a short, complete run. [Burrau’s triangle](docs/Kernel.md#reproduction) takes longer. The full run generates 82 proof blocks and checks eleven [final declarations](BurrauKernel.lean#L97). [Two additional statements](docs/Kernel.md#the-escape-speed-and-two-unit-windows) use that run to sharpen the escape and orbit estimates. [Another command](docs/Kepler.md#reproduction) uses the completed builds to check both the observation times and the limiting orbits for the two triangles. Keep those two builds to [check the long-range forecasts](forecasts/README.md#reproduction).

For two examples that include the numerical calculation in the proof, start with [a forecast at time 0.1 and a separate two-encounter flight](docs/KernelRuns.md). Lean checks the supplied fractions and the conclusions about the motion. Neither example requires an external trajectory file.

To [test a launch or count the possible velocities](docs/ExactLaunch.md), run the examples after the build.

```sh
lake env lean --run RunLaunch.lean
```

To [run the rational position search](checks/README.md#checking-a-rational-forecast), generate four tables in Python and pass them to [RunSeries.lean](RunSeries.lean). The [calculation guide](checks/README.md) also lists the separate numerical checks. You can [run the solver](checks/README.md#predicting-positions), [check the collapse threshold](checks/README.md#the-collapse-threshold) or [test a connecting orbit in two coordinate systems](checks/README.md#orbits-and-lineups).

## Why I'm sharing this

I'm Ryan ([`@flyryan`](https://github.com/flyryan)). My expertise is in AI. I'm not a mathematician, and the celestial mechanics in this project is well outside my depth.

I've been using the three-body problem as an informal benchmark. When a new model comes out, I give it the work so far, ask it to find mistakes, and see whether it can get any further. I keep coming back to the same problem because the next model has to deal with the claims the last one left behind.

My experience with AI has given me a pretty good sense of when a model is bluffing. It hasn't given me the expertise to referee a proof in celestial mechanics. That's why I asked for a version that other people could run through a proof checker.

The Euler criterion is the first result from that experiment that I felt was worth putting in front of the wider mathematical community. There was a specific question in the literature, a short argument I could point people to, and a way for someone else to inspect exactly what the computer checked. If there's a mistake in how we've translated the physics into mathematics, or a paper that already settles this, I'd like to know.

## Timeline

* **July 2026.** I designed the test in Codex with `gpt-5.6-sol`, then tried it in ChatGPT. I started with a known figure-eight orbit and asked how much of the motion I could reconstruct from changes in the system’s overall size.
* **September.** I extended the ChatGPT calculations to unknown masses. In Codex, `gpt-6-astra` checked the work and developed a way to follow two bodies through a collision in a plane.
* **November.** With `gpt-6.2-sol` I tested collisions in three dimensions. With `gpt-6.2-astra` I studied seven close passes and the collapse of three unequal masses whose triangle changes shape.
* **December.** I asked `gpt-6.3-astra` to revisit the problem, challenge the proofs and translate them into Lean. I used Lean to check arguments about [motion through collisions in space](docs/Spatial.md), [a series for that motion](docs/Series.md), direct collapse, starting velocities, first alignments, straight paths and selected measurement and encounter results. I also checked [which falls a single picture can identify](docs/Snapshots.md), [which first lineups are impossible](docs/MissingLineups.md) and [how soon a lineup must happen](docs/LineupTime.md). The [research drafts](docs/drafts/README.md) explore longer forecasts, prescribed lineups and what we can learn from measurements at fixed times.

  I used [two right triangles](docs/RightTriangle.md) to study escape and compared the results with the [September report](docs/Escape.md#comparison-with-lemma-6). I then checked [when a single observation can confirm escape](docs/Detection.md). I turned that test into [a search from the starting data](docs/Detector.md).

  I checked [which periodic orbit the pair approaches](docs/Kepler.md) and [how to confirm escape when the pair keeps colliding](docs/Ejection.md). I tested [escape at all three energy signs](docs/Bounded.md) and checked an example where [the closest pair splits up](docs/Work.md). I compared [three ways to measure escape](docs/Speeds.md#three-measurements) and checked how much the speeds can vary for both triangles.

  I returned to my original question about measuring the system’s size. Lean checked [how much of the record identifies a motion at a binary collision](docs/Twenty.md) and [the exact mass ratio where we first need more information](docs/CriticalAlgebra.md). For the seven close passes, I checked [all 91 ways to retain twelve readings](docs/ReadingTable.md) in the quadratic model.

I chose the questions and asked for checks. The models developed the arguments and wrote the code. The [detailed timeline](docs/Timeline.md) lists the results by date and model.

## What Lean checks in the research drafts

| Question | What Lean proves | What needs review |
| --- | --- | --- |
| [Why do three ways to collapse become one?](docs/CollisionCounts.md) | [The count and a narrow interval for the transition](./ThreeBody/LowTriangle.lean#L78) follow from explicit bounds and a description of the indirect paths. | Do the numerical bounds hold over the full window, and does the graph include every indirect path exactly once? |
| [Which orbits repeat at zero angular momentum?](docs/PeriodicMotion.md) | [Extra crossings cancel in pairs](./ThreeBody/PassageWords.lean#L31) for arbitrary repetitions. [Passages fit together](./ThreeBody/PassageBalls.lean#L58) if their endpoint maps satisfy the stated derivative and range bounds. | Can Newtonian trajectories supply the required local passages with the same bounds for every pattern? |
| [What can 36 readings reveal?](docs/Uncertainty.md#a-worked-example) | [Nine ranges of starting speeds pass the arithmetic test](ThreeBody/ProbeSeparation.lean#L79). With bounds on the measurement errors, [56 fractional bits suffice](ThreeBody/ProbeProbability.lean#L89) to recover nine from the probability. | Do the physical trajectories stay within the error bounds for the full experiment? |

The complete physical claims in this table remain drafts. Each proof identifies the assumptions it needs.

## Research drafts

See the [experimental catalogue](experiments/README.md) for the equal-gap calculations, the later collinear escape argument, shorter proofs and earlier computations. Each entry identifies what still requires verification.

**These arguments need independent review.** Each guide explains which steps you can check in the code, which results Lean covers and what remains open.

* **[When do three ways to collapse become one?](docs/CollisionCounts.md)** For one fixed triangle of equal masses, the draft counts three sets of velocities at energy 0.05 and just one at 0.06. Two of the choices merge at a critical energy near 0.051264. Lean proves the one direct launch at every nonnegative energy. The [numerical checks](checks/README.md#the-collapse-threshold) support the count with earlier lineups.
* **[Which orbits repeat with zero angular momentum?](docs/PeriodicMotion.md)** A proposed answer to [Moeckel and Montgomery’s Question 1](https://arxiv.org/pdf/1412.2263#page=16) would realize every reduced pattern for equal or nearly equal masses at negative energy. Consecutive matching lineups can cancel in pairs. [Two programs](checks/README.md#orbits-and-lineups) check a key connecting motion in different coordinates.
* **[What can we predict from the starting data?](docs/Motion.md)** The solver gives intervals for positions, velocities at ordinary times and distances over entire time windows. The proposed termination proof requires that the requested times lie before triple collapse. The [examples](checks/README.md#predicting-positions) include the exact instant of a two-body collision.
* **[What if the measurements are uncertain?](docs/Uncertainty.md)** The drafts explain why the chance of visiting a region at any point during a time interval can be harder to calculate than the chance of being there at a specified instant.
* **[Can we prescribe every lineup?](docs/LineupSequences.md)** Each time the bodies line up, write down which one is in the middle. For equal or nearly equal masses, a draft proposes that any sequence can occur exactly as written, with no extra lineups. The motion is planar with negative energy and small nonzero angular momentum. The [fixed-position proposal](docs/LineupSequences.md#could-we-keep-the-starting-triangle-fixed) gives at least two launches per future sequence in a specified energy range. This addresses the first part of [Moeckel and Montgomery’s Question 4](https://arxiv.org/pdf/1412.2263#page=17).
* **[Can we give the starting numbers for a nearly symmetric flyby?](docs/AlmostSymmetric.md#an-example-with-exact-starting-data)** The draft gives a specific rational launch and a bound of 0.00046° on the shape sphere. The [Lean existence proof](ThreeBody/EscapeExample.lean#L25) uses a different construction.
* **[How many launches lead to collapse?](docs/NegativeEnergy.md)** For some triangles, two possible arrival times appear to merge into one as energy decreases. Lean rules out direct collapse below the minimum. The draft studies whether the two branches meet only once. The [calculation for masses 8, 9 and 10](checks/README.md#negative-energy) finds two distinct times even when the triangle starts by shrinking in both cases.
* **[How far ahead can we predict?](docs/Prediction.md)** One proposed method crosses many revolutions of a tight pair in one calculation. In two [reproducible examples](checks/README.md#counting-distant-encounters), it counts 699,970,842,190 approaches of that pair without listing each one. Both require a very distant third body.
* **[Can one measurement reveal the whole motion?](docs/SizeRecords.md)** For known masses a draft asks whether degree 20 always identifies the orbit at a binary collision. The [proposed bound and its example](checks/README.md#recovering-motion-from-size) have separate algebraic checks. The Lean examples through [19](docs/CollisionData.md), [23](docs/LongMatch.md) and [25](docs/HiddenEnergy.md) use different mass triples.

## All findings

The findings are grouped by question. Expand a topic for the claims and their limits.

* **Lean checked** links to a formal statement. **Conditional Lean proof** means a specific application still needs evidence that its assumptions hold.
* **Reproduced calculation** links to a [check in this repository](checks/README.md). **Reported calculation** describes an experiment in the wider project.
* **Draft** marks a proposed argument for review. The [technical index](docs/drafts/README.md) groups the full notes by subject.

<details>
<summary><strong>Which triple systems escape?</strong> · Two right triangles, repeated collisions and three ways to check the launch</summary>

* **Lean checked.** [Six polynomial comparisons](ThreeBody/SpaceFlyoutSix.lean#L23) recognize [one type of permanent escape](docs/Detection.md). Checking [only at integer times](ThreeBody/SpaceFlyoutRecognition.lean#L49) suffices. [Both examples](Observations.lean) have verified observation times.
* **Lean checked.** [The search from initial data](ThreeBody/SpaceFlyoutRational.lean#L86) tries successively more sample locations and precisions. A [positive result](ThreeBody/SpaceFlyoutRational.lean#L66) proves permanent escape of the requested body.
* **Reproduced calculation.** The [command](RunEscape.lean) passed [21 default checks](docs/Detector.md#what-the-kernel-checks), [21 checks for negative energy](docs/Ejection.md#reproduction) and [30 checks for a bounded pair](docs/Bounded.md#reproduction). [One default launch and stage](ThreeBody/SpatialKeplerExample.lean#L49) and [three bounded-pair launches](ThreeBody/SpaceFlyoutLiterals.lean#L63) also have direct kernel proofs.
* **Lean checked.** At negative energy, [a second search](ThreeBody/SpaceFlyoutFinder.lean#L122) recognizes linear escape of the specified body even when the pair can collide. [The test at a collision](ThreeBody/SpaceFlyoutContactRead.lean#L61) uses a velocity that remains finite.
* **Lean checked.** On [one exact launch](ThreeBody/SpaceFlyoutHitReports.lean#L65), the second test succeeds at launch and at every collision, while the first search fails at every stage. [The argument for recurring collisions](ThreeBody/SpaceFlyoutRepeated.lean#L54) applies to a wider class of motions along a line.
* **Lean checked.** The [bounded-pair search](ThreeBody/SpaceFlyoutPartition.lean#L119) allows collisions at every energy. [At zero or positive energy](ThreeBody/SpaceFlyoutBounded.lean#L50), a bounded pair and existence for all future times already imply that the third body escapes at least linearly. [An entire family](ThreeBody/SpaceFlyoutEverySpeed.lean#L77) has recurring collisions at all three signs of the energy.
* **Lean checked.** [The search recognizes a unique periodic limit](ThreeBody/SpaceFlyoutRadialSearch.lean#L29). Lean proves the [full three-dimensional estimate](ThreeBody/SpaceFlyoutRadialSpatial.lean#L80) and [dates every sufficiently late minimum and maximum](ThreeBody/SpaceFlyoutRadialObservations.lean#L31) in the straight-line case.
* **Lean checked.** For arbitrary positive masses in space, [an average over a single period](ThreeBody/SpatialAveragePeriodic.lean#L40) gives the leading change in the angular momentum of the pair. When the limiting orbit is a line, [its angle with the escape direction](ThreeBody/SpatialAverageGeometry.lean#L38) determines whether the inverse fourth power gives a positive leading term at [all late minima](ThreeBody/SpatialAverageSharp.lean#L33).
* **Lean checked.** [A choice of starting velocity](ThreeBody/SpaceFlyoutShootTarget.lean#L49) gives zero limiting angular momentum yet [rules out every finite collision](ThreeBody/SpaceFlyoutShootNever.lean#L36). [The distance estimate](ThreeBody/SpatialAverageBounds.lean#L53) holds for a whole family, including [a launch at any prescribed energy from −2/3 upward](ThreeBody/SpatialAverageExample.lean#L54).
* **Lean checked.** [For any positive masses](docs/Integrals.md), a [two-dimensional continuity argument](ThreeBody/SpaceFlyoutShootDisk.lean#L57) gives [infinitely many near misses with no contact](ThreeBody/SpaceFlyoutSlopeMiss.lean#L58). The proof lets us prescribe [the energy and angular momentum](ThreeBody/SpatialAverageLevels.lean#L50) and [how far away the third body must start](ThreeBody/SpaceFlyoutSlopeApproach.lean#L34). The selected velocity is implicit.
* **Lean checked.** For the [equal-mass launch](docs/Tuning.md), the required transverse velocity is unique at [fixed speed](ThreeBody/SpaceFlyoutLinkUnique.lean#L52) or [fixed energy](ThreeBody/SpaceFlyoutLinkUnique.lean#L67) in the stated ranges. [The exact computation](ThreeBody/SpaceFlyoutTuneOutput.lean#L57) and the [short estimate](ThreeBody/SpaceFlyoutKickBounds.lean#L36) give complementary guarantees.
* **Lean proof and program runs.** The [higher-precision calculation](docs/Wave.md) bounds the effect of all future swings of the pair at once. [Lean checks the algorithm](ThreeBody/SpaceFlyoutWaveRun.lean#L43). [All 30 results](checks/shooting/README.md) overlap the intervals from a second implementation.
* **Lean checked.** [How much does a change in velocity matter?](docs/Sensitivity.md) The pair’s final signed angular momentum [has a continuous derivative](ThreeBody/SpatialSmoothResults.lean#L28) even at collision launches. The same derivative gives [the exact rate of approach](ThreeBody/SpatialSmoothPhysical.lean#L52) of the collision velocities and [three distance estimates](docs/Sensitivity.md#the-three-distances).
* **Lean checked.** For a prescribed [positive gap on a pass or in the limit](docs/Aiming.md), the [two solutions](ThreeBody/SpaceFlyoutPeriInverse.lean#L66) lie on opposite sides of the zero for that measurement. Lean also checks [a rectangle of starting velocities](ThreeBody/SpaceFlyoutPeriBox.lean#L44), including its numerical bounds.
* **Lean checked.** The [space between consecutive collision velocities](docs/Spacing.md) shrinks like the inverse cube of the pass number. [The distance law on either side of the limit](ThreeBody/SpatialSpacingResults.lean#L26) also applies when the sideways velocity must be rational.
* **Lean checked.** For one uniformly chosen sideways velocity, the [probability of a close pass](docs/Chance.md) obeys a [cube root law](ThreeBody/SpatialTubeResults.lean#L20). The proof covers fixed speed and fixed energy.
* **Lean checked.** [Which pass comes closest](docs/Closest.md), including [every tie and the cases with no closest instant](ThreeBody/SpaceFlyoutStepsReport.lean#L29). The proof also identifies the safest velocity between successive collisions.
* **Lean checked.** Among launches that ever reach a tiny target, the [first visit](docs/Waiting.md) follows the same [limiting law for elapsed time and pass count](ThreeBody/SpatialWaitRecord.lean#L28).
* **Lean checked, including the numbers.** [The closest pass, its date and the counts of collisions and ties](docs/Precision.md) in a narrow range of launch velocities. [The probability bounds](docs/Risk.md) include errors in both velocities. [Try the forecast](checks/moments/README.md).
* **Lean checked.** [Biased velocity selection](docs/Sampling.md) gives a [necessary and sufficient condition](ThreeBody/SpatialWeightCriterion.lean#L40) for the cube-root coefficient, a test at any one scaled deadline, and [an atomless fourth-root example](ThreeBody/SpatialWeightFourth.lean#L46).
* **Lean checked.** [Timing unusually close visits](docs/Windows.md) covers [short observation windows](ThreeBody/SpatialProfileUniform.lean#L26), [every deepest approach](ThreeBody/SpatialProfileVisit.lean#L26) and the [first and last visits](ThreeBody/SpatialProfilePhysical.lean#L23) below any fixed fraction of that launch’s eventual closest-pass distance.
* **Lean proof and program runs.** [Predict or choose the final rotation](docs/Spin.md) and [allow for rounding](ThreeBody/SpaceFlyoutShiftAllow.lean#L48). The [independent calculation](checks/wave/README.md#independent-calculation) agreed with all 794 intervals, including a case where the two answers are distinct yet too uncertain for the rounding guarantee.
* **Lean proof and program runs.** The [safe interval calculation](docs/Aiming.md#a-calculator-for-safe-intervals) gives a whole range of launch velocities. [The 29 output rows](checks/shooting/README.md#safe-intervals) rely on the runtime.
* **Lean checked.** [Repeated collisions during escape](docs/Recurrence.md) are equivalent to [a symmetry at launch](ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) when one body escapes at least linearly and the pair stays bounded. [The proof](docs/LongRange.md) covers arbitrary positive masses in space. [Eight exact examples](ThreeBody/SpaceFlyoutCoulombExamples.lean#L48) exercise the quick test.
* **Lean checked.** In [one family with fixed energy and momenta](docs/VelocitySphere.md), [every possible launch](ThreeBody/SpatialShearSphere.lean#L77) lies on a sphere. [Two and only two](ThreeBody/SpatialShearPoles.lean#L85) lead to collisions. [Bounds on every closest approach](ThreeBody/SpatialShearFate.lean#L37) apply to all the remaining launches.
* **Lean checked.** At zero or positive energy, [returning within a fixed distance at arbitrarily late times](ThreeBody/SpaceFlyoutCoulombReturnBand.lean#L53) characterizes escape with that bounded pair. [Exact examples](docs/LateReturns.md#try-the-examples) cover repeated collisions and two ways to rule them out.
* **Lean checked.** [Which launches produce a collision?](docs/Collisions.md) For one fixed geometry, the [classification](ThreeBody/SpatialTuneResults.lean#L28) covers every pass at fixed speed or fixed energy in the stated ranges. The collision velocities [approach the tuned velocity at an inverse-square rate](ThreeBody/SpatialTuneWindow.lean#L51). There is a [deadline for a possible collision](ThreeBody/SpatialTuneHorizon.lean#L30) and a [distance bound for the entire future](ThreeBody/SpatialTuneClosest.lean#L56).
* **Lean checked.** The [initial gap estimate](ThreeBody/SpatialAverageSeventh.lean#L64) gives [a family in a plane](ThreeBody/SpatialAverageGaps.lean#L30) and [one in space](ThreeBody/SpatialAverageGaps.lean#L48). The leading constant at late close passes can be [arbitrarily small](ThreeBody/SpatialAverageSmall.lean#L47) with the energy and angular momentum magnitude held fixed.
* **Lean checked.** The [speed classification](ThreeBody/SpatialPassageClassification.lean#L45) covers every linearly escaping body with a bounded pair. The [test for one side](ThreeBody/SpatialPassageTests.lean#L46) uses the limiting two-body orbit and the final escape velocity.
* **Lean checked.** In [both spatial families](Orbits.lean#L47), the three relative speeds [repeatedly cross a whole interval](docs/Speeds.md). The checks use every step from launch and the subsequent estimates for all time.
* **Lean checked.** For a [periodic limiting pair](docs/Kepler.md), the rate of change of either long distance has a limit [exactly when the escape direction is perpendicular to the orbital plane](ThreeBody/SpatialSightCriterion.lean#L55). In the two right triangles [both rates keep changing and at least one keeps reversing sign](docs/Reversals.md).
* **Lean checked.** An [eventual speed bound on any one pair](ThreeBody/SpatialPassageTests.lean#L32) forces a positive lower bound on late binary separation in this escape regime. With [arbitrarily close passes](ThreeBody/SpatialPassageCommon.lean#L55), all three speeds become arbitrarily large together at ordinary instants.
* **Lean checked.** [The smallest separation in every six-unit window](ThreeBody/SpatialAxisThreshold.lean#L50) has matching leading bounds for a whole family. A [single equality test](ThreeBody/SpatialAxisSearch.lean#L33) classifies all three searches for explicit fractions in that family.
* **Lean checked.** For [one velocity supplied by a program](docs/Names.md), no algorithm can always decide exact contact, or even [predict a guaranteed positive lower bound](ThreeBody/SpatialNamesReserve.lean#L66) on the separated cases while halting for all inputs.
* **Lean checked.** The [near triple collapse](docs/NearCollapse.md) has [explicit position and velocity tolerances](ThreeBody/SpatialTripleLimitClock.lean#L48). For a separate family with rational inputs given by programs, [exact collapse by time one is undecidable](ThreeBody/SpatialTripleLimitHalting.lean#L26). Even on complete motions, [a total algorithm cannot always guarantee a positive size floor](ThreeBody/SpatialTripleLimitReserve.lean#L73).
* **Lean checked.** [Rational velocities at fixed energy and momenta](docs/FixedData.md) can be supplied by a program whose estimates eventually become exact. No algorithm can always [decide contact in a specified 13-unit window](ThreeBody/SpatialShearHalting.lean#L76) or [guarantee a positive late separation on collision-free inputs](ThreeBody/SpatialShearReserve.lean#L67) while terminating on every such program.
* **Lean checked.** [The regularized state and the physical clock](ThreeBody/SpatialAdvance.lean#L27) depend continuously on the initial state and energy at any fixed finite forward value of the regularized time, including at binary collisions.
* **Lean checked.** [One arrangement gives the strongest pull and largest binding](ThreeBody/SpatialEscapeExact.lean#L30). The [best cutoff](docs/Work.md#choosing-the-length) works for any masses in this test. It recognizes [escape from the closest pair](ThreeBody/SpatialEscapeWindows.lean#L61) and [an exact launch with both margins zero](ThreeBody/SpatialEscapeEquality.lean#L71).
* **Lean checked.** At negative energy, [two diameter readings](ThreeBody/SpaceFlyoutTwoReadings.lean#L73) can reveal that a body escapes without identifying it. The result allows [rounding errors](ThreeBody/SpaceFlyoutResolution.lean#L69).
* **Lean checked.** A [test using the whole system’s energy](ThreeBody/SpaceFlyoutClassical.lean#L25) requires only the state at one time. A [second test](ThreeBody/SpatialTidalEscape.lean#L90) uses the full angular momentum of the pair.
* **Lean checked.** The [comparison with Lemma 6](docs/Escape.md#comparison-with-lemma-6) includes [a case with outer distance only three times the inner distance](ThreeBody/SpatialTidalWitness.lean#L42) and [an example with no angular reserve](ThreeBody/SpatialTidalComparison.lean#L67).
* **Lean checked.** [The 36–77–85 triangle](RightTriangle.lean#L15) escapes from rest, as do [nearby launches in space](RightTriangle.lean#L21). [Both escape arguments](RightTriangle.lean#L27) apply to the same verified state at time 67. The [calculation](docs/RightTriangle.md#reproduction) has its own build.

* **Lean checked.** In [Burrau’s 3–4–5 triangle](docs/Burrau.md), the [escape criterion](ThreeBody/SpatialBurrauForever.lean) controls the distance to the escaping body and the motion of the remaining pair. The [time reversal proof](ThreeBody/SpatialBurrauRest.lean) applies to release from rest.
* **Lean checked.** The [closed proof](BurrauKernel.lean#L143) gives the unique all-time Newtonian solution and quantitative separation bounds. [The numerical proof requires its own build](docs/Kernel.md#reproduction).
* **Lean checked.** In either time direction, from 72 to 1,000 in [Burrau’s triangle](forecasts/Burrau.md), the two heavier bodies reach exactly 1,079 local minima and 1,079 local maxima of separation. The predicted times are accurate to within 0.024. From 67 to 200 in [36–77–85](forecasts/Second.md) there are 17 minima and 16 maxima, timed to within 1.21. The [proofs](forecasts/Checks.md) cover the exact releases and both spatial boxes.
* **Lean checked.** [Independent changes in all 18 coordinates](BurrauKernel.lean#L124) up to 2 to the power −1,200 still give permanent escape. The [limiting velocity, energy and angular momentum](ThreeBody/SpatialBurrauPermanent.lean) have explicit bounds.
* **Lean checked.** The [two heavier bodies trace a fixed ellipse ever more closely](docs/Ellipse.md). They visit every direction in every interval of length two from time 72 onward. The error bound shrinks as the inverse square of time.
* **Conditional Lean proof and reproduced calculation.** The [larger spatial test](docs/Early.md) bounds every pair’s separation below by 1/2,485. The [additional audit](checks/burrau/spatial/README.md) checks all 2,462 steps and the handoff to Lean.
* **Reproduced calculation.** [The Lean run](docs/Burrau.md#lean-route) accepted 3,896 steps to time 72. The [standalone integer program](checks/burrau/README.md) took 3,895 steps. Both reach the conditions that imply permanent escape.

</details>

<details>
<summary><strong>Collapse across a range of energies</strong> · Direct launch in Lean, conditional proof for earlier lineups</summary>

* **Lean checked.** For exact rational inputs, the [velocity test](ThreeBody/Assess.lean#L16) and [energy count](ThreeBody/ExactCount.lean#L79) distinguish proved answers from unresolved cases. The count concerns real velocities. [Run an example](docs/ExactLaunch.md)
* **Lean checked.** Every noncollinear triangle has exactly one direct launch at each nonnegative energy when the masses and center velocity are fixed. [Physical statement](ThreeBody/PhysicalLaunch.lean#L51)
* **Conditional Lean proof.** [The exact count](./ThreeBody/LowTriangle.lean#L89) includes the merger itself. The [tighter interval](./ThreeBody/CriticalInterval.lean#L27) uses the separate spacings of three samples and both curvature bounds.
* **Reproduced calculation.** With three unit masses at the corners of a triangle of base 1 and height 0.133, [two meshes bracket the same critical energy](checks/README.md#the-collapse-threshold). The proposed count changes from three to two to one. The [exclusion of all other histories](docs/drafts/first_lobe.md) still requires review.
* **Draft.** The [low-energy bound](docs/drafts/isolated_velocities.md) limits the number of launches. Negative energies require a deadline. At nonnegative energies the [exceptional-energy argument](docs/drafts/exceptional_energies.md) would confine any infinite counts to finitely many positive energies.
* **Draft.** Exact zero tests would give a complete count in [two rounds over a bounded energy range](docs/drafts/energy_diagram.md) or [eight rounds over all nonnegative energies](docs/drafts/all_energies.md). Each round can contain many tests.

</details>

<details>
<summary><strong>Periodic motion and limits of near misses</strong> · Cancellation proof, conditional matching proof and drafts</summary>

* **Lean checked.** [Pair cancellation](./ThreeBody/Cancellation.lean#L163) gives a unique reduced linear record and [preserves crossing parity](./ThreeBody/PassageWords.lean#L75). The result covers arbitrary lengths.
* **Conditional Lean proof.** The [matching equations](./ThreeBody/BlockMatching.lean#L71) have a unique solution on a cycle or an infinite list under uniform contraction bounds. [Agreement on nearby entries](./ThreeBody/BlockMatching.lean#L83) gives an explicit error estimate.
* **Draft.** For [zero angular momentum](docs/drafts/zero_momentum_words.md) the claim concerns patterns after cancellation and allows the orbit to rotate as it repeats. The [calculations](checks/README.md#orbits-and-lineups) check a connecting trajectory.
* **Draft.** [Repeating in a fixed frame](docs/drafts/full_braids.md) would allow all loop classes of labeled bodies for equal or sufficiently similar masses at negative energy, with angular momentum of either sign arbitrarily close to zero.
* **Draft.** In [two systems at angular momentum 2/5](docs/drafts/word_clearance.md), every exact lineup sequence could occur with pair distances above 0.166. Starting positions can vary.
* **Draft.** [Six different outgoing lines](docs/drafts/six_exits.md) arise as proposed limits near one equilateral collapse. The approximating motions share the starting positions, energy and angular momentum.

</details>

<details>
<summary><strong>Computing a whole path and bounding its cost</strong> · Lean proofs, numerical tests and draft bounds</summary>

* **Lean checked.** [Positions from the physical inputs](docs/Cartesian.md) include the motion of the center of mass. [Exact fractions](ThreeBody/SpatialInputProgram.lean#L59) and [routines returning approximations](ThreeBody/SpatialCauchy.lean#L38) are supported.
* **Reproduced calculation.** In [twelve short tests](checks/README.md#forecasting-from-positions-and-velocities), the two program modes returned identical fractions. All 36 position vectors agreed with a separate bound from the initial acceleration.
* **Lean checked.** A [series from ordinary starting data](docs/Series.md) gives the longest spatial flight. The [coefficient rule](ThreeBody/SpaceSeriesTerm.lean#L43) uses previously calculated terms. The [error test](ThreeBody/SpatialForecast.lean#L62) covers all physical times inside the flight, including a collision of any pair.
* **Lean checked.** The [executable coefficient generator](ThreeBody/SpaceArithTable.lean#L58) implements the recurrence for any arithmetic that satisfies four conditions. [Exact fractions](ThreeBody/SpaceArithRat.lean#L34) are one example.
* **Reproduced calculation.** The [exact comparison](checks/README.md#computing-coefficients-in-lean) covers 104 entries of the equations of motion and 936 series entries.
* **Lean checked.** Given the [transformed starting data](ThreeBody/SpatialDirectProgram.lean#L38), the [integer program](docs/Dyadic.md) generates its own tables. For any finite table and requested accuracy [enough working bits always suffice](ThreeBody/SpatialCompute.lean#L42).
* **Reproduced calculation.** The [integer search](checks/README.md#searching-from-transformed-inputs) passed all twelve time and position checks. Three of the four starting rows describe exact collisions.
* **Lean checked.** With the stated bounds on its inputs, the [rational search](docs/Search.md) finds an answer at a finite level exactly when the requested time lies inside the flight. The [record of a successful test](ThreeBody/SpaceSearchPacket.lean#L53) can be checked independently.
* **Reproduced calculation.** In the [adaptive search](checks/README.md#checking-a-rational-forecast) all 12 times were found without reference intervals. The programs also checked 1,755 interpolation weights and rejected 72 deliberately spoiled tests.
* **Lean checked.** A nonzero component of angular momentum gives a [lower bound on the size of the whole system](ThreeBody/SpatialHorizonFloor.lean#L43) over a chosen interval. A [bound on the solver’s clock](docs/Horizon.md) follows, with no information about the number or order of encounters.
* **Lean checked.** From the same data, [one finite search](ThreeBody/SpatialFiniteAnswer.lean#L61) gets all three positions to any requested accuracy. At least one interval works for [all permitted roundings](docs/Plan.md). This includes [the exact seven-pass input](ThreeBody/SpatialSevenForecast.lean#L53).
* **Lean checked and tested.** An [exact test on the starting data](ThreeBody/SpatialExactWindow.lean#L60) can guarantee a whole interval at zero angular momentum. The test and [independent minimization](checks/series/screen.py) agreed on all 274 cases.
* **Lean checked and tested.** The [test for the earliest possible time](docs/Endpoint.md) handles all three energy signs. In [773 checks](checks/README.md#testing-the-earliest-date) the program ruled out collapse in 419 cases, identified 61 collisions at the bound and guaranteed that the other 293 motions would last longer than the bound. [`Problem.impact_iff`](ThreeBody/SpatialEndpointDecision.lean) · [`Problem.identifies_complete`](ThreeBody/SpatialEndpointSearch.lean)
* **Lean checked and tested.** At zero or positive energy, [survival to one calculated time](docs/Future.md) is equivalent to survival for all future times. [Lean theorem](ThreeBody/SpatialPositiveTest.lean#L63) · [Finite search](ThreeBody/SpatialPositiveDecision.lean#L31) · [Run the checks](checks/README.md#testing-the-whole-future)
* **Lean checked and tested.** The [rational forecast test](ThreeBody/SpatialPositiveComplete.lean#L42) detects every requested duration strictly below the initial time bound when the speed test leaves collapse possible. The [new program](ThreeBody/SpatialPositiveAnswer.lean#L53) preserves every answer guaranteed by the quadratic and angular momentum tests.
* **Lean checked.** A [single table for many queries](ThreeBody/SpaceSharedAll.lean#L50) works on any prescribed finite time window at nonzero angular momentum. A search with uncertain clock readings [keeps just four candidates](ThreeBody/SpaceSharedFour.lean#L69).
* **Lean checked and tested.** The [program for multiple times](docs/Reuse.md#running-a-smaller-table) shares the starting series in both directions. Lean checks the [printed fractions](ThreeBody/SpatialWindowShort.lean#L32) against the requested error. An independent test checked all 57 positions.
* **Reproduced calculation.** The [position budget](checks/README.md#evaluating-the-position-budget) and the [twelve-unit time bound](checks/README.md#bounding-the-second-clock) for the seven-pass input use no computed trajectory.
* **Lean checked.** [Moving the center repeatedly](docs/Steps.md) keeps the error below a chosen limit. The proof covers roundoff at the start and after every step, including steps across a collision.
* **Reproduced calculation.** Two ways to compute the series [agree on 160 steps](checks/README.md#moving-the-center). In three trials from ordinary starts, the position bounds at step 10 include the exact two-body collision.
* **Lean checked.** [Changing the center of the series](ThreeBody/SpatialRebase.lean#L41) leaves the physical time interval unchanged. In [three examples](ThreeBody/SpatialCaseProof.lean#L42), a series centered before impact recovers the exact state at impact.
* **Reproduced calculation.** [Four test cases](checks/README.md#finding-positions-from-one-series) give 936 matching rational coefficients. A separate calculation checks positions at three times in each case.
* **Reproduced calculation.** The [solver comparison](checks/research/verify_prediction.py) checks four examples, including the exact time of a two-body collision. All seven close passes in the spatial test agree with a separate calculation. [What the solver returns](docs/Motion.md)
* **Draft.** [Position and distance bounds](docs/drafts/prediction.md) cover a requested time interval before triple collision. [Finding every encounter](docs/drafts/encounter_count.md) needs extra separation from borderline cases. [Counting forever](docs/drafts/all_time_count.md) raises a separate question about infinite inputs.
* **Draft.** [Minimum separations](docs/drafts/direct_scales.md) help bound the work of [finding a direct launch](docs/drafts/polynomial_collapse.md) and [following it through collapse](docs/drafts/direct_history.md). [Before a first lineup](docs/drafts/regular_windows.md) the proposed cost bound assumes zero angular momentum.
* **Draft.** A [motion between prescribed triangles](docs/drafts/two_triangles.md) can be checked by estimating [error over the whole path](docs/drafts/triangle_arc.md) or [propagating errors in physical time](docs/drafts/cartesian_steps.md).
* **Draft.** The cost can depend on [repeated returns](docs/drafts/repeated_precision.md) and [the smaller masses](docs/drafts/mass_scales.md). In [a family with a fast, light body](docs/drafts/light_scattering.md), distinguishing two outcomes can require exponentially many digits of the starting velocities.

</details>

<details>
<summary><strong>Uncertain measurements and the probability of an encounter</strong> · Lean proofs, calculations and drafts</summary>

* **Lean checked.** For the [36 observations](docs/Uncertainty.md#a-worked-example), exactly nine out of 15,015 candidate intervals survive the arithmetic tests. Their centers encode all nine solutions to a problem with five yes-or-no choices. [Congruences](ThreeBody/ClockResidues.lean) · [Count](ThreeBody/ClockCount.lean) · [Whole intervals](ThreeBody/ProbeSeparation.lean#L79)
* **Conditional Lean proof.** Given the stated error bounds, the probability of avoiding the target falls between two explicit numbers. For this example, 56 fractional bits are necessary and sufficient to recover nine by rounding every value in a binary interval. [Error bounds](ThreeBody/ProbeEvents.lean#L80) · [Precision](ThreeBody/ProbeProbability.lean#L89)
* **Reproduced calculation.** In the [36-observation experiment](docs/Uncertainty.md#a-worked-example), the interval calculation and a separate enumeration both give nine solutions to a five-variable logic problem.
* **Draft.** The [distance to initial states that collapse by a deadline](docs/drafts/condition_distance.md) matters when searching [a whole range of starting states](docs/drafts/uniform_prediction.md). The [family prediction](docs/drafts/family_positions.md) gives different guarantees with and without a lower bound on size.
* **Draft.** Errors at the expected collapse time behave differently [near a regular launch](docs/drafts/endpoint_phase.md) and [where two launches merge](docs/drafts/merging_endpoint.md). The [zero-momentum examples](docs/drafts/zero_deadline.md) include a [family of nearby trajectories that avoid collisions](docs/drafts/ordinary_deadline.md).
* **Draft.** A [volume calculation](docs/drafts/volume.md) underlies the [law at a single observation](docs/drafts/phase_law.md). For [visits over a time interval](docs/drafts/visit_law.md), a [counting argument](docs/drafts/visit_counting.md) would make the general problem at least as hard as counting the satisfying assignments of a Boolean formula.

</details>

<details>
<summary><strong>Direct collapse, including a triangle that changes shape</strong> · Lean proofs and separate calculations</summary>

* **Lean checked.** Newton’s three accelerations give the reduced force used in the proof. Every reduced direct solution can be converted back to a physical one. [`Masses.project_accel`](ThreeBody/PhysicalForces.lean#L72) · [`Flight.lift`](ThreeBody/RestoreFall.lean#L46)
* **Lean checked.** The velocity at launch is the right-hand derivative of position. The formula for the rate of shrinkage agrees with the derivative of the mass-weighted squared size. [`Fall.starting_velocity`](ThreeBody/LaunchReadings.lean#L22) · [`Fall.starting_dilation`](ThreeBody/LaunchReadings.lean#L31)
* **Lean checked.** A triangle in direct collapse [approaches an equilateral shape](ThreeBody/ShapeLimit.lean#L89), regardless of the masses or energy. A [bound between any two times](ThreeBody/ShapeDecay.lean#L84) measures its progress. [Proof and example](docs/ShapeRate.md)
* **Lean checked.** [Releasing the bodies from relative rest](ThreeBody/RadialDecision.lean#L59) gives direct collapse exactly when all three sides are equal.
* **Lean checked.** A direct motion has zero angular momentum. Its energy is constant even though its speed need not stay bounded as it approaches collision. [`Flight.still`](ThreeBody/FlightInitial.lean#L120) · [`Flight.hr`](ThreeBody/Flight.lean#L63)
* **Lean checked.** For a fixed starting triangle, very short trips require large positive energy. There are arbitrarily long trips that begin by expanding, with negative energies as close to zero as desired. [`Schedule.large_for_short`](ThreeBody/DurationEstimates.lean#L62) · [`Schedule.small_negative`](ThreeBody/DurationEstimates.lean#L114)
* **Lean checked.** The comparison works for all direct solutions in the stated class, including those that initially expand. A velocity that works cannot give two different direct collision times. [`Flight.velocity_unique`](ThreeBody/FlightCompare.lean#L99) · [`DirectLaunch.time_injective`](ThreeBody/InverseLaunch.lean#L36)
* **Reported calculation.** In a [changing triangle with masses 17, 26 and 41](docs/ResearchMap.md#2-can-we-work-backward-from-triple-collapse), the sides approach equal lengths relative to one another as all three shrink to zero.
* **Lean checked.** For [masses 17, 26 and 41 at energy −35/8](ThreeBody/UnequalLaunch.lean#L62), one launch starts by shrinking and the only other direct launch starts by expanding. [No collapse between times 1.11 and 6.145](ThreeBody/UnequalLaunch.lean#L19) is possible, even with earlier lineups.
* **Reproduced calculation.** The [two arrival times](checks/README.md#negative-energy) are near 1.10596763579 and 6.15243830555. The calculation checks five pairs of times for two mass triples.
* **Reported calculation.** Exact velocity identities pick out examples that collapse. Bounds on rounded velocities can exclude collapse in some cases. The tests also identify regions of velocities that guarantee escape.

[Why the direct proof stops at a lineup](docs/DirectCollapse.md#scope-of-the-formalization)

</details>

<details>
<summary><strong>Negative energy and the number of collapse velocities</strong> · Lean proofs, drafts and calculations</summary>

* **Lean checked.** The [lowest energy](docs/NegativeEnergy.md#what-lean-establishes-for-every-triangle) is negative and attained at a finite time. For every energy strictly between that value and zero, at least one launch arrives earlier and another arrives later. [Time bounds](ThreeBody/TimeWindow.lean#L59) · [Minimum](ThreeBody/EnergyFloor.lean#L38) · [Two launches](ThreeBody/DirectRange.lean#L50)
* **Lean checked.** For an equilateral triangle the [count is complete at every energy](ThreeBody/LaunchCounts.lean#L43). At negative energies the [initial velocities and times](ThreeBody/RadialFormula.lean#L67) have explicit formulas. For every other triangle [two strict bounds](ThreeBody/StrictSize.lean#L88) locate the lowest energy.
* **Lean checked.** If the [size and energy ratio](docs/NegativeEnergy.md#exactly-two-launches-from-a-size-test) is positive and at most 0.82, [exactly two direct launches](ThreeBody/TwoNegative.lean#L93) work. [The full theorem](ThreeBody/TwoNegative.lean#L62) includes a slightly larger range and separates the two arrival times.
* **Lean checked.** Even outside that range, [two different direct trips at the same negative energy](ThreeBody/LateLaunch.lean#L68) impose an upper bound on the shorter duration. For sufficiently late arrivals [at most one direct launch](ThreeBody/LateLaunch.lean#L82) can work.
* **Draft.** Two [geometric tests](docs/drafts/direct_fold.md#the-count-and-two-geometric-tests) would give the full number of direct launches at each energy for a wider set of examples, including triangles with unequal sides and unequal masses.
* **Reproduced calculation.** At energy −9.575, the [triangle with masses 8, 9 and 10](docs/NegativeEnergy.md#one-triangle-two-arrival-times) reaches collapse at about 0.979 or 1.034. At energy −9.579469011004 both launches start by shrinking and arrive less than a millionth of a time unit apart.
* **Draft with arithmetic checks.** A [deadline test](docs/drafts/prompt_collapse.md) would exclude additional routes through earlier lineups or two-body collisions for a specific range of starting configurations. The [checks](checks/README.md#negative-energy) test the bounds used in the argument.
* **Draft.** As the deadline grows, the [set of collapse velocities](docs/drafts/negative_atlas.md) can become much more complicated. A finite description through one reference period can allow a continuous family. The longer-time proposal describes how answers can accumulate at typical starting triangles.

</details>

<details>
<summary><strong>What if the bodies line up before they collapse?</strong> · Lean tests and proposed counts</summary>

* **Lean checked.** Even with earlier lineups and [certain two-body collisions](docs/StartingData.md#which-motions-count), a triple collision requires zero angular momentum. The proof gives a necessary inequality involving the starting data and the collision time at any energy. [`Sundman.Total.zero_angular`](ThreeBody/Sundman.lean#L61) · [`Sundman.Total.deadline`](ThreeBody/Sundman.lean#L72)
* **Lean checked.** A [lower bound on collision time](docs/RadialLaunches.md#a-lower-bound-on-the-time-including-earlier-lineups) uses the starting size, its rate of change and a negative lower bound on energy. [Equality at the exact energy](ThreeBody/PhysicalClock.lean#L53) requires an equilateral shape and purely radial velocities.
* **Lean checked.** At zero or positive energy, a collision requires a minimum inward speed. The latest possible time depends only on the initial size, masses and gravity. An equilateral start at zero energy attains the bound. [`Sundman.EventuallyCollides.test`](ThreeBody/Equilateral.lean#L27) · [`Sundman.Total.earliest`](ThreeBody/CollapseClock.lean#L80) · [`Sundman.Total.latest`](ThreeBody/CollapseClock.lean#L67) · [`Sundman.Total.parabolic_clock`](ThreeBody/ParabolicClock.lean#L48)
* **Lean checked.** Fix the masses, an equilateral starting triangle and the velocity of its center of mass. For each nonnegative energy, exactly one set of starting velocities leads to triple collision. [`Sundman.equilateral_energy`](ThreeBody/Equilateral.lean#L94)
* **Reported calculation with a partial Lean proof.** A [triangle with three unequal sides and three different masses](docs/StartingData.md#why-the-printed-digits-matter) has three reported launches at energy 1. Two have an earlier lineup. Lean proves that exactly one direct launch exists and that none of the three velocities printed to six decimal places gives an exact collision. The full count of three remains under review. [`Scalene.direct`](ThreeBody/Scalene.lean#L27) · [`Scalene.rounded`](ThreeBody/Scalene.lean#L49)
* **Draft.** At zero energy, the proposed count of collapse velocities is finite for every starting triangle, allowing previous lineups and isolated two-body collisions.
* **Draft.** At nonnegative energy, the proposed count is finite, odd and stable under small changes at regular starting triangles. At these triangles the solutions remain separated when the inputs change.
* **Draft.** Examples would realize every positive odd count, even for some unequal masses. Two solutions can merge in a symmetric family. The number of launches can grow without bound as a triangle flattens.
* **Draft.** For bodies starting on a line at nonnegative energy, finitely many collapse launches would stay on that line. Exactly one avoids earlier two-body collisions. In certain orderings infinitely many other launches leave the line before returning to collapse.
* **Draft.** For fixed size and nonnegative energy, a compact region of noncollinear shapes would contain only finitely many possible exceptions to finite counts. Near a line in an ordering with oscillating transverse motion, the count would grow logarithmically as the triangle flattens.
* **Draft.** On the other side of the [Euler action threshold](docs/Euler.md#precise-statement), including equality, the proposed launch count stays bounded near ordinary lineups away from two-body collisions. At zero energy the draft identifies precisely which orderings allow infinitely many launches on the line in a fixed plane.
* **Draft.** Under bounds on the normalized potential and energy, the proposed bound on earlier lineups grows logarithmically as the starting triangle flattens. A separate test uses changes in shape to rule out collapse.
* **Draft.** A proposed procedure represents all nonnegative-energy launches by polynomial equations on a finite collection of regions. It isolates individual solutions at regular triangles. A finite description alone does not give an exact count at every exceptional triangle.

[Drafts on launches with earlier lineups](docs/drafts/README.md#earlier-lineups-and-exact-decisions)

</details>

<details>
<summary><strong>First alignments, motion from rest, symmetry and escape</strong> · Lean proofs for moving triangles, releases from rest and motion from triple collision</summary>

* **Lean checked.** Equal masses are necessary and sufficient for [all scalene releases from rest to reach a regular lineup with side order preserved throughout](ThreeBody/LongestSide.lean#L83). Even [predicting only the middle body from the longest side](ThreeBody/LongestSide.lean#L61) requires equality for a universal guarantee. With unequal masses, [nearby scalene examples](ThreeBody/ShiftApex.lean#L60) reverse an order arbitrarily quickly. A [separate numerical calculation](checks/verify_side_order.py) checks the [example with a proved time interval](docs/SideOrdering.md#a-specific-release).
* **Lean checked.** A changing triangle in the equal-mass ejection problem reaches a line in finite time. Histories cannot cross in the interior or arrive independently at the same binary endpoint. [`Motion.first_hit`](ThreeBody/First.lean#L104) · [`FirstHit.meet_inside`](ThreeBody/Arc.lean#L96) · [`FirstHit.meet_end`](ThreeBody/Arc.lean#L110)
* **Lean checked.** Every lineup occurs, and each interior shape other than the equilateral one fixes both the route and the time fraction. [`Shapes.unique_alignment`](ThreeBody/History.lean#L101) · [`Shapes.unique_interior`](ThreeBody/History.lean#L107)
* **Lean checked.** The disk coordinates preserve exactly the ratios of the three labeled side lengths. Changing the common mass or the strength of gravity changes the clock. The normalized histories stay the same. [`Uniform.shape_iff`](ThreeBody/MeasuredShape.lean#L49) · [`Uniform.observed_iff`](ThreeBody/RestoreEjection.lean#L73)
* **Lean checked.** All three choices of colliding pair occur as first lineups. The proof allows a zero distance at the endpoint. [`Uniform.planar_binary`](ThreeBody/BinaryLineup.lean#L55) · [`Uniform.spatial_binary`](ThreeBody/BinaryLineup.lean#L58)
* **Draft.** For unequal masses, the proposed alternatives are that every first lineup is reachable or one closed interval is missing. In the second case one exceptional motion approaches a line forever.
* **Lean checked.** With all bodies released from rest at fixed energy, the [first lineup at known scale](docs/BrakeMap.md) determines the initial triangle, duration and entire motion up to one rigid placement. This includes two-body collisions. [Only an equilateral start](ThreeBody/BrakeTriple.lean#L45) ends the first fall in triple collision. The [rate of change of the moment of inertia](ThreeBody/BrakeSize.lean#L25) stays strictly negative at any other first lineup.
* **Lean checked.** Small changes to a release from rest produce small changes in the [first-lineup time](ThreeBody/ReleaseTime.lean#L46), [final positions](ThreeBody/Landing.lean#L53) and [three labeled distances](ThreeBody/FirstContinuity.lean#L58). All masses may differ, and the result includes binary and triple collisions.
* **Lean checked.** With negative energy and zero angular momentum, the [time before alignment](ThreeBody/FreeTimer.lean#L62) has a [strictly smaller upper bound for every unequal triple](ThreeBody/TimeComparison.lean#L27) compared with [Tsygvintsev’s energy estimate](docs/LineupTime.md#comparison-with-the-literature). The [largest possible reduction](ThreeBody/FactorLimit.lean#L44) can be approached as one mass tends to zero.
* **Lean checked.** For zero angular momentum and any energy, [every finite first lineup has an advance warning](ThreeBody/LineSignal.lean#L59). The warning bounds [the time left](ThreeBody/SignalWindow.lean#L46) and [how far each body can still move](ThreeBody/ImpactPositions.lean#L51), including singular arrivals.
* **Lean checked.** For moving starts with zero angular momentum, [the time and terminal positions vary continuously](docs/MovingLineup.md#what-works-for-other-starting-data). The [clock](ThreeBody/InfiniteTime.lean#L43) also handles an infinite wait.
* **Lean checked.** A [triangle with unequal masses](ThreeBody/GrowingMotion.lean#L66) reaches an ordinary lineup while all three distances increase. The proof gives the middle body and a time interval from the starting data. [Two calculations with different step sizes](checks/verify_expanding.py) give a numerical estimate inside that interval.
* **Lean checked.** The [possible first lineups](docs/BinaryLineups.md) at fixed energy form an [open disk in the topological sense](ThreeBody/BrakeDisk.lean#L41). Every binary collision with a prescribed positive distance to the third body occurs. [Nearby lineups](ThreeBody/BrakeDisk.lean#L46) have nearby starting triangles.
* **Lean checked.** A [lower bound on time to first alignment](ThreeBody/MinimumTime.lean#L18) and a [lower bound on potential growth](ThreeBody/UniformGain.lean#L38) exclude a [region of ordinary lineups](docs/MissingLineups.md) for every positive mass triple. The exclusion also holds for limits of possible lineups.
* **Lean checked.** Before the first alignment, every eligible triangle at [known energy](ThreeBody/InteriorUnique.lean#L67) or [known elapsed time](ThreeBody/DatedSnapshot.lean#L48) determines all positions and velocities back to release. At fixed energy the [inverse on distances is continuous](ThreeBody/SampleInverse.lean#L39).
* **Lean checked.** For any photograph taken after release through first alignment, [time and energy determine one another continuously](ThreeBody/LineSchedule.lean#L85). The [complete intervals](docs/ArrivalTimes.md) depend on whether the photograph shows a triangle, three distinct points in line or a collision.
* **Lean checked.** With distinct positions at first alignment, every time strictly above [one positive limit](ThreeBody/DelaySufficient.lean#L63) works. The limit [scales as length to the power 3/2](ThreeBody/LineDelay.lean#L83). It [falls continuously to zero at collisions](ThreeBody/LineDelay.lean#L68), where [all positive times work](ThreeBody/DatedCollision.lean#L47).
* **Numerical check.** The [3–4–5 reconstruction](docs/Snapshots.md#the-same-photograph-two-histories) estimates two starting triangles and replays both falls. [Lean checks](ThreeBody/SnapshotExample.lean#L66) uniqueness and separate bounds for this example.
* **Lean checked.** The first-lineup map [extends continuously in both directions](ThreeBody/ClosedLineups.lean#L31) to a [closed disk with three points removed](ThreeBody/DiskBoundary.lean#L62). Its [three disjoint boundary curves](ThreeBody/BoundaryArcs.lean#L56) come from flat starts. The [limiting time](ThreeBody/Approaching.lean#L44) stays positive.
* **Lean checked.** For each middle body, [the final spacing fraction increases strictly with the starting fraction](ThreeBody/LineSpacing.lean#L66) along the boundary. Every positive gap ratio gives [one size cutoff](docs/OneCutoff.md). [Every smaller lineup has exactly one release](ThreeBody/OneCutoff.lean#L74). No larger lineup can even be approximated. The [reciprocal cutoff](ThreeBody/GaugeContinuity.lean#L46) changes continuously and [determines which records work at every negative energy](ThreeBody/GaugeRange.lean#L26).
* **Lean checked.** On a [boundary curve near a binary collision](docs/ClosePair.md), halving the starting fraction of the span occupied by the close pair reduces its final fraction by a factor approaching 128. The [seventh, eighth and ninth powers](ThreeBody/PairSeries.lean#L46) give the first three terms. After dividing out the leading mass factor, both corrections are independent of the masses. Lean also gives the exact exponents for the [size cutoff and minimum waiting time](ThreeBody/PairExponents.lean#L62).
* **Interval check.** The [close-pair calculation](checks/verify_close_pair.py) tests 15 cases, down to a final spacing fraction of about $`2.55\times10^{-38}`$. [Two sets of equations](docs/ClosePair.md#numerical-check) agree in three additional cases.
* **Lean checked.** For [a falling triangle with one distant body](docs/Angles.md), the remaining fraction of the close gap normally falls as the sixth power of the initial separation ratio. [Near a right angle](ThreeBody/TiltCritical.lean#L57) it falls as the eighth power or faster when the starting cosine is proportional to that ratio. The estimates cover [all starting angles at once](ThreeBody/TiltAll.lean#L67). The [time correction](ThreeBody/TiltClock.lean#L37) changes sign with the angle.
* **Lean checked.** For every sufficiently small starting ratio, [one angle produces a collision](ThreeBody/OrbitUniqueness.lean#L67) at first alignment. It [varies continuously and separates the two possible lineups](ThreeBody/OrbitDecision.lean#L69). For equal pair masses, [only the right angle works](ThreeBody/TiltSymmetry.lean#L80).
* **Lean checked.** For unequal pair masses, aiming with the first term of the [collision formula](ThreeBody/OrbitCubic.lean#L74) leaves a gap that [shrinks as the twelfth power](ThreeBody/OrbitTwelfth.lean#L58) of the separation ratio. The [examples](docs/Angles.md#how-precisely-can-we-aim) show why the distance matters.
* **Lean checked.** Two choices of angle [reverse the middle body](ThreeBody/TiltComparison.lean#L37) and give a [limiting gap ratio of 49](ThreeBody/TiltComparison.lean#L76). The [interval calculations](checks/verify_angles.py) compare 18 pairs of triangles. A second set of equations checks the time, gap and middle body for five individual starts.
* **Interval check.** For [a nearly flat triangle](docs/LineupBoundary.md#why-the-time-matters) of masses 3, 4 and 5, the [calculation](checks/research/verify_brake_map.py) checks approach to a limiting time from both sides of the line.
* **Draft.** [Theorem D](docs/drafts/brake_map.md) also treats real analyticity and computes the boundary by a transverse linear equation.
* **Draft.** Other comparisons minimize action with the final orientation free. They include endpoints on a line and study how the minimum changes with the endpoint.
* **Draft.** At zero angular momentum, the proposed description of motions that never line up uses the limiting shape at zero energy. At positive energy it uses the final velocities and, when two tie, an additional angle.
* **Computer-assisted draft.** An [example with exact fractional starting data](docs/AlmostSymmetric.md#an-example-with-exact-starting-data) starts on a line and then has three unequal sides. The draft bounds the shape’s distance from the isosceles circle by 0.00046°. [Two grids](checks/README.md#checking-the-almost-symmetric-flyby) check the flyby. A separate argument covers the rest of time.
* **Lean checked.** For equal masses, negative energy and zero angular momentum, [a family of orbits with scalene starting triangles](docs/AlmostSymmetric.md) stays within any prescribed tolerance of a fixed isosceles circle for all time. The orbits share [a positive lower bound on separation](docs/AlmostSymmetric.md#why-a-whole-neighborhood-works). At both ends the escaping body has a nonzero limiting velocity and the triangle [approaches the same limiting shape](ThreeBody/EscapeExample.lean#L32).

[First lineups and releases from rest](docs/drafts/README.md#starting-velocities-and-first-lineups)

</details>

<details>
<summary><strong>Exact sequences of lineups and motion near total collision</strong> · Drafts and calculation checks</summary>

* **Draft.** In a range of masses including equal masses, [any prescribed sequence of middle bodies](docs/LineupSequences.md) would be possible under the stated energy and angular momentum conditions. For repeating sequences the resulting motion would return up to a rotation, possibly after two repetitions.
* **Draft.** Pick [any starting triangle](docs/drafts/exact_syzygies.md#prescribing-the-starting-positions-as-well) with equal or nearly equal masses. For energies strictly between the minimum direct-collapse energy and zero, and sufficiently small nonzero angular momentum, at least two distinct launches would give the same prescribed future sequence.
* **Computer-assisted draft.** In [two specific systems](docs/LineupSequences.md#could-we-keep-the-starting-triangle-fixed), changing only the starting velocities would let us choose the entire future lineup sequence. The [lineup check](checks/README.md#checking-prescribed-lineups) tests six local cases per system. The argument joining them into an infinite motion needs independent review.
* **Draft.** A [close pass with small angular momentum](docs/drafts/spin_matching.md) could join an incoming collapse to different outgoing motions in the limit. The proposed construction keeps the energy and limiting labeled shape and orientation fixed.
* **Draft.** In a [family with split masses](docs/drafts/geometric_phase.md), different paths through shape changes can turn the triangle in physical space even at zero total angular momentum.

</details>

<details>
<summary><strong>Action along straight paths</strong> · Lean checked</summary>

* **Lean checked.** Every ordering of three positive masses admits a balanced straight configuration. The corresponding expanding motion satisfies Newton’s equations for the two gaps. [`Masses.exists_euler`](ThreeBody/Masses.lean#L76) · [`Masses.newton`](ThreeBody/Newton.lean#L118)
* **Lean checked.** The change to relative coordinates preserves the potential and separates the kinetic energy of the center of mass. [`Masses.potential`](ThreeBody/Masses.lean#L84) · [`Masses.inertia`](ThreeBody/Masses.lean#L94)
* **Lean checked.** The lower bound applies to paths of arbitrary duration. The straight path attains it on one side of the threshold, including equality. On the other side an explicit perturbation lowers the cost. [`Euler.lower_bound`](ThreeBody/Action.lean#L160) · [`Euler.axis_attains`](ThreeBody/Orbit.lean#L102) · [`Euler.minimizes_iff`](ThreeBody/Necessity.lean#L94)
* **Lean checked.** At any nonnegative energy the expanding path reaches every positive target radius. [`Clock.ray`](ThreeBody/Clock.lean#L131) · [`Clock.reaches`](ThreeBody/Clock.lean#L145)

</details>

<details>
<summary><strong>Predicting motion at collisions</strong> · Longest flight in Lean, separate numerical tests</summary>

* **Lean checked.** [Every ordinary start in space](ThreeBody/Spatial.lean#L35) has a unique longest flight under the [two-body collision rules](ThreeBody/SpatialFlight.lean#L26). The only possible finite endpoint is total collision. Nonzero angular momentum guarantees all time.
* **Lean checked.** [Starting at contact](ThreeBody/SpatialBinaryStart.lean#L27) requires the energy, approach direction and the velocities of the third body and center of mass. The [gap law](ThreeBody/SpatialContactLaw.lean#L16) explains why neither colliding body has a finite velocity at that instant.

* **Reported calculation.** Interval bounds enclose ordinary motion. Changes of coordinates and clock let the solver follow isolated two-body collisions in the plane and in space.
* **Reported calculation.** A [three-dimensional test](docs/ResearchMap.md#3-can-we-predict-through-a-collision) encloses positions before, at and after a collision at exactly 1/4096. The velocities of the colliding pair are singular at contact.
* **Reported calculation.** Collapse-time intervals contain the known answers 1/3 and π/4 in two tests. One test assumes an upper bound on the time. Other checks follow an unequal-mass triangle through a turnaround.
* **Draft.** The [draft polynomial system](docs/drafts/global_flow.md) uses a different normalization from the [formal proof](docs/Spatial.md). Its [claims about prediction costs](docs/Prediction.md) need independent review.
* **Draft.** The [outgoing motion after a triple collision](docs/LineupSequences.md#what-this-means-for-a-triple-collision) may depend on how the near misses approach that collision.

</details>

<details>
<summary><strong>Counting close passes and estimating the work</strong> · Lean proofs and runs through times 12, 24 and 49</summary>

* **Lean checked, including the numerical inputs.** On the [original starting data](ThreeBody/SpatialInitialResult.lean#L39) the bodies stay at least 2.9 apart through time 0.1. A [different launch](ThreeBody/SpatialFlybyTurns.lean#L48) produces exactly two visits below 0.6, first A–B and then A–C. [All input and output numbers](docs/KernelRuns.md)
* **Lean proof and program runs.** The [long forecasts](docs/LongRun.md) count 13 visits by time 24 and 27 by time 49. A and C make 15 close passes. B and C make 12, including the closest of all. A and B stay at least 0.6 apart. [Full and streaming tests](ThreeBody/SpatialLongConfirm.lean#L51) · [Reproduce the runs](checks/README.md#checking-the-longer-trajectories)
* **Lean proof and program runs.** The [timing test](docs/Crossings.md) accounts for all 54 crossings of 0.6 and 27 minima below it. The pairs spend 5.235923 time units close together. [Theorem with the duration bounds](ThreeBody/SpatialTimingResult.lean#L49) · [Reproduce the checks](checks/README.md#checking-entry-and-exit-times)
* **Lean proof and program runs.** [Tracking the direction of errors](docs/Transport.md) keeps the full sequence of encounters intact over much wider ranges of starting data. With up to $`2^{-41}`$ of error in each input, the time of the closest of seven visits changes by less than $`6.9\times10^{-9}`$. [Time 12](ThreeBody/SpatialTransportRankWide.lean#L30) · [Time 49](ThreeBody/SpatialTransportRankDistant.lean#L30) · [Reproduce](checks/README.md#tracking-signed-errors)
* **Lean proof and program runs.** The [input uncertainty test](docs/Families.md) covers all combinations of changes up to $`2^{-256}`$ per input through time 12 and $`2^{-736}`$ through time 49. For every launch in the longer test, the second visit is shortest, the twentieth is longest and B and C come closest on visit nine. [Uniform theorem](ThreeBody/SpatialFamilyTest.lean#L59) · [Run the tests](checks/README.md#changing-all-the-inputs)
* **Lean proof and program run.** The [encounter theorem](ThreeBody/SpaceNewtonEventResult.lean#L64) counts seven local minima below 0.6 and seven separate visits. All pair distances stay above or equal to 0.00841. Final errors are below $`6\times10^{-24}`$ in position and $`4\times10^{-23}`$ in velocity. The kernel checked what acceptance guarantees. The [Lean program checked the 478 steps](docs/Encounters.md).
* **Lean proof and program run.** At higher precision the [same seven times and distances](ThreeBody/SpatialNominalResult.lean#L49) fall within one sixth of their predicted error allowances. Both runs passed an independent numerical check. [Reproduce the runs](checks/README.md#counting-all-seven-encounters)
* **Lean proof and program run.** The [fourteen prediction formulas](docs/Predictions.md) stay within a quarter of their stated error allowances as the common velocity multiplier changes by up to $`500\cdot2^{-144}`$ from one. The [combined bound](ThreeBody/SpatialTransportPredictions.lean#L31) also allows errors in the other inputs.
* **Lean checked.** In the [seven-pass example with masses 3, 4 and 5](docs/Seven.md#the-experiment), multiplying all three starting velocities by the same nonzero number always leaves some angular momentum. That rules out triple collision. The same conclusion holds for a separate family in which each of [22 inputs changes independently](docs/Seven.md#independent-changes-to-the-inputs) by at most $`2^{-16}`$ from its original value. [`Seven.exclude`](ThreeBody/SevenVelocity.lean#L37) · [`Seven.Neighborhood.exclude`](ThreeBody/SevenNeighborhood.lean#L104)
* **Lean checked.** For all inputs covered by the [fourteen formulas](docs/Seven.md), the time intervals stay in order and the fifth pass is closest within the reported bounds. At the original input the formula intervals fit inside both run intervals. [`Seven.table`](ThreeBody/SevenTable.lean#L39) · [`Seven.nominal`](ThreeBody/SevenTable.lean#L56)
* **Conditional Lean proof.** A different [counting rule](docs/Seven.md#what-would-prove-that-no-encounter-was-missed) works in a changed clock. It requires interval bounds that remain to be checked across the family of perturbed inputs. [`Seven.Cover.seven`](ThreeBody/SevenCount.lean#L100)
* **Reproduced calculation.** A [second program](checks/series/newton_disks.py) recovered the forces from the position curves and found [the same seven visits](docs/Twelve.md#how-we-checked-the-seven-passes), including all fourteen time and distance intervals.
* **Lean proof and program run.** A [480-step check](docs/Ribbon.md) covers every real multiplier from −2 through 2 and independent perturbations up to $`2^{-256}`$ per input. There are seven distinct visits, seven minima and no collisions through time 12. The fourteen formulas enclose the actual times and distances. [`SevenRun.physical_family`](ThreeBody/SpatialRibbonResult.lean)
* **Lean proof and program run.** [Any two exact times or distances identify the launch](docs/Secants.md) when all other inputs stay fixed. Even one missing reading and six arbitrary mistakes can make identification impossible. With $`m`$ retained readings and up to $`k`$ unknown mistakes, the sharp requirement is $`m\ge 2k+2`$. [`Measurements.pair`](ThreeBody/SpatialRibbonExact.lean) · [`Fixed.identifies_iff`](ThreeBody/SpatialRibbonSeparation.lean) · [`Observed.mixed`](ThreeBody/SpatialRibbonMixed.lean)
* **Conditional Lean proof and reproduced calculation.** Each [successful correction](docs/Refine.md) improves the numerical part of the launch estimate by 21 bits. [The theorem](ThreeBody/SpatialRibbonCorrections.lean) allows missing and corrupted readings. The benchmark separated both launches in all 26 tests with two through fourteen readings retained.
* **Lean proof and program run.** Given two trusted readings or eight good ones among fourteen, the [calculator](docs/Recovery.md) bounds the error in the reconstructed multiplier. Any single measurement can agree exactly at two launches more than one unit apart. [`Record.recover`](ThreeBody/SpatialRibbonRecovery.lean) · [`one_ambiguous`](ThreeBody/SpatialRibbonResult.lean)
* **Lean checked.** When each velocity component has an unknown error of at most $`\varepsilon`$, two nominal multipliers can describe the same physical start exactly when they differ by at most $`1000\varepsilon`$. [`overlap`](ThreeBody/SpatialRibbonOverlap.lean)
* **Conditional Lean proof.** The [work estimate](docs/EncounterBudget.md) uses 864 steps in a changed clock. At 40 bits of accuracy, the plan calls for 828,364,320 coefficient products and at most 1,194 state evaluations. Lean checks the formulas, the search and both stopping rules. The bounds for the actual trajectories remain to be verified. [`Seven.Plan.Scan.forty_bits`](ThreeBody/SevenOutput.lean#L64)
* **Lean checked for the supplied table.** The [22-input model](docs/Seven.md#reproducing-the-coefficient-checks) has 3,850 linear and quadratic coefficients. Lean checks [all fourteen summaries](ThreeBody/ReadingProjection.lean#L16). Given the stated error allowances, [successive times differ by more than 0.75](ThreeBody/ReadingForward.lean#L38) and the fifth pass is closest. The error allowances for the full range of physical inputs still need verification.
* **Reported calculation.** The [longer runs](docs/ResearchMap.md#4-what-happens-after-repeated-close-encounters) report 13 qualifying passes in 24 time units and 27 in 49. The closest distance in the ninth pass is below 0.000415.
* **Reported calculation.** A different system with a distant third body allows a prediction of seven encounters from initial bounds. This guarantee applies to that family only.
* **Draft.** The [work estimates](docs/drafts/global_budget.md) account for rejected steps, changes of coordinates and the precision needed through repeated encounters. Some guarantees from initial conditions alone are much too large to use.
* **Draft.** Systems with the same conserved quantities can have very different encounter counts. Bounding the minimum separation alone leaves open how often close passes occur.

</details>

<details>
<summary><strong>Forecasting across many revolutions</strong> · Drafts and calculations</summary>

* **Draft.** A [forecast before total collapse](docs/drafts/fast_forecast.md) would allow a two-body collision even at the requested time. Its cost bound depends on how close all three bodies come together. A nonzero starting angular momentum gives a way to bound that cost in advance.
* **Draft.** A [change of clock](docs/drafts/entire_clock.md) smooths two-body collisions. Related arguments distinguish the [number of input digits required](docs/drafts/linear_precision.md) from the work of the calculation and [time spent at small system size](docs/drafts/intrinsic_length.md).
* **Draft.** [Counting and locating individual minima](docs/drafts/compressed_events.md) without printing the entire list requires extra bounds near flat minima and the distance cutoff.
* **Reproduced calculation.** In two examples with a [very distant third body](checks/README.md#counting-distant-encounters), the closest pair reaches 699,970,842,190 minima before time 2⁴⁰. One example includes repeated exact two-body collisions.
* **Reported calculation.** A [small change to a collapse launch](docs/Prediction.md#a-near-miss-that-leaves-a-bound-pair) preserves energy, angular momentum and the initial rate of shrinkage. The modified motion misses total collision and leaves a pair with 902 local minima of its separation before time 1.
* **Draft.** The [smallest size reached so far](docs/drafts/closest_record.md) and positions weighted by it may remain affordable to approximate even at total collapse. Deciding whether the minimum is exactly zero is a separate task.

</details>

<details>
<summary><strong>How starting errors affect a forecast</strong> · Drafts and reproduced arithmetic</summary>

* **Draft.** The [sensitivity of closest approach](docs/drafts/turn_regularity.md) depends on whether the motion misses, collapses toward an equilateral triangle or collapses toward a balanced line.
* **Draft.** The [probability of a close triple approach](docs/drafts/near_miss_law.md) is related to the energy that may keep a pair together afterward. A [second argument](docs/drafts/singular_tails.md) treats triangles where different collapse velocities merge.
* **Draft with reproduced arithmetic.** For one [distribution of starting states](docs/Prediction.md#if-the-initial-conditions-are-uncertain), the proposed probability of ever shrinking below a specified size is at most 2⁻⁵³. The [replay](checks/README.md#uncertain-starting-data) checks constants and inequalities. The estimate applies to that distribution.

</details>

<details>
<summary><strong>Reconstructing motion from changes in size</strong> · Lean proofs and open questions</summary>

Here “size” means [the moment of inertia](docs/ResearchMap.md#5-how-much-can-one-measurement-reveal). Each derivative measures how quickly the previous measurement is changing.

* **Lean checked.** One [finite list of derivatives](ThreeBody/SpatialSignalLaunch.lean#L28) of the moment of inertia determines [the entire size record, the maximal time interval and all binary collision dates](ThreeBody/SpatialSignalOutcomes.lean#L25). It works for every ordinary launch. [The proof and an independent upper estimate](docs/FiniteRecord.md) explain the limits of this result.
* **Lean checked.** [One finite comparison](ThreeBody/SpatialAllRowsUniform.lean#L72) works at any shared instant, even a collision. [How the test works](docs/AllOrders.md) explains the difference between identifying a graph and finding the motion behind it.
* **Lean checked.** For the three distances at fixed masses and gravity, [order five suffices](ThreeBody/SpatialSideFive.lean#L37) and [four can fail](ThreeBody/SpatialSideSharp.lean#L48). The [program for rational inputs](docs/SideRecord.md#run-the-test-in-lean) reports the first order where the two launches differ or certifies agreement for the entire motion.
* **Lean checked.** In a plane [order three suffices](ThreeBody/SpatialCongruenceThird.lean#L67) and [order two can fail](ThreeBody/SpatialCongruencePlanar.lean#L41). In space [at most two motions](ThreeBody/SpatialCongruenceOrbit.lean#L72) can fit through order two, allowing for a common change of frame. [An exact test](docs/SameMotion.md#count-the-possibilities-in-lean) counts the motions with identical full distance records.
* **Lean checked.** A [six-reading test](ThreeBody/SpatialWeighSix.lean#L68) identifies all three masses at rest on a noncollinear triangle with at least two unequal sides. The [rational solver](ThreeBody/SpatialWeighSolve.lean#L52) checks existence as well as uniqueness. A [moving triangle](ThreeBody/SpatialWeighLaunch.lean#L24) requires different data, including the relative speeds.
* **Lean checked.** The same [six readings at rest](ThreeBody/SpatialCongruenceRelease.lean#L37) determine the entire motion up to frame. [Fifteen suffice for a moving triangle](ThreeBody/SpatialCongruenceFifteen.lean#L54) under the same geometric assumptions. If only the moment of inertia is available and gravity can vary, [an exact scaling](ThreeBody/SpatialCongruenceSignal.lean#L32) preserves the graph and lifetime.
* **Lean checked.** [Two contacts with distinct outside masses](ThreeBody/SpaceFlyoutCoulombImpactTwoSystems.lean#L75) and nonzero slope at one recover all three masses at known gravity. [The 32, 8, 1 motion](ThreeBody/SpaceFlyoutCoulombImpactRunOrbit.lean#L94) and [an example with recurring collisions](ThreeBody/SpaceFlyoutCoulombImpactOneLate.lean#L85) also have [finite tests at launch](docs/ImpactRecord.md#measurements-away-from-contact). [Decimal contact times](docs/ImpactRecord.md#independent-numerical-check) come from a separate interval calculation.
* **Lean checked.** For a recurrent colliding pair with a linearly escaping third body, [all possible mass lists](ThreeBody/SpatialSignalSpectrum.lean#L54) are permutations and changes of scale. [One sufficiently late contact of equal partners](ThreeBody/SpaceFlyoutCoulombImpactMeasured.lean#L53) recovers all masses at known gravity, the energy and the angular momentum magnitude.
* **Lean checked.** For [any positive masses](ThreeBody/SpatialImprintRecurrent.lean#L79) under these escape and collision assumptions, [a finite order of exact derivatives](ThreeBody/SpatialImprintFull.lean#L30) identifies the whole motion. Even [samples accumulating at a binary collision](ThreeBody/SpatialImprintFull.lean#L46) can suffice. [Audit](docs/AuditOneGraph.md)
* **Lean checked.** In a [fully specified unit-mass example](ThreeBody/SpatialImprintWindow.lean#L79), any one positive-time collision of the pair suffices. The [first-collision numerical check](docs/OneGraph.md#check-the-first-collision-numerically) gives the approximate date and the seven quantities separately.
* **Lean checked.** With the masses, gravity and energy given, [one collision at any angle](ThreeBody/SpatialEverySixteen.lean#L43) identifies the whole orbit. The [order-13 test](ThreeBody/SpatialEveryTilt.lean#L43) covers most angles. The [independent checks](docs/AnyContact.md#independent-series-checks) include 36 paired comparisons at the exceptional angles.
* **Lean checked.** [Order 16 is optimal](ThreeBody/SpatialFourthUniversal.lean#L51) with those inputs. For unknown masses the [12 or 14 rule](ThreeBody/SpatialFourthOptimal.lean#L56) covers a collision on the axis with a slope and energy condition. The [independent tests](checks/research/impact_orders.py) check where pairs of series first differ.
* **Lean checked.** Given energy and angular momentum but no masses, [there are at most two orbits](ThreeBody/SpatialDoubleTwoOrbits.lean#L75). [Exactly two](ThreeBody/SpatialDoubleWitness.lean#L83) can fit even without supplying the extra information. The [nonzero-slope bound of four](ThreeBody/SpatialDoubleFour.lean#L94) needs only the size record.
* **Lean checked.** [The angle test](ThreeBody/SpatialSweepTest.lean#L62) determines whether order 17 resolves a tie. [Two escaping orbits](ThreeBody/SpatialSweepTwins.lean#L65) still tie at 17.
* **Lean checked.** [Which records are possible?](docs/AllOrders.md#could-any-collision-produce-these-numbers) A test at any order allows zero angular momentum. Every impossible infinite list has a [finite obstruction](ThreeBody/SpatialAllRowsConsistent.lean#L85). [Two different orbits](ThreeBody/SpatialLiftCount.lean#L81) still agree through order 19 with the same energy and angular momentum vector.
* **Lean checked.** [Two orbits match through 23 and separate at 24](ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L50). The [measurement error theorem](ThreeBody/SpatialLongMatchExamples.lean#L51) gives the limit of what an observer can distinguish in both [examples](docs/LongMatch.md).
* **Lean checked.** [No test through order 25 always recovers the sign of the energy](ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeRule.lean#L65). The [two examples](docs/HiddenEnergy.md) and the [general measurement theorem](ThreeBody/SpatialHiddenEnergyUniform.lean#L90) quantify how the precision needed to distinguish two alternatives depends on the observation time.
* **Lean checked.** [Three orbits through order 17](ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioExact.lean#L65) can share the same energy or the same angular momentum. [Two or three readings](ThreeBody/SpatialWindowSharpBudget.lean#L139) are optimal in the two [sampling problems](docs/ThreeChoices.md).
* **Lean checked.** [Order 16 is the first order](ThreeBody/SpatialInfiniteLeast.lean#L71) that always leaves a finite list of orbits at a binary collision. The [upper bound of 120](docs/FiniteOrbits.md#where-120-comes-from) requires no mass measurements.
* **Lean checked.** [Nine fixed measurements suffice](ThreeBody/SpatialSparseUpper.lean#L86). [Eight can fail](ThreeBody/SpatialSimilarityLeast.lean#L90) even for motions with nonzero angular momentum that exist for all time.
* **Lean checked.** [The test for an infinite family](ThreeBody/SpatialPrefixDichotomy.lean#L102) uses both signs of one square root. At order 15, the [possible next coefficients](docs/FreeDirection.md#what-can-the-next-coefficient-be) fill at most one interval of positive length plus isolated points.
* **Lean checked.** [Five different mass triples](docs/MoreOrbits.md) give the same size coefficients through order 17. With known masses and gravity, [two orbits can agree through order 19](ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownExact.lean#L71).
* **Lean checked.** [Order 20 is the smallest guaranteed order](ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61) for all mass triples when the masses and gravity are given. The [proof](docs/Twenty.md#why-the-last-tie-has-to-break) identifies the initial data and entire orbit at any binary collision.
* **Lean checked.** [Three coefficients decide time symmetry](ThreeBody/SpatialTimeMirrorCheck.lean#L54) for the whole orbit. For an asymmetric motion with known masses, [order 19 suffices](ThreeBody/SpatialTimeMirrorCheck.lean#L66). [Two examples](docs/Reversal.md#why-order-19-matters) require 19 and 20 respectively, even at a prescribed time to first collision.
* **Lean checked.** [Three is the minimum](ThreeBody/SpatialSymmetryQueriesMinimum.lean#L64) for a symmetry test with unknown masses. In a separate identification test with known masses, [a seventh coefficient can fail](ThreeBody/SpatialParitySeventh.lean#L86) after the prescribed six.
* **Lean checked.** [All four least orders occur](ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) for positive real masses. [One polynomial of degree at most ten](docs/MassTest.md#how-the-test-works) determines which applies. [The calculator](MassOrder.lean) runs the [proved function](ThreeBody/SpaceSturmOrder.lean#L54) for three rational masses. [A second mode](ThreeBody/SpatialMassInputsExamples.lean#L51) uses two rational ratios.
* **Lean checked.** [At most three exceptions](ThreeBody/SpaceRarityThree.lean#L62) for any fixed lighter pair. The [complete classification with masses 41 and 59](ThreeBody/SpaceRarityPhase.lean#L15) gives [three irrational exceptions](ThreeBody/SpaceRaritySharp.lean#L56). See [why a decimal search misses all three](docs/ThreeRatios.md#independent-arithmetic-checks).
* **Lean checked.** The [full mass diagram](docs/Thresholds.md) gives [the least order](ThreeBody/SpaceRarityFull.lean#L49) for every positive mass triple. See [the sharp cutoff](ThreeBody/SpaceRarityUniform.lean#L77), [the one-unit transfer](ThreeBody/SpatialTransferInteger.lean#L42), [the exact error limit](ThreeBody/SpatialTransferPrecision.lean#L30) and [the limit of finite readings](ThreeBody/SpatialTransferBoundary.lean#L41).
* **Lean checked.** [The critical ratio](docs/CriticalMass.md) has [one exceptional split](ThreeBody/SpaceRarityOptimal.lean#L38) at equality. See [the exact decimal bounds](ThreeBody/SpaceRarityOptimal.lean#L50), [the interval of order-18 splits](ThreeBody/SpatialMassBandRule.lean#L30) and [how fast its endpoints can move](ThreeBody/SpatialMassBandBounds.lean#L42).
* **Lean checked.** [The two degrees and the obstruction to radicals](ThreeBody/SpatialCriticalThreshold.lean#L58) apply at the physical threshold. [Every ratio of two individual masses](ThreeBody/SpaceRarityPairAll.lean#L17) there has degree 802. The [proof guide](docs/CriticalAlgebra.md) explains why the polynomial describes the actual cutoff.
* **Lean checked.** [Six splits become seventy-eight](docs/MillionSplits.md) when the heavy mass increases by 12 units. See [the first four boundary points](ThreeBody/SpatialMassProbeSix.lean), [all the other splits](ThreeBody/SpatialMassProbePhysical.lean#L49) and [three exact counts](ThreeBody/SpatialMassProbeMillion.lean#L54).
* **Lean checked.** [Searching the integer splits](docs/GridSearch.md) takes at most [34 tests](ThreeBody/SpatialSplitSearchLimit.lean#L85) when the lighter total is one million and the mass ratio is in range. Lean proves [the answer for every split](ThreeBody/SpatialSplitSearchClassify.lean#L22) and [the count](ThreeBody/SpatialSplitSearchExact.lean#L55).
* **Lean checked.** The [exact count for every pair of lighter masses](docs/LightSplit.md) takes the values 3, 2, 1 and 0. See the [two cutoffs](ThreeBody/SpaceRaritySplits.lean#L13), [realization at any gravity](ThreeBody/SpaceRaritySplitData.lean#L33) and [rounding thresholds](ThreeBody/SpatialShareBinary.lean#L30).
* **Lean checked.** For [the rational 41-to-59 family](docs/TwoSigns.md), the transition has [degree 29](ThreeBody/SpaceRarityExactDegree.lean#L45). A fixed list of rational polynomial signs must contain [at least two tests, one of degree 29 or more](ThreeBody/SpaceRarityPhysicalTests.lean#L86). Two tests of degrees 1 and 29 attain both bounds.
* **Lean checked.** For that same family, [the exact measurement limit](docs/MassPrecision.md#the-exact-limit) follows from the two closest fractions with different answers. Given a denominator bound and a reading with an error bar, [the calculator](MassPrecision.lean) finds [every compatible order and a simplest example for each](ThreeBody/SpatialFareyWitness.lean#L24).
* **Lean checked.** [Direct rounding](docs/Rounding.md) gives the same answer for two different orders at [six consecutive precisions](ThreeBody/SpatialRoundingExample.lean#L29). Changing the denominator limit and reporting unit allows [arbitrarily long runs](ThreeBody/SpatialRoundingLong.lean#L40). The [sharp bound over reporting units](ThreeBody/SpatialRoundingGuarantee.lean#L50) also gives the relative error limit.
* **Lean checked.** With the masses known, [six coefficients are necessary and sufficient for a finite list](ThreeBody/SpatialWeighedMinimum.lean#L90). The proposed six admit [exactly 24 orbits in the worst case](ThreeBody/SpatialTwoDozenSharp.lean#L74) for distinct masses. [One size measurement](ThreeBody/SpatialSampleReliable.lean#L82) can resolve the list. [All five sharp error exponents occur](ThreeBody/SpatialSampleFive.lean#L68).
* **Lean checked.** [Sharp orders at a changing angle](docs/SharpAngles.md) are 17 in general and 15 when the squared cosine is at least one third, assuming its rate is nonzero and the two conserved quantities are given. For [known masses with equal colliding partners](ThreeBody/SpatialSplitEqual.lean#L67) the least order for the orbit is 16 without supplying energy.
* **Lean checked.** [One collision on the axis](ThreeBody/SpatialAxialEvent.lean#L57) suffices even for unequal masses under [slope, energy sign and mass conditions](docs/AxialContact.md#what-the-eight-readings-determine). An [explicit example](ThreeBody/SpatialAxialWindow.lean#L63) guarantees a collision within 4/3 time units. The [first-contact calculation](checks/research/axial_record.py) is separate.
* **Lean checked.** The [largest mass ratio](ThreeBody/SpatialAliasThreshold.lean#L55) for a guarantee across all mass splits lies in an [interval of width 10⁻¹⁵](ThreeBody/SpatialAliasEnclosure.lean#L106). For every larger ratio, [two escaping systems](ThreeBody/SpatialAliasThreshold.lean#L67) can agree on all eight readings at their first collisions. [Numerical checks](checks/research/axial_threshold.py) include two explicit pairs.
* **Lean checked.** [Any binary contact state](ThreeBody/SpatialRayRealization.lean#L54) with nonzero outside separation, a unit approach direction, given outside velocity and energy can occur as the first collision of a suitable regular launch. For [any unequal pair](ThreeBody/SpatialRaySharp.lean#L67), two escaping motions agree on the first seven readings at that collision and disagree on the eighth.
* **Lean checked.** [An executable test](ThreeBody/SpatialScaleDecision.lean#L58) compares any two valid rational launches up to frame, labels and scale. If one motion has a recurrent colliding pair during linear escape, [one exact reading at almost any time](ThreeBody/SpatialScaleReading.lean#L54) distinguishes its orbit from all inequivalent rational candidates alive then. The exceptional set is countable.
* **Lean checked.** For [any finite list of motions](ThreeBody/SpatialScaleReliable.lean#L39), a rational time with positive clock and reading tolerances separates all different size histories. [Opposite turns of an unequal-mass triangle](ThreeBody/SpatialScaleLimits.lean#L63) show why some different motions remain indistinguishable.
* **Lean checked.** [Seven types of final motion](docs/FinalMotion.md) can be distinguished using [the long-term behavior of this number](ThreeBody/SpaceFlyoutCoulombReadout.lean#L105), with no velocity, energy or time derivative supplied. The proof includes motions through binary collisions.
* **Lean checked.** The same outcomes follow from [integer readings](ThreeBody/SpaceFlyoutCoulombCadence.lean#L78) or [bounded time errors and specified measurement errors](docs/SizeSamples.md#what-survives-errors). The tests use infinitely many readings.
* **Lean checked.** With enough variation, [two differences of the size record](docs/EnergyRecord.md) recover the [conserved energy](ThreeBody/SpaceFlyoutCoulombScalarRead.lean#L91). For a linearly escaping body and a bounded pair whose separation keeps varying, they also give the [periodic separation multiplied by a mass factor](ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L88).
* **Lean checked.** Given the total mass and gravity, a [sufficient inequality](ThreeBody/SpaceFlyoutCoulombOrbitMass.lean#L62) lets us [identify the three masses](docs/Weigh.md) from the full size record in these cases. [The finite version](ThreeBody/SpatialSignalWeigh.lean#L36) uses derivatives at one instant. [Both tests](Readings.lean#L41) apply to the two right triangles and their spatial neighborhoods.

* **Lean checked.** For direct collapse, the [first two right derivatives](docs/Measurements.md) determine the initial rate of shrinkage and energy. With the masses, triangle and center motion fixed, at most one direct launch fits both readings. [`Trace.first`](ThreeBody/MomentTrace.lean#L25) · [`Trace.second`](ThreeBody/MomentTrace.lean#L31) · [`Trace.direct_unique`](ThreeBody/MomentTrace.lean#L74)
* **Lean checked.** The first derivative alone determines one direct launch if it is zero or negative. The second derivative alone determines one above a threshold, including equality. Between the lowest possible second derivative and that threshold, at least two launches share the reading. [`Trace.by_slope`](ThreeBody/TraceLaunch.lean#L51) · [`Trace.by_curvature`](ThreeBody/TraceLaunch.lean#L56) · [`Trace.curvature_range`](ThreeBody/CurvatureRange.lean#L20) · [`Trace.ambiguous`](ThreeBody/CurvatureRange.lean#L27)
* **Lean checked.** The second derivative alone gives [exactly two direct launches](ThreeBody/LaunchCounts.lean#L71) in the range of the size test. For an equilateral triangle, [the count covers every reading](ThreeBody/LaunchCounts.lean#L80).
* **Reported calculation.** Reproducing the known figure-eight orbit tested the numerical method. Exact determinant calculations then tested whether changes in size distinguish nearby states.
* **Draft.** With conserved quantities fixed, derivatives through order four in the plane or six in space would distinguish nearby states at regular points after removing symmetries.
* **Draft.** For motions that keep their shape, four measurements of size and its derivatives would identify the possible states at fixed energy and angular momentum, including circular motion. Separate work treats nearby symmetric states where a linear test fails.
* **Draft.** For bodies that stay on a line but change their spacing ratios, the proposed derivative bounds are seven while the shape is changing and twelve even at a turning point, given masses and energy.
* **Draft.** If the starting triangle, masses and energy are known and angular momentum is zero, order seven would generally recover the velocities. One unequal-mass test requires order six.
* **Draft.** At an isolated binary collision, a fractional power in the size record would identify the colliding pair up to equal masses. Higher terms can encode the incoming direction.
* **Draft.** [Numerical bounds](docs/drafts/finite_observation_order.md) on the order needed to compare exact histories for fixed masses require further review. Other drafts study unknown masses, noise and near symmetry.

[Size records and their limits](docs/SizeRecords.md)

</details>

<details>
<summary><strong>Recovering motion and masses from a size record</strong> · Drafts and reproduced calculations</summary>

* **Draft.** At an ordinary instant, [known masses](docs/drafts/generic_inertia.md) and exact derivatives through order 7 in a plane or 9 in space would identify a generic relative state. For [unknown masses](docs/drafts/mass_inertia.md) the proposed orders rise to 10 and 12. The [assumptions and exceptions](docs/SizeRecords.md) matter.
* **Computer-assisted draft.** In an unequal-mass example, the size at [times 1, 7, 13 and so on](docs/SizeRecords.md#one-number-every-six-time-units) could follow any sequence of low, middle and high readings. The draft predicts that each additional reading can require more precision in the initial velocities.
* **Draft with coefficient checks.** An [exact size record of a motion that collapses](docs/drafts/collapse_inertia.md) could determine the entire relative motion if the masses are known. If the shape changes, the [second argument](docs/drafts/collapse_masses.md) would identify the masses as well.
* **Reproduced calculation.** At a [two-body collision](docs/SizeRecords.md#when-two-bodies-meet), two histories can match through degree 19 and differ at degree 20 in the signed cube root of elapsed time. [Symbolic and interval checks](checks/README.md#recovering-motion-from-size) support the proposed degree-20 uniqueness result for known masses.
* **Draft.** The [escape argument](docs/drafts/hyperbolic_inertia.md) would recover the masses and relative motion if the final velocities are distinct and avoid the balanced shapes specified in the draft.

</details>

<details>
<summary><strong>Recovering the initial state from close passes</strong> · Lean proof for the table and a conditional result for physical motion</summary>

* **Lean checked for the quadratic model.** Each of seven encounters gives a time and a distance. The [same coefficient table](ThreeBody/ReadingForward.lean#L47) gives [all 91 inverse bounds](docs/ReadingTable.md) for twelve inputs. Two readings may be missing, or [one can be wrong](ThreeBody/ReadingPolynomial.lean#L49) without our knowing which one.
* **Conditional Lean proof for physical motion.** The [transfer theorem](ThreeBody/ReadingTransfer.lean#L52) uses [derivative estimates](ThreeBody/ReadingTransfer.lean#L15) for the actual time and distance of each pass. [Python reproduces the arithmetic](docs/Measurements.md#checking-the-numerical-bounds). Verifying the physical estimates remains open.

</details>

<details>
<summary><strong>Escape, permanent pairs and long-term prediction</strong> · What we can prove about the motion after escape and what remains open</summary>

* **Lean checked.** [Burrau’s triangle](docs/Burrau.md) gives a [verified example](BurrauKernel.lean#L120) of an escaping body and a bound pair. The [conclusions](ThreeBody/SpatialBurrauPermanent.lean) include the limiting relative velocity, angular momentum component and energy of the pair.
* **Lean checked.** Every orbit detected by the [six-comparison search](docs/Detector.md) has [a limiting escape velocity and a negative limiting energy for the pair](docs/PairEnergy.md). The [energy correction](ThreeBody/SpatialKeplerCorrection.lean#L56) gives an error bound proportional to the inverse cube of time.
* **Lean checked.** The same search [recognizes exactly](ThreeBody/SpatialKeplerRecognition.lean#L62) when A has a nonzero limiting velocity relative to the pair and the pair approaches a collision-free periodic orbit. [That orbit is unique](ThreeBody/SpatialKeplerAsymptote.lean#L51). The [position and velocity bounds](docs/Kepler.md#what-the-estimates-say) apply at the same physical time.
* **Lean checked.** When the departing body [slows to zero](docs/SlowPair.md), the pair still approaches a [unique periodic relative motion](ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79). No minimum separation is assumed.
* **Lean checked.** At negative energy [two position measurements](ThreeBody/SpaceFlyoutDichotomy.lean#L61) can establish escape. If the specified body never escapes at least linearly, [an explicit bound](ThreeBody/SpaceFlyoutDichotomy.lean#L76) applies on every time interval, including at collisions.
* **Lean checked.** Suppose the pair stays between two fixed positive distances over the whole future. If the third body fails to escape at least linearly, [its distance can grow at most on the scale of time to the power 2/3](docs/Detection.md#a-bound-when-this-outcome-fails).

* **Draft.** An [expanding system](docs/drafts/escape_observables.md) can have well-defined average velocities even when individual speeds oscillate. A [separate test](docs/drafts/bound_pair.md) would confirm a permanent pair while the third body escapes.
* **Draft.** For destinations that move farther away, the [limiting launch rule](docs/drafts/distant_targets.md) depends on how the target recedes. At zero energy the [proposed second mass threshold](docs/drafts/zero_boundary.md) is 221/12 for unit outer masses. It governs a different question from the 55/4 action threshold.
* **Draft.** At negative energy a third body may escape, stay bounded or [return repeatedly from arbitrarily far away](docs/drafts/final_motions.md). Deciding which occurs can require information from arbitrarily late digits of the inputs.
* **Draft.** A [fixed bounded motion away from collisions](docs/drafts/fixed_orbit.md) may be expensive to predict at widely separated times. A [different construction](docs/drafts/arbitrary_records.md) proposes encoding any computable sequence in a bounded motion with increasingly close triple approaches. Both allow real velocities specified by programs.

</details>

<details>
<summary><strong>What can a computer decide from the starting data?</strong> · Lean test for exact inputs, other cases in draft</summary>

* **Lean checked.** The [sign](ThreeBody/ShapeGain.lean#L59) and [speed](ThreeBody/ShapeLaunch.lean#L71) of the initial shape change can rule out direct collapse. In a [worked example](ThreeBody/SlowTriangle.lean#L118) the speed test excludes one proposed launch even though two others work.
* **Lean checked.** For [radial velocities on any triangle](ThreeBody/RadialDecision.lean#L44), and for [any velocities on an equilateral triangle](ThreeBody/RadialDecision.lean#L73), a direct collapse test works at every energy.
* **Lean checked.** For equilateral starts at nonnegative energy the [test](docs/StartingData.md#tests-on-the-initial-state) uses only the supplied positions and velocities. It requires exact equality. [`Sundman.equilateral_test`](ThreeBody/Equilateral.lean#L84)
* **Lean checked.** At nonnegative energy, [two convergent estimates](docs/PositiveTime.md) bound the time of a triple collision, including after earlier lineups or regularized binary contacts. [Lower equality](ThreeBody/RadialSeriesFastest.lean#L28) · [Upper equality](ThreeBody/RadialSeriesExtremes.lean#L39) · [Numerical examples](checks/README.md#checking-the-collapse-time-bounds)
* **Lean checked.** The [sharper speed inequality](ThreeBody/SharpLaunch.lean#L51) and [turning test](ThreeBody/MiddleDirection.lean#L41) detect different failures. The [middle side](ThreeBody/MiddleDirection.lean#L54) obeys the same rule for every choice of masses. [Proof and examples](docs/Turning.md)
* **Reported calculation.** A separate test for exact fractional inputs returns collapse, no collapse or undecided.
* **Draft.** For inputs supplied one digit at a time, deciding exact collision can require knowing whether an infinite stream ever contains a 1. The draft treats the distinction between a binary encounter and a near miss, and a separate nonnegative-energy collapse question.
* **Draft.** At negative energy the proposed test for eventual collapse is as hard as deciding whether an infinite stream contains only finitely many 1s. The proposed lower bounds include unequal masses, fixed scalene triangles and motions without binary collisions.
* **Draft.** With an energy lower bound and a finite deadline the proposed number of exact yes-or-no tests grows in steps with the deadline. Promising collapse by the deadline saves one such test in the stated bound.
* **Draft.** Computing an entire path stopped at total collapse, its lifetime and one number measuring accumulated size may each require the same information. Computing both time directions can require more.

[What a stream of digits changes](docs/ResearchMap.md#6-which-questions-might-require-more-information). These claims about arbitrarily long input streams leave the problem for exact rational starting data open.

[Exact input and decision problems](docs/drafts/README.md#earlier-lineups-and-exact-decisions)

</details>

## Questions for independent review

* **Permanent escape.** Can independent reviewers [rebuild the 410-step example](docs/RightTriangle.md#reproduction), check [the comparison with Lemma 6](docs/Escape.md#comparison-with-lemma-6) and [reproduce Burrau’s full proof](docs/Kernel.md#reproduction)? Does the [planar theorem](BurrauKernel.lean#L163) capture the physical question?
* **Final motion from size alone.** How much of [the test using only the moment of inertia](docs/FinalMotion.md#how-to-read-the-coefficients) follows directly from earlier asymptotic expansions? The key comparison includes motions through binary collisions and identification of the isolated mass.
* **A finite comparison.** Can anyone improve the [order bound](docs/FiniteRecord.md#an-explicit-upper-bound-outside-lean) or point to an earlier argument that includes every binary collision and both ends of the time interval?
* **Three distance records.** Does earlier work on Lagrange’s equations give [the sharp orders of three and five](docs/SameMotion.md), including the equilateral exception and motions with binary collisions?
* **The size graph at collisions.** Is there earlier work giving the [sharp observation orders](docs/SharpOrders.md), the [bound of two orbits](docs/TwoOrbits.md) or the [angle test](docs/AngleTest.md)? How long can a tie with the same energy and angular momentum persist [past order 23](docs/LongMatch.md)? How many orbits can fit with no extra data?
* **Weighing a triangle.** Where else does the [factorization and sign of the determinant](docs/SixReadings.md#where-the-linear-equations-come-from) appear? How does the sensitivity to measurement errors depend on the shape?
* **Information in a collision.** Does earlier work on the local expansion of a binary collision contain [this recovery of three masses from the size graph](docs/ImpactRecord.md#where-the-third-mass-comes-from)?
* **The motion of a hidden pair.** Are there earlier results that recover [the energy, masses and limiting separation including phase](docs/Weigh.md) from a scalar record with an unknown offset and linear drift?
* **Infinitely many collisions.** Is there an earlier proof of [the necessity of the symmetries Lévy listed](docs/LongRange.md#what-lévy-suggested)? The [last distance estimate for unequal masses](ThreeBody/SpaceFlyoutCoulombEighth.lean#L45) and [exact symmetry from limiting data](ThreeBody/SpaceFlyoutCoulombRigidity.lean#L53) are the two steps I’d most like checked.
* **Ruling out even one collision.** Is a [uniform bound on the change in the pair’s angular momentum](ThreeBody/SpatialShearAvoidance.lean#L50) proportional to its starting value known for [this full set of velocities](docs/VelocitySphere.md)?
* **Infinitely many near misses.** How much of [the launch construction](docs/Integrals.md), [the distance constant at actual minima](docs/Torque.md) and [the seventh-power bounds](docs/GapScale.md) follows from [Chazy or Lévy](docs/NearMisses.md#historical-scope)? Which quantities did earlier results fix simultaneously?
* **Finding the launch.** Has the [change in final angular momentum](docs/Tuning.md#why-the-answer-is-unique) been bounded this tightly before? Can the estimate [from starting data alone](docs/Tuning.md#a-calculation-without-following-the-orbit) be extended to unequal masses?
* **Collision sequence.** Does earlier work give [one collision launch per pass](docs/Collisions.md#the-collision-sequence) on an explicit velocity interval? Can the [two-sided distance estimate](docs/Collisions.md#how-close-can-they-ever-get) be extended to less restricted initial data?
* **Recognizing escape.** Where do [earlier criteria](docs/References.md#conditions-for-escape) imply the same [eventual success guarantee](ThreeBody/SpaceFlyoutRecognition.lean#L26) for a pair with a positive minimum separation? What is already known about [testing at a collision](docs/Ejection.md#why-it-works-at-a-collision) and [the bound between two observations](docs/Ejection.md#a-check-using-positions-at-two-times)?
* **A sharper escape test.** Does an earlier result give the same [optimal cutoff and equality cases](docs/Work.md#choosing-the-length) for arbitrary masses? The [comparison with Griffith](docs/Work.md#comparison-with-griffith) isolates one change in a specific formula.
* **Forecasting.** Can we [reduce the cost of the search](docs/Detector.md#how-a-finite-search-can-be-complete-for-this-outcome)? How do the [phase and velocity estimates](docs/Kepler.md#prior-work-and-scope) compare with the classical results, particularly for circular limits?
* **Checking close passes.** Can we predict a reasonable number of steps for the [27-visit example](docs/LongRun.md) using only the initial data? Which parts of the error estimates cost the most precision?
* **Series solution.** How does the [uniform width in the new clock](ThreeBody/SpaceExplicit.lean#L16) compare with existing bounds after allowing for the change of time? Can the [repeated short steps](docs/Steps.md) reach useful physical times at an affordable cost?
* **Two-body collisions.** Do the [physical conditions](ThreeBody/SpatialFlight.lean#L26) capture the intended continuation for labeled point masses? How does the [proof of maximality](docs/Spatial.md#4-compare-every-physical-motion) compare with classical formulations?

* **Release from rest.** Does the [middle-body classification](docs/FirstMiddle.md) address the unequal-mass question in [Section 5.2](https://arxiv.org/pdf/2611.41774#page=20)? Are earlier proofs known for the open sets of counterexamples?
* **Time to alignment.** Is the [energy-only bound](docs/LineupTime.md) known in this form? Can the maximum time be reduced further by using the motion of the triangle during the fall?
* **Recovering a fall.** How do the [fixed-time and fixed-energy uniqueness statements](docs/Snapshots.md) relate to known results on brake orbits? Does the [comparison at a singular endpoint](docs/BrakeMap.md#the-last-frame) cover the intended physical setting? Is a proof of injectivity for the [brake-to-syzygy map](https://arxiv.org/pdf/1109.1089#page=1) already known?
* **Counting collapse velocities.** Does the [argument for three, two and one](docs/drafts/first_lobe.md) exhaust the possible earlier lineups and handle the merger at the critical energy?
* **Zero angular momentum.** In the [construction for reduced patterns](docs/drafts/zero_momentum_words.md), can every local passage be built on common balls with the [uniform derivative bounds](ThreeBody/PassageBalls.lean)?
* **Exact lineup sequences.** Does the [proposed construction](docs/LineupSequences.md#what-needs-independent-review) keep every join free of extra crossings, with a bound independent of the length of the sequence?
* **Almost symmetric motion.** Does the [formal statement](ThreeBody/EscapeExample.lean#L45) match [Question 3](docs/References.md#almost-isosceles-motion)? Is there an earlier solution? What changes if all three bodies must stay bounded?
* **Celestial mechanics.** Do the [direct-collapse assumptions](docs/DirectCollapse.md#scope-of-the-formalization) and the [rules for earlier two-body collisions](docs/StartingData.md#which-motions-count) cover the intended Newtonian motions? Has the change in the number of launches near zero energy been proved elsewhere?
* **Shape geometry.** Does the [formal version of Conjecture 50](docs/FirstAlignment.md#review-boundary) match the original, especially at a binary collision?
* **Calculus of variations.** Does the [class of competing paths](docs/Euler.md#precise-statement) match the free-time question, and is there an earlier proof for arbitrary masses?
* **Numerical analysis.** Do the [trajectory and rounding estimates](docs/drafts/priced_seven.md) justify every assumption of the [Lean search theorem](docs/EncounterBudget.md)?

Please [open an issue](https://github.com/flyryan/three-body-lean/issues) with a reference, counterexample or correction. A specific mismatch between a theorem and the physics would be especially useful.
