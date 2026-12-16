# Four questions in the three-body literature

[All results](../README.md#all-findings) · [What remains open](ResearchMap.md) · [References](References.md) · [Reproduce the proofs](Verification.md)

These four questions have a specific place in a published paper or preprint. Each link below pairs the original wording with a theorem checked in Lean. The most useful independent review would check whether the definitions agree and identify any earlier solution.

## 1. Does the first lineup determine the shape history?

[Hsiang and Straume, Conjecture 50, p. 71](https://arxiv.org/pdf/math-ph/0608060#page=71) · [Explanation](FirstAlignment.md) · [Lean statement](../ThreeBody/Conjecture50.lean)

Start three equal masses moving apart from a single point at zero energy. Keep their labels and watch the shape of the triangle, ignoring its size and orientation in space. Consider paths on which the shape changes. What if the only picture we have is the instant when the bodies first line up?

**Every lineup has one earlier shape history** once we choose a side of the shape sphere. Different histories cannot meet before that first lineup. The result includes the limit in which two bodies meet just as the third lines up with them.

The original paper measures distance along the shape curve. [The formal history](../ThreeBody/History.lean) uses the fraction of physical time elapsed before first alignment. The [review boundary](FirstAlignment.md#review-boundary) explains the choice of hemisphere, the initial equilateral limit, and what is assumed at a collision. The [existence proof](Existence.md) constructs an actual motion for every target.

## 2. If a triangle stays nearly symmetric forever, does it have to be exactly symmetric?

[Moeckel and Montgomery, Question 3, p. 17](https://arxiv.org/pdf/1412.2263#page=17) · [Explanation](AlmostSymmetric.md) · [Lean statement](../ThreeBody/EscapeExample.lean#L45)

**No, if escape is allowed.** Choose any positive tolerance. Three equal masses can stay that close to a fixed isosceles circle in shape space for all past and future time, yet have three different side lengths at the starting instant. Angular momentum is zero and the energy can be any prescribed negative number.

The example has a close pair and a third body that passes by. The proof controls the flyby as well as the distant tails of the motion. [A whole family](../ThreeBody/EscapeFamily.lean) has this property. Requiring the three bodies to remain in a bounded region would change the question. That case stays open here.

## 3. Which body ends up in the middle after a release from rest?

[Link, Osburg, Scholz and Quaschner, Theorem 1.2 and Section 5.2](https://arxiv.org/pdf/2611.41774#page=20) · [Explanation](FirstMiddle.md) · [Lean statement](../ThreeBody/LongestSide.lean#L61)

Let go of a triangle with three different side lengths. For equal masses the [authors proved](https://arxiv.org/pdf/2611.41774#page=3) that the order of the sides persists through the first lineup. The body opposite the longest initial side lands in the middle.

**Every unequal mass triple admits counterexamples** in Newtonian gravity. The first lineup occurs with all three bodies distinct, and the prediction fails for [an open set of starting triangles](../ThreeBody/Nudge.lean#L62). This rules out the universal extension to unequal masses. The paper also studies other force laws.

## 4. When does a straight-line expansion have the least action?

[Moeckel, Montgomery and Sánchez Morgado, p. 2](https://arxiv.org/pdf/1705.00723#page=2) · [Explanation](Euler.md) · [Lean statement](../ThreeBody/Clock.lean)

An Euler expansion keeps three bodies on a line with a fixed ratio of gaps. Other paths can bend away from the line or take a different amount of time. The comparison weighs both movement and gravitational potential.

**The criterion is $`8L\le 9U`$**, including equality, with the two coefficients [defined by the masses and gaps](Euler.md#precise-statement). It applies to any ordered triple of positive masses in dimension two or higher and any nonnegative energy parameter. If the inequality fails, the [competing path](../ThreeBody/Necessity.lean) has lower action even at the original duration.

For two unit outer masses the middle-mass threshold $`55/4`$ was already known in the isosceles problem at zero energy. [Moeckel’s Theorem 3](https://par.nsf.gov/servlets/purl/10142537#page=21) includes the equality case. The questions for review concern arbitrary outer masses, unrestricted competitors and the full energy range. The [literature notes](References.md#the-earlier-threshold-in-the-isosceles-problem) also describe a symmetry argument for equal outer masses.

## A suggestion in Lévy’s thesis

[Jacques Lévy, `18, p. 44, footnote 1](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=49) suggested that certain symmetric motions might account for all cases of infinitely many collisions in his escape discussion. [The launch test](Recurrence.md) proves the equivalence when one body escapes at least linearly and the remaining pair stays bounded. [The historical comparison](LongRange.md#what-lévy-suggested) explains the hypotheses and why the two exceptional directions matter.

## A separate verification question

[Burrau’s Pythagorean triangle](Burrau.md) poses a different kind of question. [Szebehely and Peters](https://adsabs.harvard.edu/pdf/1967AJ.....72..876S#page=1) computed the outcome in 1967. The [verification challenge](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof) asks for a proof from the exact initial data that the lightest body escapes, the heavier pair stays bound and no collision ever occurs.

The [planar theorem](../BurrauKernel.lean#L163) gives all three conclusions. [Lean’s kernel verifies the finite calculation](Kernel.md) and the proof for the infinite future. There is also a [short integer program](../checks/burrau/README.md) with a written proof of its error bounds. Several [other submissions](References.md#burraus-pythagorean-triangle) claim the same physical outcome. We make no priority claim.

The [36–77–85 triangle](RightTriangle.md) provides a second check of the method. Both [sufficient tests for arbitrary masses](Escape.md) apply there. The [comparison with Lemma 6](Escape.md#comparison-with-lemma-6) spells out the additional hypothesis behind collision avoidance.

There is also a [general recognition theorem](Detection.md). For an escaping body whose distance grows at least linearly and a pair whose separation stays between positive bounds, [six comparisons](../ThreeBody/SpaceFlyoutSix.lean#L23) will eventually succeed at every observation. The proof gives no deadline from arbitrary starting data. The [executable search](Detector.md) chooses the observations and increases the numerical precision. Success implies [velocity and energy estimates](PairEnergy.md) for the same orbit.

## Related results

[The seven types of final motion](FinalMotion.md) are classical. [The Lean equivalence](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) relates a test using the moment of inertia alone to an independent classification by all three mutual distances. [One integer per unit of time](SizeSamples.md) suffices for the same classification. [The energy and periodic separation result](EnergyRecord.md) uses more precise observations.

A [finite comparison at one ordinary time](FiniteRecord.md) determines whether the size records agree everywhere. It also covers solutions with a finite lifetime. In [two right triangles](Weigh.md#three-tests) the finite list identifies all three masses when their sum and gravity are known.

[One finite order](AllOrders.md) now works at any shared instant, even a binary collision. What is the smallest such order? Does allowing ordinary observations in addition to collisions increase it?

If we know the masses and gravity and record each pair’s distance separately, [five derivatives and the initial lengths](SideRecord.md) determine all three graphs. In space four can fail.

[The planar bound is three](SameMotion.md#why-the-plane-is-different). In space, even the distances and their first two derivatives leave at most two possibilities up to a single fixed change of frame.

When the masses and gravity are known, [order 20 determines the orbit](Twenty.md) at any binary collision. A [simple mass test](Twenty.md#a-test-using-just-the-masses) often gives 16, and [knowing the energy](AnyContact.md) always does. Can we tell exactly which mass triples need more than 16? How accurately can we estimate the coefficients from noisy observations? Near the [unknown-mass cutoff](SharpOrders.md#check-the-proofs), how does the required precision depend on the mass ratios?

**How far do we need to read for particular masses?** [The calculator](MassTest.md) accepts exact rational inputs. A separate formula applies to arbitrary positive real masses. The four possible answers are 16, 18, 19 and 20.

**Does the motion look the same backward from the collision?** [Three coefficients decide](Reversal.md). If any of the three is nonzero, order 19 suffices for identification with the masses and gravity known. With unknown masses, [two coefficients cannot always decide](ThreeNumbers.md#why-two-can-fail), even if you choose the second after the first answer.

With unknown masses and the two conserved quantities given, [order 16 can leave two orbits](TwoOrbits.md). [Order 17 separates a tie exactly when the squared cosine is changing](AngleTest.md). [Two examples with equal energy and angular momentum](LongMatch.md) require order 24. Without those extra measurements, [even opposite signs of energy can give the same graph through order 25](HiddenEnergy.md).

With only the size graph at a binary collision, [order 16 leaves at most 120 orbits](FiniteOrbits.md) and order 15 can leave a continuum. [Five can agree through order 17 and three through order 19](MoreOrbits.md). What is the largest possible count at each order? Does some finite order always identify a single orbit when the masses are unknown? How accurate must [one additional reading](FiniteOrbits.md#one-more-size-reading) be to recover the entire graph?

At order 15, [try both signs of one square root](FreeDirection.md#how-to-check-a-record). This tells you whether the next coefficient can vary over a whole interval. If neither sign passes, at most 240 orbits match.

If the masses are unknown, [nine questions always give a finite list](NineNumbers.md). Eight can fail even if we choose each order as we go. If we know the masses and gravity and every candidate has a binary collision, [the minimum drops to six](SixNumbers.md). One more ordinary size measurement near impact identifies the motion if the error is small enough. After those six readings, [a seventh coefficient can leave a tie](ThreeNumbers.md#why-the-last-measurement-matters).

With just the energy or the angular momentum supplied, [three alternatives can survive through order 17](ThreeChoices.md#three-orbits-fit-the-same-collision-record). Can four? Given a finite list of possible motions and an instrument error bound, [two dates suffice for all decisions on short intervals](ThreeChoices.md). How can we compute a safe interval length?

When the masses are unknown, [the size graph near two contacts](ImpactRecord.md#what-the-general-theorem-requires) can identify them without a known total. The two outside masses must differ and at least one of the two slopes must be nonzero.

When a bounded pair collide arbitrarily late and the third body escapes at least linearly, [a single size graph](OneGraph.md) identifies the whole motion. A comparison with any earlier theorem allowing unknown masses and gravity would be helpful.

[One collision of unequal partners](AxialContact.md) can already suffice. For eight specific measurements, a [sharp cutoff](AxialThreshold.md) tells us when the mass ratio gives a guarantee for every split, under the stated direction, energy sign and slope conditions. Can a different set of measurements work for more systems?

For a finite catalogue, [one measurement suffices](OrbitTest.md#how-to-tell-a-finite-list-apart) to separate the different size histories with a positive tolerance. Can we bound that tolerance in terms of the starting data?

The [direct-collapse theorem](DirectCollapse.md) asks a different inverse question. For a given starting triangle, masses, center-of-mass velocity and positive meeting time, exactly one set of velocities gives a triple collision with no earlier alignment. The [energy count](NegativeEnergy.md) explains how the answer changes if energy is specified instead of time.

The [spatial solution](Spatial.md) and [convergent series](Series.md) build on classical work on regularization and prediction. The [seven-visit calculation](Ribbon.md) tests the error estimates on a family of trajectories. These results address different parts of the [general problem](ResearchMap.md).
