# How far does a prediction reach?

[Start here](../START-HERE.md) · [Check the results](../CHECKING.md#falls-and-close-passes) · [Guide to the full library](INDEX.md)

Being able to follow a motion, predicting one position, counting every encounter and deciding what eventually happens are four different tasks. Each needs its own guarantee.

## What does the model do when two bodies meet?

Imagine an arrow drawn from one labelled body to the other. At contact its length shrinks to zero. Require its direction to have the same limiting value on the two sides. Positions stay continuous, the energy on the ordinary stretches stays the same, and neither the center of mass nor the third body gets a sudden kick.

With these rules, positive masses and gravity and distinct starting positions, there is **one longest motion** in space. It runs in both directions of time. At a finite end all three bodies come together. The model stops there. A real collision involving deformation or merger needs other physics.

The proof changes both coordinates and clock. Near a pair collision the gap is approximately proportional to the two-thirds power of the physical time remaining. In a clock with a cubic time change the contact becomes smooth enough to continue. The proof also works back from physical positions, so different hidden coordinates cannot create a second motion.

[Physical rules](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFlight.lean#L26) · [Existence and uniqueness](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Spatial.lean#L35) · [Guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md)

## Can we know when to stop calculating?

If angular momentum is nonzero, triple collapse is impossible. The initial data give a bound on the transformed clock needed to reach any given finite date. For the time-12 [close-pass example](PASSES.md), one general bound exceeds 10⁴⁶⁷⁴. It allows a very small system and an extremely close pair at the same time, for the whole journey. That is a termination guarantee with little practical value for this example.

The successful seven-pass calculation uses tighter trajectory estimates. A separate **864-step** proposal for independent errors up to 2⁻¹⁶ in all 22 inputs still needs physical trajectory bounds. Its arithmetic alone cannot certify the enlarged range.

[Clock theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialHours.lean#L59) · [Worked estimate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Horizon.md) · [Conditional budget](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EncounterBudget.md#what-remains-outside-lean) · [Budget theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenPlan.lean#L66)

## Can you reconstruct a launch if a pass was missed?

For seven passes record the time and distance at each minimum. Erase both readings of the fifth pass. Twelve numbers remain. There are 91 ways to erase two of fourteen readings, including this one.

In a small input box all 91 choices determine at most one input for a **stored quadratic model** of the data. The proof bounds how much two inputs can differ if their remaining readings differ slightly. An arbitrary report may have no explanation. To transfer this result to the true Newtonian measurement map, bounds on its derivatives throughout the box are still needed.

[All 91 tests](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingProducts.lean#L47) · [Transfer theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingTransfer.lean#L52) · [Missing estimate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ReadingTable.md#what-the-physical-problem-still-needs)

## Can the size graph tell us how the system ends up?

Suppose the motion continues for all future time. With masses and gravity known, the long-term behavior of [the size graph](SIZE.md) distinguishes seven outcomes. The system could stay bounded, keep returning from larger and larger excursions, or separate in one of five ways. Even a bounded pair may keep colliding.

For example, a graph growing like time squared could come from three rapidly separating bodies or one escaping a pair. Subtract that first term. Smaller terms distinguish a bounded pair from a slowly separating pair and from three rapidly separating bodies. When one body separates from the other two faster than they separate from each other, the record gives its mass. A repeated mass can leave the label uncertain.

This is a statement about the long run. A finite stretch of apparent growth alone cannot establish which limit holds.

[Seven outcomes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FinalMotion.md#the-seven-outcomes) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [What discrete samples suffice](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeSamples.md)

## What can a computer decide about collision?

For one escaping family, a sideways speed of zero gives a collision before time 4. Even a speed of 2⁻¹⁰⁰⁰⁰ prevents one. Given an explicit fraction, checking the numerator settles this example.

Now supply a program that answers requests for closer approximations. It can report zero within every error requested so far and still be consistent with a tiny positive fraction. Timing the first positive answer to the halting of another program proves that **no algorithm always decides the question** for this type of input. The argument does not settle arbitrary exact rational input.

A separate example brings all three mutual distances between four and five millionths at time 0.666666666. The motion avoids triple collapse forever. A small computed diameter is poor evidence of an exact triple meeting.

[Input model](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Names.md) · [Obstruction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNamesHalting.lean#L23) · [Near-collapse example](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTripleLimitExample.lean#L55) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearCollapse.md)

## Does a pattern of lineups come from a repeating orbit?

Record the middle body at each lineup. For a finite list, erase neighboring identical labels in pairs.

```text
1 2 2 1 3 2  →  1 1 3 2  →  3 2
```

Every complete deletion sequence gives the same reduced list. One proof scans from left to right, cancelling against the last surviving label. This works even when the matching labels first meet across two blocks.

Existence of a physical periodic orbit with a prescribed record is a separate problem. The formal matching argument assumes suitable passages between states. The project describes proposed constructions and numerical tests, with further conditions to prove. A check of the cancellation rule alone says nothing about which paths gravity allows.

[Cancellation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Cancellation.lean#L163) · [Blocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PassageWords.lean#L67) · [Scope of the orbit argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PeriodicMotion.md#what-lean-proves) · [Checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#orbits-and-lineups)
