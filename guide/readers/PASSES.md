# What counts as a close pass?

[Start here](../START-HERE.md) · [Checks and evidence](../CHECKING.md#falls-and-close-passes) · [Escape](ESCAPE.md)

Start a stopwatch whenever any two bodies get closer than 0.6. Stop it when all three pairs are back at least 0.6 apart. The stopwatch counts *visits*. A pair could turn around twice during one visit and give two local minima. And having a minimum below 0.6 says little about whether the bodies touch.

## Seven visits or seven minima?

In one experiment, **both**. Start with the [3–4–5 positions and small initial velocities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenVelocity.lean#L19). Through time 12 the closest pair alternates between B–C and A–C on successive visits. The fifth visit is the deepest. Its gap is about 0.00853.

The checker encloses the motion, isolates the turning points and checks intervening times when **every** pair is outside the band. Those breaks turn the count of minima into a count of separate visits. Another check covers the whole family obtained by multiplying the three starting velocities by the same number from −2 to 2. The value zero is the [release from rest](ESCAPE.md).

**Evidence.** Lean proves what follows if the input files pass. The Lean program accepted the two 478-step files for the first experiment and the separate 480-step family calculation. These large numerical acceptances depend on running the program. Reproducing only the theorem checks the implication.

[Plot and data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md) · [Implication](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonEventResult.lean#L64) · [Velocity range](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ribbon.md#what-lean-checked) · [Reproduction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range)

## How can the gap tend to zero without a collision?

Use unit masses and gravity. Put B and C one unit apart at (−½, 0) and (½, 0). A starts at (300, 400) and moves radially outward at speed 1. Give B and C opposite vertical velocities −*k*/2 and *k*/2.

Inside |*k*| ≤ 0.01 there is a unique setting at which the pair's angular momentum tends to zero. It is about −0.000001804. At **the exact setting**, all three stay separate at every future time. Yet the gaps at late minima shrink like *D* divided by time to the fourth power, with *D* between 0.04 and 0.06. At roughly twice the elapsed time, expect about a sixteenth of the gap. There is no specified date by which that approximation must be good.

As A escapes at an angle, it still exerts a small torque. Its remaining influence makes the pair's angular momentum at each late pass small but nonzero. Squaring that quantity explains the fourth power. The proof also controls the earlier passes. A rounded velocity alone cannot establish this conclusion about all future times.

[Construction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearMisses.md) · [Unit-speed theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageExample.lean#L65) · [Bounds](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageBounds.lean#L53) · [What rounding changes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Collisions.md)

## Can you single out a pass thousands of revolutions ahead?

Set *k* to **−0.0000018031521 exactly** in the same experiment. Now the 19,640th pass is closest. Its gap is between 5.8 and 7.3 times 10⁻²⁹ in units of the initial separation. There is no collision. This works even when A's speed ranges from 1 to 1.0000000003.

A change of half a trillionth in either direction spans an interval containing exactly **22 collision settings** for each such speed. The proof bounds the final angular momentum and compares it with how much remains to change at each numbered pass. That separates the neighboring passes without computing the whole trajectory point by point. It makes no prediction for uncertain launches outside the certified intervals.

[Reading guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md) · [Kernel result](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveSevenResults.lean#L25) · [Checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md#check-or-challenge-the-result)

## Could watching for longer make a rare event look common?

Draw *k* uniformly from [−0.01, 0.01], still at speed 1. Each launch counts once if B and C ever come closer than the target. As the target tends to zero, making it 64 times smaller gives about a **quarter** as many successful launches. Among those successes, seeing the same fraction takes about **twice** as long.

The collision settings get closer together with the pass number. A small error in a velocity translates into a gap roughly proportional to the square of that error. Counting how the successful velocity intervals merge gives the first law. The period of the limiting pair converts the number of passes into a waiting time for the second. These are limits for a specified sampling rule.

[Probability](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Chance.md) · [Scale law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTubeRatio.lean#L23) · [Waiting time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md) · [Both clocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWaitResults.lean#L37)

## When must the same two bodies collide again and again?

Assume A recedes from both other bodies at least linearly in time and B and C remain a bounded distance apart. Use the project's continuation through binary collisions. At an ordinary snapshot B and C must have no sideways motion relative to each other. In addition, either the whole relative motion lies on their line, or they have equal masses and A's relative position and velocity lie in the perpendicular bisecting plane. Under the escape assumption these conditions are also sufficient for arbitrarily late collisions.

For example, put A 24 units above a stationary unit pair and launch it upward at speed one, with unit masses and gravity. A tiny sideways velocity along the pair breaks the symmetry. The same sideways speed perpendicular to the pair preserves it. The proof tests successively smaller contributions to the torque. If any survives, sufficiently late passes miss. The test by itself cannot establish escape for an arbitrary launch.

[Worked examples](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recurrence.md) · [Launch criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) · [Proof and Lévy’s question](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRange.md)
