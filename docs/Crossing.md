# Carrying a calculation through a collision

[All audited steps](AuditCrossing.md) · [Return to contact from raw positions and velocities](Impact.md) · [Reproduce the checks](../checks/README.md#crossing-a-collision)

At impact the physical clock briefly stops advancing relative to the solver’s clock. That makes an ordinary time reading a poor guide to the distance between the bodies. The position calculation has to check a time interval and a position error together.

## How the two tests differ

In the [six returns to contact](Impact.md#returning-to-contact), the only information about the starting state is in the physical positions and velocities. Each query starts from scratch. Its target is the known instant of collision.

Here we keep the solver’s internal coordinates. We can move the center of the series well away from the collision, turn the calculation around and use the new series for a sequence of times. The collision remains at time zero on the original physical clock. Each table records time on that same clock.

## What Lean proves

* [Preparation](../ThreeBody/SpaceReadTravel.lean#L40) takes the known state at contact and moves away from it. The final state has a certified error bound. In the three examples, taking one to 21 half steps in either direction [always starts the return trip with all the bodies apart](../ThreeBody/SpaceReadTravel.lean#L64).
* [The return trip](../ThreeBody/SpaceReadCross.lean#L30) generates fresh tables starting from that approximation. The proof [includes the initial error](../ThreeBody/SpaceSharedAlong.lean#L65) at the new center. The search compares the requested physical time to the clock readings and checks the positions. No step assumes a positive minimum speed for the clock.
* [Every successful query](../ThreeBody/SpaceReadShort.lean#L36) gives three positions within the chosen tolerance, including at [the exact collision time](../ThreeBody/SpaceReadShort.lean#L44). The theorem allows either direction of travel. A fixed calculation can run out of precision before it finds an answer.
* [The cost calculation](../ThreeBody/SpaceReadCross.lean#L51) counts the terms used on each leg. Moving away by two half steps requires two tables. Traveling back by four half steps requires five, including the final center. You can ask for many positions without generating new coefficients.

## Printing fewer digits

Raw fractions can grow very long. The [rounding proof](../ThreeBody/SpaceReadShort.lean#L26) divides the error allowance in half. One half pays for the trajectory calculation and the other for shortening the numbers. The distance bound applies to each body’s full three-dimensional position. The [same rule](../ThreeBody/SpaceReadShort.lean#L51) works for a fresh start from positions and velocities.

For the numerical test of this rule, each of six [ordinary starts](Impact.md) requests the contact positions to within $`10^{-26}`$. The shorter answers can be checked directly against the exact geometry. With the longer fractions the output was 512,383 bytes. With rounding it was 24,248 bytes, including the inputs, the time brackets and the answers. Both runs met the same tolerance. These tests check the fresh starts. They do not measure the speed of the longer return trip.

## Testing the round trip

We [ran the whole calculation](../checks/README.md#crossing-a-collision) for bodies 2 and 3. After two half steps away from contact we reversed the direction of the clock and took four half steps. The physical times at the two ends were approximately $`1.91\times10^{-24}`$ and $`-1.91\times10^{-24}`$.

We asked for positions at zero and at three times on each side. The [independent calculation](../checks/series/crossing.py) used a single series centered at contact. The largest position error it reported was below $`9.12\times10^{-38}`$, within the requested $`2\times10^{-24}`$. The program used 816 coefficient vectors for preparation and 1,990 for the return, including the final table. The arithmetic count of 557,749,615 covers the coefficient circuits. It excludes searching the tables and printing the answers.

This run restarts from a bounded approximation in the internal coordinates. For an experiment that restarts from ordinary positions and velocities, see [the six paths through contact](Passage.md).
