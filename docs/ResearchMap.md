# How close are we to a general solution?

[Project](../README.md) · [Timeline](Timeline.md) · [Formal checks](Verification.md) · [Literature](References.md)

Suppose you know the masses, positions and velocities of three stars. You can ask where they will be in twelve years. You can also ask whether all three will *ever* fall into the same point. A calculation that answers the first question can leave the second wide open.

**The project can follow difficult examples for a specified length of time.** It also gives exact answers for some special kinds of motion. The main gaps are deciding which starting conditions lead to total collapse and knowing how much computation will guarantee an accurate prediction for an unfamiliar system.

Throughout, each body is a point and gravity follows Newton’s law. Real stars have size and internal structure. The equations in this model give no rule for what comes out of a total collision.

## What already existed

Away from collisions, Newton's differential equations determine a unique local motion. A collision of just two bodies can be handled by a change of coordinates and a different clock. In 1912, [Karl Sundman](https://projecteuclid.org/journals/acta-mathematica/volume-36/issue-none/M%C3%A9moire-sur-le-probl%C3%A8me-des-trois-corps/10.1007/BF02422379.pdf) gave a convergent series solution for the case of nonzero total angular momentum. That condition rules out total collapse. [Moeckel and Montgomery](https://arxiv.org/abs/1202.0972) explain how to treat all three binary collision singularities in the plane. [Majorant series for the N-body problem](https://arxiv.org/abs/2103.12839) discusses explicit convergence bounds and time changes.

These results leave plenty to do. A convergent series can take an impractical number of terms. An accurate simulation can miss an event between two samples. Predicting positions before a collision is a different task from deciding whether the collision will occur.

## What to trust here

**Lean** means the linked statement has been checked against its definitions. **Written argument** means the project has a proposed derivation for mathematical review. **Computation** means an example has a numerical or exact-arithmetic check in the research materials. Some questions have more than one kind of evidence. Only the linked Lean declarations carry a formal guarantee here. The early experimental software and full working papers are outside this proof library.

## 1. Which paths are forced by an endpoint?

**Lean.** In the action problem, a fast path pays a high kinetic cost. A path that brings bodies close pays a high potential cost. To compare two paths, add these costs over the trip. For certain straight-line expansions out of collision the lowest possible cost is attained on the line. With equal outer masses the dividing value is a middle mass of $55/4$ times either one. The [Euler proof](Euler.md) handles arbitrary positive masses, includes equality, and allows the competitors to move in space and vary their travel time. The threshold itself has a [published precedent](References.md).

**Lean.** Start with equal masses and zero energy at triple collision. Follow a triangle that changes shape. It must reach a first alignment. [Every possible lineup is reached](Existence.md), even when two bodies coincide at contact. Each fixes the earlier shape history. In fact every intermediate shape other than the equilateral starting shape determines both a unique history and a unique time fraction. The [first-alignment proof](FirstAlignment.md) explains what is fixed and which symmetries are ignored. A [continuous, reversible map of the disk](FirstAlignment.md#how-the-paths-fit-together) describes how the entire family changes if we move the target lineup.

**Written argument for unequal masses.** For three equal masses, every point on the rim can be the first lineup. The corresponding draft for unequal masses predicts two possibilities. Either the whole rim remains accessible or a continuous stretch of it becomes inaccessible to a changing triangle. In that second case, one exceptional path would approach a straight line forever without reaching it in finite time. This extension still needs a separate proof check. The [question of dropping a triangle from rest](References.md#a-distinct-initial-condition) has different starting conditions.

## 2. Can we work backward from triple collapse?

Imagine running a film of three bodies flying apart backward. They start as a triangle and meet at one point. If they never line up before they meet, that is a **direct collapse**. The triangle can expand first and then shrink. If two of the bodies meet earlier, the collapse falls outside this definition.

**Lean.** Fix the three masses, the starting triangle and the motion of the center of mass. [Exactly one set of velocities](DirectCollapse.md) produces a direct collapse for each positive duration. Those velocities depend continuously on the starting triangle and the duration. There is also exactly one launch and collision time if we specify either nonnegative energy or nonnegative inward dilation. Dilation measures how fast the system’s mass-weighted squared size is shrinking. Specifying both energy and dilation allows at most one launch at **any** signs, including when the triangle initially grows.

**Lean.** For every starting triangle, each energy in some interval immediately below zero admits [at least two distinct direct launches](DirectCollapse.md#why-the-answer-changes-at-zero-energy). They take different amounts of time. The result gives no numerical endpoints for that interval and leaves open whether more than two launches can occur.

**Computation.** The distinction matters at negative energy. In an example with masses 17, 26 and 41 and $G=1/378$, place the bodies at $(0,0)$, $(1,0)$ and $(3/5,7/10)$. At centered energy $-35/8$ the project found two launches that lead to triple collision. One shrinks immediately and arrives around $1.106$. The other expands first and arrives around $6.152$. Other velocities can lead to permanent escape. These observations are specific to the prescribed input and the velocity certificates in the working materials.

**Lean, with earlier lineups allowed.** Nonzero angular momentum rules out triple collision. At nonnegative energy the system must also [shrink fast enough](StartingData.md#tests-on-the-initial-state). For an equilateral start there is a complete test. In a [worked example](StartingData.md#a-collision-at-exactly-one-sixth-of-a-time-unit) the bodies meet at exactly one sixth of a time unit. Arbitrarily small changes can preserve zero angular momentum and initial shrinkage while preventing triple collision.

**Calculation and partial Lean proof.** A [scalene example](StartingData.md#why-the-printed-digits-matter) at positive energy has three reported launches. One reaches collision directly and the others pass through a lineup first. Lean proves the direct count and rules out the printed six-decimal approximations as exact inputs. The two additional launches and the full count of three still need independent verification.

**Written arguments for review.** Once earlier alignments and binary encounters are allowed, the direct-collapse uniqueness question changes. The project studies the count of possible launches, including a proposed finite count at zero energy, families of nearly flat triangles with many launches, and bounds on how many alignments can occur before the final approach. It also studies which zero-spin motions avoid future alignment and how to prescribe the velocities of escaping bodies at infinity.

**Written arguments for starts on a line.** Fix the energy at zero or above. The draft counts separately the launches that stay on the original line and those that leave it. It predicts finitely many of the first kind, with exactly one avoiding all two-body collisions. For some orderings it predicts infinitely many of the second kind, even when a plane through the line is fixed. In those orderings, small deviations from a line are predicted to make the count finite, with logarithmic growth as the triangle flattens. This concerns collapse after any number of alignments. The direct-collapse theorem starts from a triangle and excludes previous alignments.

## 3. Can we predict through a collision?

**Computation.** In the spatial example two bodies meet at exactly $t=1/4096$. A separate construction supplies the exact collision time as a check. The solver starts with ordinary incoming data. It gives intervals enclosing the positions before the collision, at the collision and on the outgoing branch selected by binary regularization. An ordinary velocity for the colliding pair at the instant of contact is not part of that claim.

**Written argument and computation.** A newer construction uses one polynomial system for all three possible pairs and a clock that slows physical time near a collision. It is intended to represent the orbit up to its first triple collapse, even with zero angular momentum. The duration in the new variable can be infinite while only finite time passes on the physical clock. To turn that representation into a useful prediction we need to bound how much transformed time and how much precision a particular request requires. A proof for the transformed equations alone cannot answer that.

**Computation.** For two equal-mass collapse tests the solver enclosed the exact answers $1/3$ and $\pi/4$. The second run had a promised upper time. Tests with a changing unequal-mass triangle use separate series calculations to check the remaining time. Passing through an isolated two-body event and choosing what happens after three bodies coincide are physically distinct questions.

## 4. What happens after repeated close encounters?

**Computation.** Consider the following spatial input with $G=1$.

| Body | Mass | Position | Velocity |
| --- | ---: | --- | --- |
| A | 3 | $(1,3,0)$ | $(10^{-6},0,10^{-3})$ |
| B | 4 | $(-2,-1,0)$ | $(-7.5\times10^{-7},0,-2\times10^{-3})$ |
| C | 5 | $(1,-1,0)$ | $(0,0,10^{-3})$ |

Find every local minimum of a pair's separation strictly below $0.6$ at times strictly between 0 and 12. Two recorded interval runs, using different step sizes and polynomial degrees, give these seven events. The values below are rounded for reading.

| Time | Pair | Closest separation |
| ---: | :---: | ---: |
| 1.879348 | B–C | 0.009705 |
| 3.024215 | A–C | 0.571449 |
| 3.800511 | B–C | 0.061151 |
| 6.897699 | A–C | 0.103244 |
| 8.759772 | B–C | 0.008528 |
| 9.962827 | A–C | 0.461677 |
| 11.611852 | B–C | 0.165602 |

**Why passing between samples matters.** A close pass can last less time than one step of the calculation. The solver puts bounds on the separation throughout each step. This lets it check whether the bodies came close and moved apart again between the two ends of that step. Two runs used 72 and 144 steps. Both found the seven events above.

**Can we reuse that work?** Keep the masses and starting positions in the table. Multiply all three starting velocities by the same number from $-2$ to $2$. At zero the bodies start from rest. At $-1$ they start in the opposite directions. At $1$ we recover the example above.

A separate calculation for this entire family reports seven passes in the same order, with the same pairs of bodies. It gives one formula for the time and one for the distance of each pass. Evaluating all fourteen polynomials takes 168 multiplications and 168 additions, plus scaling and the calculation of error bounds.

**What Lean checks.** The [seven-pass note](Seven.md) gives the exact numbers in the proof. At the original input each formula interval lies inside the corresponding intervals from both runs. Over the entire input range, the table preserves the time order and identifies the fifth pass as closest. The [counting theorem](Seven.md#what-would-prove-that-no-encounter-was-missed) also lists the conditions that would certify that no event was missed. The proof checker has yet to verify those conditions for the actual integration.

**How far can the inputs change?** A separate draft varies [all 22 numbers independently](Seven.md#independent-changes-to-the-inputs), each by at most $2^{-16}$ from the original. Lean rules out triple collision throughout the range. The draft proposes that a solver can find exactly seven qualifying passes with 864 steps in a different time coordinate, choosing the work per step from the requested precision.

**Lean and exact arithmetic.** Given certified intervals, the [conditional work proof](EncounterBudget.md) covers ambiguous signs in a search for the minimum. At 40 bits of requested accuracy the proposed 864 steps require 828,364,320 coefficient products and at most 1,194 state evaluations. An [independent check of the supplied coefficients](Seven.md#reproducing-the-coefficient-checks) confirms that the reported bounds imply a gap of more than three quarters of a time unit between successive encounters across the 22 input intervals.

**Longer calculations.** Following the signs of changes in the trajectory helps limit the growth of error estimates. The numerical study reports 13 qualifying passes in 24 units of time and 27 in 49 units. At the ninth pass the distance drops below 0.000415. These longer integrations have no Lean proof here.

**What remains open?** The numerical guarantee for that range still needs verification. An unfamiliar system can have a different number of close passes, including two in the same step. Knowing only the closest separation does not tell us how much work will find them all.

## 5. How much can one measurement reveal?

**Lean.** Fix the initial triangle, masses and center motion. When we know the bodies will collapse without lining up earlier, [two exact derivatives of squared size](Measurements.md) identify at most one initial velocity triple and time. A single derivative can suffice under additional conditions.

**Conditional Lean result.** A second approach uses fourteen measurements, one time and one distance per pass. Given derivative bounds for all 91 ways to select twelve, [two measurements can be missing or one can be wrong](Measurements.md#recovering-a-state-from-close-passes). The exact arithmetic check covers the stored numbers. The proof that those numbers describe the actual nearby motions is separate.

**Written arguments and exact arithmetic.** The scalar observable is the moment of inertia about the center of mass, a mass-weighted measure of the system's spread. Its rate of change tells us whether the triangle is getting larger or smaller. Higher derivatives can carry information about shape and velocity.

The July calculation tested whether a short list of derivatives serves as a system of local coordinates when certain conserved quantities are fixed. Exact nonzero determinants certify rank at example points. In those regular cases the inverse-function argument distinguishes sufficiently nearby states once the relevant symmetries are removed. The early spatial test used derivatives through order six, and the planar one through order four.

Further work examined unknown masses, ambiguous symmetric configurations, sensitivity to noisy observations, and reconstruction when a generic binary collision is visible in the exact record. Recovering a state locally, identifying a state globally and predicting from that state are three separate problems. The figure-eight simulation at the start of the experiment tested numerical accuracy on a [known orbit](https://arxiv.org/abs/math/0011268).

## 6. Which questions might require more information?

**Written arguments for review.** If input is a program that will give you as many digits as you request, an exact yes-or-no decision may be harder than computing an approximation. Imagine checking whether a number is exactly zero. Every finite string of zeros you see could be followed by a nonzero digit. To turn this observation into a theorem about gravity one must construct actual initial conditions whose outcomes encode that distinction.

A draft compares two outputs. The first is the entire path of the three bodies. The second is a single number that adds up the system’s squared size over time. Could computing that one number to any requested accuracy require as much information as computing the path? For this comparison only, positions are measured from the center of mass and recorded as zero from the instant of total collision onward. The zeros mark the end of the solution.

The project studies three separate requests. Does a collapse ever occur? Does it occur before a deadline? Can positions be computed at a requested time that might equal the final instant? The latest drafts propose different computational limits for those requests, especially at negative energy. Their lower-bound arguments need specialist scrutiny. Claims about an unlimited stream of input digits do not by themselves establish an impossibility for a finite list of exact rational inputs.

## What would count as a general solution here?

1. **Decide what is known at the start.** An exact fraction, a stream of increasingly accurate digits and a laboratory measurement give different information.
2. **Guarantee the accuracy of a prediction.** Follow the bodies through isolated two-body collisions and bound the work needed to reach the requested time and accuracy.
3. **Decide whether all three will meet.** Account for starts that expand before collapsing, line up repeatedly or pass through earlier two-body collisions.
4. **Specify what happens after total collapse, if required.** That takes an additional physical law.

The most useful review now would connect the formal statements to the intended mechanics and test the remaining written claims against the literature. A single missing hypothesis can change the scope of a result.
