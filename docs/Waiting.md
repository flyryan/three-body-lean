# How long until the first close pass?

[Initial conditions](Collisions.md#an-example-with-exact-starting-data) · [Physical event](../ThreeBody/SpatialWaitBefore.lean#L21) · [Both limits](../ThreeBody/SpatialWaitRecord.lean#L28) · [Proof index](AuditWaiting.md)

**Among the launches that ever get within a tiny distance, how many would you see if you stopped the calculation early?** The answer follows a precise curve. If you make the target distance 64 times smaller, the time needed to see the same fraction roughly doubles.

The experiment and the sampling rule matter. Start the three equal masses as in [the collision sequence](Collisions.md). Draw the sideways velocity of C relative to B uniformly between −0.01 and 0.01. Hold A’s speed fixed at any $`p\ge1`$ or hold the total energy fixed at any $`E\ge-2/3`$. The radius $`R`$ is measured in units of the initial separation of B and C.

## Two probabilities

1. Out of **all launches**, how many ever come within $`R`$? The [cube root law](Chance.md) says a target 64 times smaller gives roughly a quarter as many successes.
2. Out of **those successes**, what fraction has already happened by a given time? This is the question below. A success means the distance is strictly below $`R`$ at some finite time. We count each launch once.

## A clock set by one orbit

At the [limiting velocity](Collisions.md#the-collision-sequence) $`k_{\ast}`$, the bodies never collide. The time between successive local minima of the B–C distance approaches $`P`$. At those passes, the distance times the fourth power of the time approaches $`D`$. Both numbers are positive.

[Lean uses that same orbit](../ThreeBody/SpatialWaitRecord.lean#L28) to set a time scale $`T_R`$ and a pass count scale $`N_R`$.

```math
\begin{gathered}
T_R=\left(\frac{P^2D}{R}\right)^{1/6},\\[5pt]
N_R=\left(\frac{D}{P^4R}\right)^{1/6},\qquad T_R=P N_R.
\end{gathered}
```

For each fixed $`z>0`$, take the fraction of successful launches that get closer than $`R`$ **before physical time** $`zT_R`$. As $`R`$ tends to zero that fraction approaches

```math
F(z)=
\begin{cases}
2z/3 & 0 < z\le1,\\ 1-1/(3z^2) & z>1.
\end{cases}
```

[The same function](../ThreeBody/SpatialWaitLaw.lean#L19) applies to the fraction that have a gap below the target in the first $`\lfloor zN_R\rfloor`$ passes. Pass zero counts as the first one.

| Stopping time | Fraction already seen in the limit | Fraction still to come |
| --- | --- | --- |
| $`0.75\,T_R`$ | 1/2 | 1/2 |
| $`T_R`$ | 2/3 | 1/3 |
| $`2T_R`$ | 11/12 | 1/12 |
| $`10T_R`$ | 299/300 | 1/300 |

[Lean checks these fractions](../ThreeBody/SpatialWaitResults.lean#L37). Removing every collision velocity and the limiting velocity changes [neither fraction](../ThreeBody/SpatialWaitRecord.lean#L22). A simulation can miss some successes even if every integration step is correct.

These limits give no error bars at a chosen finite distance. They do not give a deadline that works for every launch. The selection of successful launches also changes with $`R`$. The factor of two compares two populations. It does not predict a doubling of the wait for an individual orbit.

For a single launch, [the first and last visits within a fraction of its eventual closest-pass distance](Windows.md) answer a different question. The threshold there depends on the velocity chosen.

## What if the draw is biased?

With a positive local density near the limiting velocity, [one quarter of late successes are still waiting after doubling the deadline](Sampling.md#what-survives-even-when-the-test-fails), even when the full curve changes. The proof also gives [an exact test](Sampling.md#an-exact-test-for-less-regular-sampling) for when this entire waiting-time law survives.

## Why the curve bends

A success on a particular pass selects a short interval of starting velocities around the [collision velocity](Spacing.md) for that pass. Early intervals are separate. [Each extra pass adds roughly the same length](../ThreeBody/SpatialWaitEarly.lean#L18). By the time neighboring intervals begin to overlap, about two thirds of the successes have already appeared.

Later intervals overlap heavily. The [length still uncovered](../ThreeBody/SpatialWaitTail.lean#L46) is controlled by the space between the next collision velocity and the limiting one. That space shrinks like the inverse square of the pass number. Doubling a late deadline leaves a quarter as many successes still to come.

## Turning pass numbers into physical time

The clocks of different launches can drift. A trajectory can also cross the target before its next closest pass. The proof handles both effects.

* [Compare the times](../ThreeBody/SpatialWaitCompare.lean#L66) at which nearby launches reach the same numbered pass. [Control the timing error](../ThreeBody/SpatialWaitSynchronize.lean#L58) for launches capable of reaching the target on that pass.
* [A visit below the threshold](../ThreeBody/SpatialWaitWitness.lean#L48) guarantees a qualifying minimum by at most ten time units after that visit. The minimum might already have happened. [Upper and lower bounds](../ThreeBody/SpatialWaitTransfer.lean#L20) transfer the fraction from pass counts to actual time.
* [Check measurability](../ThreeBody/SpatialWaitBefore.lean#L61) of the event with a strict physical deadline, including launches that collide.
* [Cancel the velocity sensitivity](../ThreeBody/SpatialWaitCalibration.lean#L22) using $`Qc^2=D/P^4`$. The timing formula needs just the period and the late gap coefficient of the limiting orbit.

For a [specific distance and launch interval](Boxes.md), the proof gives finite bounds including the dates of **all closest passes**. That question differs from the time to the first visit.

## Check the proof

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialWaitResults
lake env leanchecker --fresh ThreeBody.SpatialWaitResults
```

The last module gives the [fixed-speed](../ThreeBody/SpatialWaitResults.lean#L31) and [fixed-energy](../ThreeBody/SpatialWaitResults.lean#L34) versions and the [halfway point in physical time](../ThreeBody/SpatialWaitResults.lean#L43).
