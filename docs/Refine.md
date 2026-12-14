# Distinguishing two nearly identical launches

[The seven passes](Ribbon.md) · [Why two readings suffice](Secants.md) · [Lean proofs](AuditRefine.md) · [Run the test](../checks/README.md#improving-the-launch-estimate)

In this experiment the masses, starting positions and the directions of the initial velocities are known. We want to recover one number, the common multiplier of the starting velocities. The observations are the time and minimum distance of seven close passes, in order.

We used two multipliers that differ by about $`8.08\times10^{-28}`$.

```math
a=\frac{17}{29},\qquad b=\frac{17}{29}+2^{-90}.
```

A separate calculation generated the fourteen readings for each launch. We replaced **six readings in each set** with numbers of magnitude over 12,000. The inverse program received the readings and their error allowance. It had to find the multiplier without seeing the correct answer or the locations of the six mistakes.

**Two additional calculations distinguished the launches.** The first estimate fit both launches. Each correction reduced the numerical part of the guaranteed error by a factor of $`2^{21}`$, just over two million. The observations were unusually precise. The result would be different for measurements made with ordinary clocks.

| Calculations at an estimated launch | Upper bound on the error in each estimate, rounded up | Do the intervals overlap? |
|---|---:|---|
| None | $`8.68\times10^{-19}`$ | Yes |
| One | $`4.14\times10^{-25}`$ | Yes |
| Two | $`1.98\times10^{-31}`$ | No |

The final intervals have a gap greater than $`8\times10^{-28}`$. The calculation got the same answer using just the trusted time and distance of the first pass. Both launches asked for the same two reference trajectories, so the test needed four new integrations in total, including the two that supplied the observations. Each integration covered 478 steps.

## How to correct the estimate

Suppose the current estimate is $`p`$. Calculate what the readings would be for a launch at $`p`$, keeping it inside the allowed range from −2 to 2. There are two ways to get a prediction. We have a quick polynomial approximation, and we can integrate the actual equations to much higher precision at this one launch.

The difference between the two predictions estimates how far the polynomial is off near the current guess. Correct the original observations by that amount, then solve the polynomial problem again. The new guess gives a better place to repeat the comparison.

Why should this work? The [bound on changes in the error](Secants.md#why-an-error-interval-alone-cannot-prove-this) holds even for two launches arbitrarily close together. Write $`x=a/2`$, let $`P_i(x)`$ denote the polynomial, and write $`E_i(x)`$ for the true reading minus the polynomial. The error changes slowly.

```math
|E_i(x)-E_i(y)|\le10^{-14}|x-y|.
```

With $`y`$ equal to half the clipped guess, let $`f_i`$ be an observation and $`v_i`$ the new reference value. The [corrected reading](../ThreeBody/SpaceNewtonSecRefineBias.lean) is $`f_i-v_i+P_i(y)`$. If the observation is reliable to $`\rho`$, the reference to $`2^{-(d+51)}`$ and the initial estimate to $`D`$, this corrected reading differs from $`P_i(x)`$ by at most

```math
\rho+2^{-(d+51)}+10^{-14}D/2.
```

That last term gets smaller with the current error. The [interval calculation for each pair of readings](../ThreeBody/SpaceNewtonSecRefineTable.lean) and [the arithmetic of one update](../ThreeBody/SpaceNewtonSecRefineStep.lean) give the following bound on the estimated multiplier after $`n`$ accepted corrections.

```math
|\widehat a_n-a|\le 2^{-(60+21n)}+75{,}012{,}032\,\rho.
```

The right-hand term stays fixed. More computation cannot make this guarantee smaller than the contribution from uncertainty in the observations. We used $`\rho=2^{-168}`$ in the example.

## Missing observations and bad data

The labels tell us which entries are missing. An unknown set of retained entries can have arbitrary values. With $`m`$ retained and at most $`k`$ arbitrary mistakes, the same estimate holds whenever $`m\ge2k+2`$. For example, eight readings allow three mistakes, leaving six slots completely blank. The [sharpness proof](Secants.md#missing-readings-and-mistakes) shows why fewer retained entries can leave two exact solutions.

This follows by [voting over pairs](../ThreeBody/SpatialRibbonPartial.lean) at every stage. A reliable slot forms enough reliable pairs to bound its vote, and enough reliable slots remain to bound the final vote. The program uses the same rule without knowing which slots are reliable.

## What the proof assumes

* **Physical family.** The multiplier lies in $`[-2,2]`$. The starting positions, masses, gravity and velocity pattern are [the prescribed ones](Ribbon.md). At every guess the program varies the multiplier only.
* **Family verification.** The [two checks on the same 480 steps](../ThreeBody/SpatialRibbonExact.lean) must accept. They justify the approximation and the estimate on changes in its error for the entire family.
* **Finite reference checks.** Each new prediction must pass the [Newtonian trajectory test](../ThreeBody/SpatialRibbonReference.lean) at the requested multiplier and precision. The proof uses only the checks for the guesses it actually makes. It does not bound the cost of generating every future reference.
* **Observations.** All but the allowed number of mistakes must be within the declared absolute tolerance. [The benchmark theorem](../ThreeBody/SpatialRibbonReconstruct.lean) allows an accepted physical integration to provide these observations.

[The theorem for missing readings](../ThreeBody/SpatialRibbonCorrections.lean) covers every finite number of successful corrections under these assumptions. The large integrations ran in the Lean executable. The proof kernel checks the implications.

[RunRefine](../RunRefine.lean) checks each supplied reference trajectory from its polynomial file by default. Its optional `--cached` mode trusts the numerical contents of summaries after checking slot labels, queries and precision. The [reproduction script](../checks/series/ribbon_refine_check.py) regenerates the summaries before reuse and compares every estimate with separate exact arithmetic. Both launches passed with every retained count from 2 to 14, each at the maximum permitted number of mistakes.

The [broader reconstruction problem](Measurements.md#recovering-a-state-from-close-passes) allows the starting positions and other velocity components to be unknown. This one-parameter result leaves that problem open.
