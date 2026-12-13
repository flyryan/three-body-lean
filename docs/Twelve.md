# Following three bodies all the way to time 12

[The exact test](../ThreeBody/SpaceNewtonTwelve.lean#L81) · [Lean proof](../ThreeBody/SpaceNewtonTwelve.lean#L84) · [All proof steps](AuditTwelve.md) · [Reproduce the run](../checks/README.md#following-the-orbit-to-time-12)

Three unequal masses start almost at rest. B and C pass close together, then A and C do. By time 12 the pairs have taken turns seven times. The closest pass brings B and C to within 0.00853 units of each other. At that point the acceleration changes so quickly that a small error can throw off every later prediction.

[Follow this trajectory through time 49](LongRun.md) to see how long the alternation lasts and how close the ninth pass gets.

**The Lean program checked 478 steps from the starting data to time 12.** It confirmed that the bodies stay apart throughout the calculation. At the final time each position is accurate to within $`6\times10^{-24}`$ and each velocity to within $`4\times10^{-23}`$ in the units of the example. Those limits apply to the full fractions returned by the program.

![All three pair distances. B and C pass below 0.6 four times, and A and C three times. The fifth pass is closest.](data/seven-passes.svg)

The curves show samples from the position polynomials. The numbers under the graph come from a [separate interval calculation](#how-we-checked-the-seven-passes). A graph alone can miss a close pass between samples.

## The exact problem and the answer

The gravity constant is 1. Use [these starting data](../ThreeBody/SevenVelocity.lean#L17). Time and distance are in model units.

| Body | Mass | Position | Velocity |
| --- | ---: | --- | --- |
| A | 3 | (1, 3, 0) | (0.000001, 0, 0.001) |
| B | 4 | (−2, −1, 0) | (−0.00000075, 0, −0.002) |
| C | 5 | (1, −1, 0) | (0, 0, 0.001) |

At time 12 the answers, **rounded here to nine decimal places**, are

| Body | Position | Velocity |
| --- | --- | --- |
| A | (3.024087474, 0.510230465, −0.012569391) | (0.309005638, −0.259412558, 0.001457853) |
| B | (−1.562948071, 0.405539981, 0.006038421) | (−1.456068797, 0.546777482, 0.006316894) |
| C | (−0.564094027, −0.630570264, 0.002710898) | (0.979451655, −0.281774451, −0.005928227) |

## What Lean proves

The [theorem](../ThreeBody/SpaceNewtonTwelve.lean#L84) fixes the masses, positions, velocities, target time and error limits. A proposed path is the only input to [the checker](../ThreeBody/SpaceNewtonTwelve.lean#L81). Whenever it accepts, all three distances are at least $`841/100000`$ at **every** time from 0 through 12, and the returned positions and velocities satisfy the stated error bounds. The norm measures the full three-dimensional error for each body.

Lean’s kernel checks this implication. To test the example we then **ran** the checker on a file of polynomials. This step relies on Lean’s execution of the program. The proof library does not contain a kernel evaluation of the whole 49 MB file. The [reproduction commands](../checks/README.md#following-the-orbit-to-time-12) regenerate it from the starting data.

### How one step earns its error bound

On each short stretch of time the program that [proposes the path](../checks/series/newton_witness.py) writes nine position polynomials. It also proposes three polynomials to approximate the inverse cubes of the distances between bodies. The accuracy of those guesses has to be checked.

1. **Check the join.** The next step starts with the position and velocity uncertainty of the previous one. [The test](../ThreeBody/SpaceNewtonPanel.lean#L52) includes any mismatch between the two polynomials at the join.
2. **Check the force.** For a pair separated by a vector $`u`$, write $`z=u\cdot u`$. The proposed inverse cube $`w`$ must stay positive. [The checker bounds](../ThreeBody/SpaceNewtonPairs.lean#L72) the polynomial $`1-z^3w^2`$ and compares the resulting force with the second derivative of the proposed positions. The estimates use all the coefficients. They cover the space between samples.
3. **Allow for the actual positions.** Gravity becomes more sensitive as the separation shrinks. [A force bound](../ThreeBody/SpaceNewtonForces.lean#L45) controls the change in acceleration throughout the proposed range of positions. [The proof](../ThreeBody/SpaceNewtonTube.lean#L78) rules out a first time the true path could escape that range.
4. **Carry the errors forward.** [Each accepted step](../ThreeBody/SpaceNewtonVerify.lean#L61) controls the entire stretch and supplies bounds for the next join. [The full check](../ThreeBody/SpaceNewtonProblem.lean#L53) covers all times through the last endpoint.

For speed, the program packs many signed coefficients into large integers and multiplies them. [Lean checks that unpacking gives exactly the polynomial product](../ThreeBody/SpaceNewtonMultiply.lean#L63). No floating-point rounding decision is used in the acceptance test.

## How we checked the seven passes

Define a pass as a local minimum of a pair’s distance below 0.6 at a time strictly between 0 and 12. A [separate Lean proof and test](Encounters.md) rule out any other such minimum. They also show that just one pair came close during each visit. The following check uses a different way of bounding the force errors.

A [second program](../checks/series/newton_disks.py) uses **only the position polynomials, their scales and the step lengths** to reconstruct the path. It ignores the proposed force polynomials, error margins and minimum distances. It starts at the exact positions and velocities, recomputes the accelerations, then checks all three pairs over every step. The following details describe numerical interval checks.

* [Force calculation.](../checks/series/newton_disks.py#L76) Scale a step to $`0\le s\le1`$. On a complex disk of radius $`R>1`$, the constant coefficient of each squared distance dominates the sum of the other absolute coefficients weighted by $`R^j`$. The squared distance stays in the open right half-plane. If the sum of the component bounds on a pair force is $`A`$, Cauchy’s estimate bounds the tail from order $`n`$ on the real step by $`A/(R^{n-1}(R-1))`$. Interval arithmetic encloses the earlier coefficients.
* [Error accumulation.](../checks/series/newton_disks.py#L143) The second calculation integrates an acceleration error twice. For a step of length $`h`$, let $`e_q,e_v`$ be the incoming errors including any mismatch at the start. In the scaled variable let $`U`$ bound the discrepancy in the equation and $`L`$ bound the sensitivity to position errors. The program chooses a radius $`\rho`$ with $`e_q+h e_v+(U+L\rho)/2<\rho`$. It reserves enough distance between bodies for this choice of radius to be valid.
* [Counting.](../checks/series/newton_disks.py#L255) For each pair, track the squared separation and half its time derivative, $`g=u\cdot v`$, where $`v`$ is relative velocity. To exclude a minimum one can prove that the pair is too far apart or that $`g`$ keeps one sign. To isolate a minimum, check a change from negative to positive and prove that $`g`$ is strictly increasing on the whole bracket. The calculation subdivides ambiguous intervals and stops with an error if it cannot resolve one.

There were seven entries below 0.6, seven exits and exactly one minimum between each entry and exit. No two visits overlapped. [All fourteen measurements](../checks/series/newton_disks.py#L413) fell inside the corresponding [polynomial predictions](Seven.md) for the original velocities and inside both sets of recorded bounds. The largest difference from a predicted center used less than 12.7% of its error allowance.

## What this leaves open

The position checker is useful when no pair collides. If the proposed lower bound on separation fails, it can reject a correct trajectory. A different [calculation through binary contact](Passage.md) handles examples with zero separation.

We know the cost of this successful run after carrying it out. A [general bound from the initial data alone](Plan.md) for a different series calculation is enormously larger. The 478 steps do not give an advance budget for arbitrary starting data. The [family with independently perturbed inputs](Seven.md#independent-changes-to-the-inputs) also needs a separate calculation.
