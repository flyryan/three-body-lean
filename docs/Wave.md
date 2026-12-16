# Calculating the sideways velocity without following the orbit

[The launch](Tuning.md#what-is-unique) · [Lean theorem](../ThreeBody/SpaceFlyoutWaveRun.lean#L43) · [Proof index](AuditWave.md) · [Independent checks](../checks/shooting/README.md)

**How can a calculation at the start account for infinitely many close passes?** The escaping body pulls a little harder on one member of the pair than on the other. Much of that effect cancels as the pair swings around. The calculation adds corrections to the pair’s angular momentum until the remaining change is small enough to bound over the whole future.

Set all masses and the gravitational constant to one. Start A at (300, 400), moving outward at speed $`p`$ along the ray from the origin. B and C start at (−½, 0) and (½, 0) with velocities (0, −k/2) and (0, k/2). We want the unique $`k_*`$ in $`[-0.01,0.01]`$ that makes the pair’s signed angular momentum tend to zero. On that launch there is [no collision at any finite time](Collisions.md). The gaps on successive passes shrink to zero.

At speed one, the order-12 run puts the target between **−0.000001803617831666477205269256** and **−0.000001803617831666477205204979**, rounding the endpoints outward. A decimal inside that interval can still give a different long-term outcome. The rounded endpoints put the target strictly inside the displayed interval. Every such interval contains [infinitely many launches with an actual collision](Collisions.md#the-collision-sequence).

[An order-five calculation checked in the kernel](Boxes.md#what-the-kernel-checks) gives a wider interval at speed one. It also predicts [the date of the closest pass](Boxes.md#how-the-date-is-predicted) for a whole rectangle of nearby launches. [The order-seven calculation](Precision.md) narrows the date and resolves the collision count in that interval.

## What Lean proves

The [input](../ThreeBody/SpaceFlyoutWaveQueries.lean#L23) is a rational speed $`p\ge1`$ or total energy $`E\ge-2/3`$. The question at fixed energy allows A’s speed to change with $`k`$ so that the energy stays fixed.

[`Query.run_ok`](../ThreeBody/SpaceFlyoutWaveRun.lean#L43) proves that **whenever the algorithm returns an interval**, a unique physical launch meets the specification and its velocity lies in that interval. This covers all choices of order, arithmetic precision and number of refinements that succeed. It gives no promise that increasing the order will always help, or that a useful interval will be returned at any particular settings. A [separate method](Tuning.md) gives arbitrary accuracy by calculating trial orbits.

Lean checks the following steps.

1. [Change coordinates](../ThreeBody/SpaceFlyoutWaveReduction.lean#L43) on the unique trajectory. The fast motion of the pair now looks like an oscillator. The slow change in the distance to A sets the size of each correction.
2. [Check a proposed polynomial](../ThreeBody/SpaceFlyoutWaveValidator.lean#L26). Its derivative must cancel all terms through the chosen order. The program [constructs a candidate](../ThreeBody/SpaceFlyoutWaveProposal.lean#L68) and checks the cancellation by exact arithmetic.
3. [Bound the remaining derivative](../ThreeBody/SpaceFlyoutWaveTail.lean#L61) all the way to infinite time. The corrections vanish in the limit. On the chosen trajectory the angular momentum also tends to zero, so the integrated error bounds the corrected value **at launch**.
4. [Evaluate that bound](../ThreeBody/SpaceFlyoutWaveValidator.lean#L57) over an interval known to contain the launch. Each refinement gives another enclosure. The [coarse speed bound](../ThreeBody/SpaceFlyoutWaveFast.lean#L19) controls the error at fixed energy. [Reusing computed powers](../ThreeBody/SpaceFlyoutWaveRun.lean#L23) preserves the answer.

The [derivation](../checks/shooting/README.md#exact-normalized-equations) gives the equations and the error estimate.

## How narrow are the intervals?

Each entry is an upper bound on the **full width** in units of sideways velocity. For example, 58 bits means a width at most $`2^{-58}`$. The working precision of the arithmetic can be much higher.

| Input | [Order 6](../checks/shooting/order6.txt) | [Order 8](../checks/shooting/order8.txt) | [Order 10](../checks/shooting/order10.txt) | [Order 12](../checks/shooting/order12.txt) |
| --- | ---: | ---: | ---: | ---: |
| Speed 1 | 44 bits | 58 bits | 71 bits | 83 bits |
| Speed 5 | 42 bits | 53 bits | — | — |
| Energy −½ | 45 bits | 60 bits | — | — |
| Energy 319 | 35 bits | 40 bits | — | — |

**Evidence for the numbers.** The displayed values depend on running the Lean program. The kernel checks the theorem about successful runs. The individual output rows have no separate kernel proof. All fourteen inputs at orders 6 and 8, and speed one at orders 10 and 12, gave strictly nested intervals beginning with the [short formula](Tuning.md#run-the-examples). All 30 overlapped the independent rational calculation at the matching order ([orders 6 to 10](../checks/shooting/cross.txt), [order 12](../checks/shooting/high.txt)). It uses a separate implementation of the same equations.

The [safe interval calculator](Aiming.md#a-calculator-for-safe-intervals) uses these bounds to choose nearby launches that avoid collision while approaching a specified small distance. [Calculating the final rotation](Spin.md) extends the method to other launches, including those with a collision.

## Reproduce the calculation

From the repository root with [Lean installed](Verification.md), run

```sh
lake build ThreeBody.SpaceFlyoutWaveRun
lake env leanchecker --fresh ThreeBody.SpaceFlyoutWaveRun
lake env lean --run WaveRun.lean 192 6 6 p 1 1 e -1 2
lake env lean --run WaveControls.lean
```

The three settings are arithmetic bits, polynomial order and refinement count. Each input has a type (`p` for speed or `e` for energy), numerator and positive denominator. The last two fields on each output line are the exact rational endpoints. [The controls](../WaveControls.lean) reject ten damaged polynomials, including a change by $`2^{-512}`$, and four invalid requests. They also check both allowed lower endpoints.

[Run all examples and cross-check the output](../checks/shooting/README.md#reproducing-the-checks). On one machine the fourteen cases together took about 38 seconds at order 6 and 331 seconds at order 8. At speed one, order 10 took about three minutes and order 12 took about 22 minutes. These are observations from one run. The result applies to this particular family of starting data.
