# How much can the starting data change?

[Initial conditions](Twelve.md) · [Proof index](ProofIndex.md) · [All proof steps](AuditTransport.md) · [Reproduce the checks](../checks/README.md#tracking-signed-errors)

**The same seven encounters occur even if all 22 inputs change at once.** Allow an error of $`2^{-41}`$, about $`4.55\times10^{-13}`$, in each number. Each error can have either sign. The fifth pass, between B and C, is still the closest. Over a longer observation, a smaller allowance of $`2^{-62}`$ keeps all 27 encounters in order.

The 22 numbers are three masses, the strength of gravity and the eighteen coordinates of the positions and velocities. The limits are absolute in the [units of this problem](Seven.md#the-experiment). They apply to all real inputs in the stated ranges, right up to their endpoints. A visit starts when a pair comes closer than 0.6 and ends when they cross back out. This example has exactly one local minimum per visit.

| Observation | Error allowed on each input | Visits by pair | Closest visit | Final error per body in position / velocity |
| --- | ---: | --- | --- | --- |
| [Through time 12](../ThreeBody/SpatialTransportRankWide.lean#L30) | $`2^{-41}`$ | 3 A–C, 4 B–C | 5, B–C | $`<0.001`$ / $`<0.002`$ |
| [Through time 12 with tighter predictions](../ThreeBody/SpatialTransportRankSharp.lean#L30) | $`2^{-144}`$ | 3 A–C, 4 B–C | 5, B–C | $`<10^{-36}`$ / $`<10^{-36}`$ |
| [Through time 49](../ThreeBody/SpatialTransportRankDistant.lean#L30) | $`2^{-62}`$ | 15 A–C, 12 B–C | 9, B–C | $`<0.001`$ / $`<0.002`$ |

In every row A and B stay strictly more than 0.6 apart. Each row uses one common set of predicted positions and velocities at the final time. The errors are distances in three dimensions. [The proof for two motions](../ThreeBody/SpatialTransportRanking.lean#L62) bounds their difference by twice the relevant error.

## How far can a pass move?

Pick any two sets of inputs from the same row. Compare the event times on the resulting paths. For example, in the first row, the fifth minimum happens within $`6.9\times10^{-9}`$ time units of the other fifth minimum. Which pass you compare matters. For the seventh minimum the guarantee is much looser.

| Events compared | Entry time | Time of minimum | Exit time | Minimum distance |
| --- | ---: | ---: | ---: | ---: |
| [Any of the seven](../ThreeBody/SpatialTransportWidths.lean#L21) at $`2^{-41}`$ | $`1.54\times10^{-5}`$ | $`6.7\times10^{-5}`$ | $`5.8\times10^{-5}`$ | $`0.002`$ |
| [Fifth only](../ThreeBody/SpatialTransportWidths.lean#L25) at $`2^{-41}`$ | $`1.6\times10^{-9}`$ | $`6.9\times10^{-9}`$ | $`3.9\times10^{-8}`$ | $`8.4\times10^{-7}`$ |
| [Any of the seven](../ThreeBody/SpatialTransportWidths.lean#L30) at $`2^{-144}`$ | $`2\times10^{-34}`$ | $`2\times10^{-34}`$ | $`2\times10^{-34}`$ | $`2\times10^{-30}`$ |
| [Any of the 27](../ThreeBody/SpatialTransportWidths.lean#L35) at $`2^{-62}`$ | $`8.6\times10^{-9}`$ | $`4.3\times10^{-8}`$ | $`1.2\times10^{-6}`$ | $`4.9\times10^{-6}`$ |
| [Ninth only](../ThreeBody/SpatialTransportWidths.lean#L39) at $`2^{-62}`$ | $`9.2\times10^{-17}`$ | $`2.6\times10^{-16}`$ | $`1.1\times10^{-16}`$ | $`1.5\times10^{-13}`$ |

Each number is a strict upper bound on the absolute difference. The [comparison](../ThreeBody/SpatialTransportSpread.lean#L36) uses the width of a common interval that must contain the event on both paths. These are sufficient bounds. They do not measure the largest possible change.

## Why keeping the signs helps

Suppose a small change makes two bodies move a little to the right together. Their positions both change, but that part of the motion cancels when we subtract them to find their separation. Keeping only an error radius for each body can lose that cancellation. Repeating this over hundreds of steps makes the bounds grow.

The calculation follows 21 directions. Nine describe errors in position, nine in velocity and three in the products of gravity with the masses. Newton’s acceleration depends on the products. [The input proof](../ThreeBody/SpatialFamilyProducts.lean) bounds those three changes even when gravity and all three masses change together.

For each step the generator proposes a position curve and one response curve per direction. The checker tests the response curves against the linearized equations. It [bounds the nonlinear remainder](../ThreeBody/SpaceNewtonTransportRemainder.lean#L70) and [includes the force errors](../ThreeBody/SpaceNewtonTransportNonlinear.lean#L62). This last part is essential because a derivative gives only a first approximation to a finite change.

More precisely, let $`x`$ collect the 21 errors after $`m`$ steps. An integer matrix $`H`$ and positive integers $`S,K`$ give a [bound for every vector of weights](../ThreeBody/SpaceNewtonTransportSupport.lean#L31) $`w`$.

```math
\bigl(S\, w^\top x\bigr)^2 \le
\frac{K+m}{K}\,w^\top H w .
```

Choosing opposite weights for two coordinates tests their difference. The [update](../ThreeBody/SpaceNewtonTransportPropagate.lean#L36) carries the signed linear response forward, [rounds the matrix outwards](../ThreeBody/SpaceNewtonTransportRound.lean#L51) and adds a bound for new error. The inequality holds for every allowed error, without a probability model. The [event checks](Crossings.md) still have to cover every point between steps.

## What Lean verified

The [physical theorem](../ThreeBody/SpaceNewtonTransportPhysical.lean#L71) connects this calculation to Newton’s equations. The [family theorem](../ThreeBody/SpatialTransportPhysical.lean#L25) applies it to every allowed real starting point. Lean also proves that [reading the files one step at a time](../ThreeBody/SpatialTransportStudy.lean#L53) gives the same mathematical test. The result for the smaller time-12 range includes the [accuracy of all fourteen formulas](../ThreeBody/SpatialTransportPredictions.lean#L31) as the velocities change.

The kernel checked these implications and exact comparisons of the reporting intervals. The Lean program ran the large trajectory and response files outside the kernel. The [independent numerical checks](../checks/README.md#tracking-signed-errors) test particular trajectories. The proof of the implication is what covers the continuum of starting data.

The [scalar error calculation](Families.md) gives tighter final positions on much smaller input ranges. The two methods answer different accuracy requests. Neither determines the largest allowable change or guarantees a practical step count in advance for an arbitrary three-body system.
