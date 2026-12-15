# From launch velocity to final rotation and back

[Initial conditions](Collisions.md#an-example-with-exact-starting-data) · [What the output means](../ThreeBody/SpaceFlyoutShiftSpecification.lean#L41) · [Try the programs](../checks/wave/README.md) · [All 105 proofs](AuditSpin.md)

**B and C start at rest. Can they finish with a preferred direction of rotation?** Yes. In this example the third body, A, starts far away and heads outward. It pulls on B and C unequally. Even after A has escaped, the pair keeps the angular momentum it gained during the encounter.

At outward speed one the [calculation](../checks/wave/probe12.txt#L3) puts the final signed angular momentum per unit of reduced mass between **0.00000180361783257874027526** and **0.00000180361783257874027534**. The positive sign means counterclockwise in the given coordinates. This measures the rotation of the line joining the two bodies. It is unrelated to either body spinning about its own axis.

**Evidence for the decimals.** The Lean kernel checks the mathematical error bounds and the implications of a successful calculation. The numbers on this page come from running Lean. [A separate program](../checks/wave/README.md#independent-calculation) checks them with a different calculation. An overlap between two computed intervals is a consistency check. The [command-line checks](../checks/wave/refusals.py) also test requests that must fail.

For [a separate order-five result](Boxes.md), Lean checks the numerical inputs and reductions in the kernel. It bounds the date of every closest pass over an entire range of both velocities. The [order-seven result](Precision.md) gives the exact collision count and covers each pass that could come closest.

## What can we ask?

Use [three unit masses](Collisions.md#an-example-with-exact-starting-data) with B and C initially one unit apart. Write $`k`$ for the velocity of C relative to B in the sideways direction and $`F(k)`$ for the signed quantity above. Keep either A’s outward speed $`p\ge1`$ or the energy $`E\ge-2/3`$ fixed. At fixed energy, A’s speed changes with $`k`$ according to the [energy equation](../ThreeBody/SpaceFlyoutPeriRequest.lean#L27).

| Question | Input range | What a successful calculation encloses |
| --- | --- | --- |
| [What will the final rotation be?](../ThreeBody/SpaceFlyoutShiftBatch.lean#L47) | $`\vert k\vert\le10^{-5}`$ | Every final value produced by the input interval, including launches with a collision |
| [What launch gives a specified rotation?](../ThreeBody/SpaceFlyoutShiftBatch.lean#L64) | $`\vert F\vert\le5\times10^{-6}`$ | The unique launch for each value in the requested interval |
| [What launch gives a specified distance on late passes?](../ThreeBody/SpaceFlyoutShiftDistance.lean#L53) | $`0<R\le 1/160000000000`$ | Both velocities for each requested gap, in separate intervals |

The two distance answers have opposite final signs. The lower velocity always avoids collision. The higher one can coincide with a [collision setting](Aiming.md#which-of-the-two-is-safe) at a finite time. The requested distance is the limit of successive pass distances. The pair may come closer earlier.

The mathematical [two-answer theorem](Aiming.md#two-answers-to-an-exact-question) covers a wider range of gaps than this particular calculation. A failure to separate two intervals means the requested calculation was inconclusive.

## An example with room to round

At speed one, request a limiting gap of $`10^{-24}`$. The [order-eight output](../checks/wave/distance8.txt#L5) gives two very narrow intervals. We can allow a little extra error in the launch and still get within **1.1%** of the target. Every real velocity in each of the following intervals qualifies.

| Branch | Smallest allowed value in this example | Largest |
| --- | --- | --- |
| Negative final rotation | −0.000001803619841 | −0.000001803619822 |
| Positive final rotation | −0.000001803615841 | −0.000001803615822 |

Throughout the negative branch in this table, the distance always stays above **94.9%** of the target and the motion is collision-free. The percentages apply to the enlarged intervals. The exact two answers are inside them. An arbitrary value in one of the intervals need only meet the percentage bound.

Here is how to [check the rounding](../ThreeBody/SpaceFlyoutShiftAllow.lean#L48). If a returned interval has width $`W`$, add a margin $`d\ge0`$ at each end. For a request with smallest distance $`R_{\min}`$, check

```math
10000(W+d)^2\le R_{\min}.
```

Both calculated widths are less than $`3\times10^{-18}`$. The test passes with $`d=9.99\times10^{-15}`$, enough to cover both printed intervals. [The exact arithmetic](../checks/wave/examples.py) also checks that increasing the margin to $`10^{-14}`$ fails the test. The proof uses a [uniform bound on the change in the square root of the distance](../ThreeBody/SpaceFlyoutShiftRounding.lean#L34) at any particular pass and in the limit.

At order twelve the same test allows a margin of $`9.3\times10^{-25}`$ for a target of $`10^{-44}`$. For [the smallest target](../checks/wave/distance12.txt#L11), $`10^{-50}`$, the intervals remain disjoint, yet even zero extra margin fails the width test. We can tell the two answers apart and still lack enough precision to choose an arbitrary velocity from either interval.

## How the proof works

1. [Bound the change in rotation](../ThreeBody/SpaceFlyoutShiftCost.lean#L83). At any time and in the limit, the change from $`k`$ is at most $`1/(200000p)`$. In particular any contact requires $`\vert k\vert\le1/(200000p)`$.
2. Use [one polynomial](Wave.md#what-lean-proves) to estimate the change throughout the narrow input range. The proof first bounds the error along collision-free motion. The velocities with a collision and their limit form a countable set. [Continuity extends the inequality](../ThreeBody/SpaceFlyoutShiftDensity.lean#L33) to those velocities as well.
3. To solve for the initial velocity, subtract the possible changes from the desired final rotation. [Repeat this step](../ThreeBody/SpaceFlyoutShiftEngine.lean#L35) with interval arithmetic. The true launch stays inside every enclosure.
4. For a distance request, [bound the limiting energy](../ThreeBody/SpaceFlyoutShiftHeat.lean#L26) and [convert the gap to a magnitude of rotation](../ThreeBody/SpaceFlyoutShiftRadicals.lean#L35). Solve once for each sign. The proof allows a range of distances even when their square roots are irrational.

A single validated polynomial serves every request for the same speed or energy. The number of calculations here does not depend on which late pass a reader has in mind. The method uses this particular geometry and escape regime.
