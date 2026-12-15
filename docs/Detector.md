# Can a program recognize permanent escape from the launch alone?

[Run it](#try-two-starting-triangles) · [The theorem](../ThreeBody/SpaceFlyoutRational.lean#L86) · [The six comparisons](Detection.md) · [Lean audit](AuditDetector.md)

**Yes, for one precise outcome.** Give the program three positive masses, the gravitational constant, three distinct starting positions and three velocities. Choose A as the body that might escape. Use any rational numbers for those inputs, with positive gravity.

The program looks for evidence that the distance from A to the center of mass of B and C eventually grows at least linearly, while the distance between B and C stays between fixed positive limits. If that happens, some finite search will confirm it. Every successful search implies that it happens.

Use the default to identify a pair that eventually stays a positive distance apart and [approaches a specific orbit](Kepler.md). [Two other modes](Bounded.md#what-a-successful-search-tells-you) allow infinitely many collisions. [`--contacts`](Ejection.md#reproduction) checks for negative energy and linear escape. [`--bounded`](Bounded.md#reproduction) works at any energy and asks whether the pair stays within a fixed distance.

Any of these three successes proves that [a unique periodic motion](Radial.md) tracks the relative position of B and C. The default test guarantees that this orbit avoids zero separation.

**There is no general stopping rule for a negative answer.** The program can report `escape` or `inconclusive`. It cannot tell from an unsuccessful search whether A will return, whether another body will leave or whether the system needs a longer calculation. It also makes no prediction about what follows a triple collision.

## Try two starting triangles

After [installing Lean and the project dependencies](Verification.md#run-from-source), run these commands in the repository root.

```sh
lake build ThreeBody.SpatialKeplerExample ThreeBody.SpaceFlyoutPartition
lake env lean --run RunEscape.lean checks/examples/escape.txt launch 32
lake env lean --run RunEscape.lean checks/examples/escape.txt search 2
```

The first command after the build checks just the starting state. The second tries stages 0, 1 and 2.

| Input | Starting observation | Search through stage 2 |
| --- | --- | --- |
| A starts 9 units from the pair | escape | escape |
| A starts 128/15 units from the pair | inconclusive | escape |

In both rows the masses and gravity are 1. B and C start one unit apart and move in opposite directions perpendicular to the plane of the triangle. A moves directly away from their center of mass at speed 5.

For the second triangle the distance comparison requires the outer distance to be **strictly greater** than 128/15. The initial state lies exactly on the boundary. Extra precision at that same instant cannot make a strict inequality true. A later observation can.

## Supply another system

Each nonempty line of the [input file](../checks/examples/escape.txt) contains 22 numbers in this order. Lines beginning with `#` are ignored.

```text
mA mB mC G   Ax Ay Az  Bx By Bz  Cx Cy Cz   vAx vAy vAz  vBx vBy vBz  vCx vCy vCz
```

Use integers or fractions with positive denominators. Put the proposed escaping body first and use the same order for the masses, positions and velocities. The [command](../RunEscape.lean) accepts four modes after the file name.

| Mode | Calculation |
| --- | --- |
| `launch 32` | Test the launch at precision 32. A success here rules out collisions starting now. |
| `step 1` | Try a single stage of the search. |
| `search 2` | Try all stages from 0 through 2. Keep a success from any stage. |
| `probe 1/256 96` | Test one specific series argument at precision 96. The argument must lie strictly between −1 and 1. |

**The series argument is not physical time.** It labels a point on the [series for the whole flight](Series.md). Zero is the launch. Positive values approach the forward end of the flight as they approach 1. A search limit is a stage number, with no fixed conversion to seconds or to a number of close passes. Evaluation can be expensive even at low stage numbers.

## How a finite search can be complete for this outcome

The [recognition theorem](Detection.md) needs a trustworthy observation of the physical state. In a real computation the time to check and the precision needed at that time are both unknown. The program tries combinations of both.

1. [Compute the motion](../ThreeBody/SpaceFlyoutReadback.lean#L57) at an interior argument of the series. The regularized equations allow a binary collision on the way there.
2. [Check separation](../ThreeBody/SpaceFlyoutObserve.lean#L41) before recovering velocities. An unresolved measurement gives no positive verdict. Evaluate [six polynomial differences](../ThreeBody/SpaceFlyoutScores.lean). Each needs a strictly positive lower bound.
3. [Move toward the end of the series](../ThreeBody/SpaceFlyoutSchedule.lean#L66). Whenever this kind of escape occurs, all sufficiently late sample locations work with enough precision. The required precision can differ at each location.
4. [Enumerate pairs of indices](../ThreeBody/SpaceFlyoutSearch.lean#L45). For indices $`i,j\ge0`$, try the initial state and, if needed, the disk argument $`(i+1)/(i+2)`$ at precision $`32(j+1)`$. Every pair of indices eventually appears. This is why the search reaches a successful observation whenever the outcome occurs.

A single stage can fail after an earlier stage succeeded. For the second input the first three stages give false, true, false. The cumulative search stays true after the first success. Inspect [soundness](../ThreeBody/SpaceFlyoutRational.lean#L66), [the converse](../ThreeBody/SpaceFlyoutRational.lean#L71) and [the cumulative search](../ThreeBody/SpaceFlyoutRational.lean#L76).

The [underlying theorem](../ThreeBody/SpaceFlyoutSearch.lean#L58) also works with the library’s representation of real inputs by arbitrarily accurate enclosures, given proofs that the data are valid. No hypothesis on the sign of the total energy or total angular momentum is required.

## What the kernel checks

* **General proof.** The [rational theorem](../ThreeBody/SpaceFlyoutRational.lean#L86) starts from the input alone. It identifies exactly when a successful search stage exists. A [consequence](PairEnergy.md) gives limiting velocity and energy estimates.
* **Direct calculation.** For the first input, Lean reduces the [launch call](../ThreeBody/SpatialKeplerExample.lean#L49) and [stage 0](../ThreeBody/SpatialKeplerExample.lean#L53) in the kernel. [This theorem](../ThreeBody/SpatialKeplerExample.lean#L55) applies the verified result to the physical trajectory. This input passes the launch test before a series calculation is needed.
* **Program runs.** The table and the 21 cases below come from the Lean interpreter. They include probes of the series for the second input. A program run depends on the runtime and the input parser. The build does not reduce each of the 21 calls in the kernel.

```sh
lake env lean --run RunEscape.lean examples
lake build ThreeBody.SpatialKeplerResult
lake env leanchecker --fresh ThreeBody.SpatialKeplerResult
```

The demonstration includes invalid data and near-boundary checks. For the second input, a probe at $`2^{-64}`$ is inconclusive at precision 32 and succeeds at precision 128.

A successful later observation rules out all collisions **from that observation onward**. For a proof ruling out every collision from the launch itself, see the separate calculations for the [3–4–5](Kernel.md) and [36–77–85](RightTriangle.md) triangles.
