# What can the solver predict?

[Project](../README.md) · [Run an example](../checks/README.md#predicting-positions) · [Technical argument](drafts/prediction.md)

Suppose you know all three masses, positions and velocities. Ask where the bodies will be at a chosen time. The [program](../checks/src/forecast.py) returns a lower and upper bound for each coordinate. You choose how narrow those intervals should be.

## Four examples you can run

| Example | What to check |
| --- | --- |
| [Unequal masses](../checks/examples/triangle.json) | Positions and velocities before and after the initial instant. Two methods compare the answers over the same time windows. |
| [Two bodies collide in space](../checks/research/benchmark_spatial_collision.py) | Positions before, at and after time 1/4096. The two bodies share a position at that instant. Their ordinary velocities there are undefined. The program rejects a request for them in the test with a finite budget. |
| [All three meet](../checks/examples/triple.json) | The bodies start on a line and shrink toward the center without changing shape. The program recognizes this special case and returns the common position at time 1. |
| [Seven close passes](../checks/examples/seven.json) | During 12 time units the closest pair gets about 0.00852846 units apart. All seven intervals for time and distance overlap the corresponding answers from a separate calculation with 864 steps. |

The seven-pass calculation also finds a maximum of the mass-weighted squared size between 60.000000000006 and 60.000000000007. Checking only the starting value of 60 would miss it. The [comparison program](../checks/research/verify_prediction.py) checks the unrounded results, then checks that the printed decimal intervals still contain them.

## Three different guarantees

**Finishing a calculation.** [Draft BE](drafts/prediction.md) proposes that unlimited refinement eventually gives the requested accuracy for rational starting data with distinct positions, provided the requested times lie strictly inside the life of the solution. It includes positions at isolated two-body collisions and minimum and maximum distances over whole intervals. It requires ordinary times for velocities. One still has to establish that a requested time is in range. The special endpoint in the third example uses a separate exact test.

**Finding every close pass.** The [counting argument](drafts/encounter_count.md) needs a margin around the decisions. For example, a minimum exactly at the distance cutoff may remain unresolved. The [seven-pass Lean result](EncounterBudget.md) states the bounds that a numerical calculation has to supply. Agreement between runs does not by itself prove those bounds for a family of starting states.

**Knowing the cost in advance.** For [direct collapse](drafts/polynomial_collapse.md) the draft gives a bound polynomial in the number of input bits and the requested digits of accuracy. This includes finding the starting velocities and following the positions [through the final instant](drafts/direct_history.md). For [a general motion up to first alignment](drafts/regular_windows.md), one must assume zero angular momentum and no earlier lineup. The latter promise may itself be hard to check.

A polynomial bound can still be too large to use. With a very light third body, a [proposed family of examples](drafts/light_scattering.md) needs exponentially many input digits to distinguish different outcomes. See [the forecast guide](Prediction.md) for how the calculation changes when the third body stays far away.
