# Recovering a collision from positions and velocities

[Lean proof](../ThreeBody/SpaceReadOffset.lean#L70) · [All proof steps](AuditImpact.md) · [Reproduce the examples](../checks/README.md#reconstructing-a-collision)

Two bodies are still apart. You know where all three bodies are, how fast they are moving and the time you want to check. What happens if you happen to ask for the exact instant when two of them meet?

The usual equation for gravity divides by the distance between the bodies. The [position solver](Cartesian.md) changes coordinates before it starts its calculation. At contact, it can still give a position for each body, to any positive tolerance you choose. The two answers for the colliding pair approximate the same point. Their ordinary velocities become singular.

## Building a test with a known answer

1. Choose a [collision state](../ThreeBody/SpaceReadModels.lean#L57) with known positions and a known colliding pair. Call the instant of contact time zero.
2. Follow the motion a short distance away from contact in either direction. [Check that all three bodies are apart](../ThreeBody/SpaceReadIsolation.lean#L69). This matters because a test starting at a collision could skip the most difficult conversion.
3. Recover the [nine position coordinates and nine velocity components](../ThreeBody/SpaceReadPhysical.lean#L24) at that instant. Subtract its clock reading from zero. That gives the signed time for the trip back to contact.
4. Start a [fresh calculation](../ThreeBody/SpaceReadProgram.lean#L36) with the masses, gravity, positions, velocities, signed time and tolerance. The solver chooses its own coordinates. It receives no pair label or contact position.

Lean proves that the new starting data describe [the same physical motion with a shifted clock](../ThreeBody/SpaceReadOrdinary.lean#L76). This is how we know the exact answer even though we only print approximations to the inputs.

## Six starting points

The masses are 1, 2 and 5, in that order. We used the [series parameter](Series.md) $`u=-1/257`$ for a start before contact and $`u=1/257`$ for a start after it. The time to travel back to contact is positive in the first case and negative in the second. At the precision shown the magnitudes agree.

| Pair | Gravity constant | Energy | Starting separation | Absolute time to contact |
| --- | ---: | ---: | ---: | ---: |
| [1 and 2](../ThreeBody/SpaceReadModels.lean#L64) | 363/512 | −2 | 3.64 × 10⁻²² | 2.25 × 10⁻³³ |
| [2 and 3](../ThreeBody/SpaceReadModels.lean#L79) | 847/12800 | 0 | 2.47 × 10⁻²¹ | 8.48 × 10⁻³² |
| [3 and 1](../ThreeBody/SpaceReadModels.lean#L94) | 363/1600 | 3 | 7.90 × 10⁻²² | 8.97 × 10⁻³³ |

**Precision matters.** Rounding these starting positions to ordinary double precision can make two distinct bodies appear to coincide. Each input to the forecast is a [procedure for requesting more digits](Cartesian.md). The 192-bit printout lets another program check the inputs. Feeding those rounded values back as exact numbers would change the problem.

The [independent calculation](../checks/series/impact.py) gets velocities by dividing changes in position by changes in the clock. The Lean program uses momenta. All 114 printed numbers passed the comparison. Shifting any one by three units of its allowed error failed the same comparison. These numerical checks cover the inputs.

## Returning to contact

We ran [the search](../RunImpact.lean) on all six starting points. We supplied the time of impact and asked for the position of each body to within $`10^{-26}`$. The solver had to locate that time on its own internal clock. In every run it started with the same interval from −1/4 to 1/4 on the new series, with no estimate of where contact would be in that interval.

**All six searches succeeded.** The largest distance from a returned position to its known value was below $`1.31\times10^{-36}`$. Even the smallest starting gap was more than 36,000 times the requested tolerance. Returning the starting positions would fail the test.

The program used 64 terms, 960 bits of working precision and 480 bits for the coefficients it passed to the search. We allowed 150 subdivisions along a search path. Repeating one case with just 16 working bits returned no certificate. The [proof for this bounded search](../ThreeBody/SpaceReadPrime.lean#L88) covers every successful return.

The numerical checks use exact fractions for the known impact positions and for each returned coordinate. The [reproduction instructions](../checks/README.md#reconstructing-a-collision) include a test that fails if the tolerance would hide the starting gap. See [all the bounded search proofs](AuditRecovery.md).

The [shorter printout](Crossing.md#printing-fewer-digits) uses less than 5% of the space for the same error guarantee. Run [the rounding test](../checks/README.md#crossing-a-collision) to compare them.

## What the proof covers

For each of these three [examples](../ThreeBody/SpaceReadModels.lean#L19), any rational $`u`$ with $`0<|u|\le 1/2`$ gives an ordinary start. The [unlimited solver](../ThreeBody/SpaceReadOffset.lean#L70) returns positions within the requested distance at the exact time of impact. A [limited search](../ThreeBody/SpaceReadOffset.lean#L76) has the same guarantee whenever it returns an answer.

The examples test recovery when the time is supplied. Discovering an unknown impact time and distinguishing a collision from a very close pass are separate problems. A small computed separation alone would prove neither.
