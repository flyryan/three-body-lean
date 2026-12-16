# Do the bodies meet at the earliest possible time?

[Try the test](../checks/README.md#testing-the-earliest-date) · [The decision in Lean](../ThreeBody/SpatialEndpointDecision.lean) · [All proof steps](AuditEndpoint.md) · [How to rule out every future collapse](Future.md)

**Two systems start with all three distances shrinking. Both have zero energy, zero angular momentum and the same lower bound on collision time. At time 2/3, one reaches triple collision. The other keeps going.** We can tell which is which from the starting data.

## One date, two outcomes

Give each body the velocity opposite to its position, in the same units. All coordinates perpendicular to the page are zero.

| | Triangle | Straight line |
| --- | --- | --- |
| Masses | 1, 2, 7/9 | 1, 1, 1 |
| Positions | (0, 0), (3, 0), (0, 4) | (−1, 0), (0, 0), (1, 0) |
| Strength of gravity | 28080/3587 | 2/5 |
| Does gravity preserve the initial shape? | No | Yes |
| At time 2/3 | The calculation can give positions | The motion ends at triple collision |

[Lean checks the two answers](../ThreeBody/SpatialEndpointExamples.lean). For the triangle we know the solution exists at time 2/3 and for some time afterwards. That leaves open whether it ends at a later collision.

## Three answers from the starting data

The [program](../RunPositions.lean) accepts rational masses, gravity, positions and velocities. Require positive masses and gravity, with all three positions distinct at the start. The conclusion applies even if two bodies collide earlier under the [continuation rules](Spatial.md).

| Output | What it guarantees |
| --- | --- |
| `complete` | The motion exists at every future time. |
| `impact` | All three meet at the lower time bound. The motion ends there. |
| `beyond` | The motion passes the lower bound. Its later fate remains undecided by this test. |

The program first looks for reasons why the bodies can never all meet. For instance, nonzero angular momentum is enough. At zero or positive energy it also checks how fast the system is contracting.

For the remaining starts, [negative energy](RadialTime.md) and [zero or positive energy](PositiveTime.md) give different formulas for the earliest time. The same two tests decide whether the bodies meet then. Measure everything relative to the moving center of mass.

1. **Velocities.** Is each velocity the same scalar multiple of its position, with a common factor for all three bodies?
2. **Accelerations.** Does the same rule hold for the gravitational accelerations, with their own common factor?

If both tests pass, the entire shape stays fixed as the size changes. In the remaining cases at nonnegative energy, the velocity factor must already be negative. At negative energy, the system may first grow to a maximum size.

[Lean proves necessity](../ThreeBody/SpatialPositiveForced.lean) by following the equality case of the time bound. Any motion that changes shape leaves a strict gap. For [sufficiency](../ThreeBody/SpatialPositivePath.lean), the proof constructs the actual fixed-shape motion. It identifies the time from the [convergent series](../ThreeBody/RadialSeriesIntegral.lean) with the time obtained by integrating the radial equation. The [full interval of motion](../ThreeBody/SpatialEndpointDecision.lean) follows from uniqueness.

## The exact speed boundary

Write $`I`$ for the moment of inertia about the center of mass, $`R=I'/2`$ and $`e`$ for the internal energy. Define

```math
\begin{gathered}
\kappa=G\sqrt{\frac{(m_1m_2+m_2m_3+m_3m_1)^3}{m_1+m_2+m_3}},\\[5pt]
B=2eI+2\kappa\sqrt I .
\end{gathered}
```

At zero or positive energy, if $`\min(0,R)^2<B`$, the motion lasts forever in the future. [Equality is enough](../ThreeBody/SpatialPositiveThreshold.lean) if the velocities or accelerations fail the common-factor test. At equality the lower and upper bounds on any collision time coincide. A failure of either common-factor test makes that single time impossible.

For instance, use the triangle and masses above with gravity $`4725/208`$ and velocities $`(2,0),(-7,0),(0,-8)`$. All sides start shrinking. Angular momentum vanishes and the energy is positive. [This input lies exactly on the boundary](../ThreeBody/SpatialEndpointScalene.lean). The program returns `complete` without computing any positions along the trajectory.

## What can the program do with the time?

At zero energy, whenever the test calls for a date, it is the fraction $`2I/(-3R)`$. [An exact comparison](../ThreeBody/SpatialEndpointQuery.lean) lets the position program include that very time when the answer is `beyond`. The [kernel tests](../ThreeBody/SpatialEndpointTests.lean) check the two examples and the change in which position requests are guaranteed to finish. For nonzero energy, the program returns `formula` in place of a decimal approximation.

A separate [bounded search](../ThreeBody/SpatialEndpointSearch.lean) can sometimes change `beyond` to `complete`. For rational inputs at nonnegative energy, every complete future can be recognized with a sufficiently high limit. An unsuccessful search gives no additional conclusion. Recognizing every later triple collision remains open.
