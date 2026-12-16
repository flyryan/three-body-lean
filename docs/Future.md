# Can one forecast rule out every future triple collision?

[Starting data](StartingData.md) · [The time bounds](PositiveTime.md) · [Proof steps](AuditFuture.md) · [Run the tests](../checks/README.md#testing-the-whole-future)

**Yes, if the energy is zero or positive and the forecast reaches the right time.** Three bodies may take a long time to fly apart or may keep interacting. We can still calculate a deadline by which a triple collision would have to occur. A verified motion through that deadline rules out triple collision forever.

The [earliest-date test](Endpoint.md) can sometimes settle the question directly from the starting data. Its `beyond` answer leaves open what happens later. The search below can still recognize every complete future at nonnegative energy given a high enough limit.

**Can we compute a sufficient limit every time?** For [programs that supply rational velocity estimates](NearCollapse.md#can-we-at-least-estimate-how-close-they-get), a budget rule that always terminates can fail even if it only needs to give a useful answer on complete motions.

Here a forecast means a solution from the specified starting data, followed continuously through ordinary motion and any [regularized two-body collisions](Passage.md). A measurement of three separated bodies at a later date would be a different kind of evidence. The mathematical solution ends at a triple collision.

## Choosing a single time

Start with three distinct positions in space. Compute the initial moment of inertia $`I`$ about the center of mass and the positive constant $`\kappa`$ from [the masses and gravity](PositiveTime.md#calculating-the-interval). Pick **any** nonnegative $`H`$ satisfying

```math
81\kappa^2 H^4 \ge 4 I^3.
```

For energy $`e\ge 0`$, [Lean proves the equivalence](../ThreeBody/SpatialPositiveTest.lean#L63)

```math
H\in D \quad\Longleftrightarrow\quad [0,\infty)\subseteq D,
```

where $`D`$ is the time interval of the longest motion from these inputs. This includes zero angular momentum. Nonzero angular momentum [already suffices](../ThreeBody/SpatialSpinCriterion.lean#L46) at any energy.

**Why this works.** If the forward interval ends at a finite time, all three bodies come together. The [time bound](../ThreeBody/SpatialPositiveCriterion.lean#L28) puts that endpoint at or before $`H`$. The endpoint itself is excluded from the interval. So even reaching the exact deadline is sufficient. The [sharper version](../ThreeBody/SpatialPositiveTest.lean#L30) uses the energy and can give an earlier deadline.

For rational data the program [rounds the fourth root up](../ThreeBody/SpatialPositiveObservation.lean#L24) to a fraction with denominator a power of two. It then tries to compute positions there. It can skip that calculation when angular momentum or the inward speed already settles the question.

* **`complete`** means the solution exists at every future time. It may still have binary collisions.
* **`undecided`** means the tests with the chosen computation limit gave no answer. It does not predict a collision.

This is a [one-sided decision procedure](../ThreeBody/SpatialPositiveDecision.lean#L31). At nonnegative energy, every input with a complete future succeeds at some finite search limit. If a triple collision occurs, the test never returns `complete`. Increasing the limit indefinitely would never give a verdict on that case. There is no practical bound here on how long a successful search will take.

## Two starts with zero angular momentum

Use three unit masses at $`-1,0,1`$ on a line and set $`G=1`$. Both examples start with a positive energy and the same inward rate. Both have the same deadline, $`59/128`$ when rounded up to a multiple of $`1/256`$.

| Initial velocities | What the program can guarantee from the input | Lean proof |
| --- | --- | --- |
| $`2,0,-2`$ | The solution reaches time $`9/25=0.36`$. | [First example](../ThreeBody/SpatialPositiveExamples.lean#L51) |
| $`5/2,-1,-3/2`$ | The solution reaches **every** future time. | [Second example](../ThreeBody/SpatialPositiveExamples.lean#L65) |

In the first case a symmetric collapse occurs at about [0.36346](PositiveTime.md#a-worked-example). The [quadratic test](Safety.md) gave no guarantee at 0.36. The [new calculation](../ThreeBody/SpatialPositiveExamples.lean#L42) gives a lower estimate of $`7/20`$ after two terms and $`487/1344`$ after three. Only the latter exceeds 0.36.

In the second case the middle body moves too. The energy rises from $`3/2`$ to $`9/4`$. The inward rate is still $`d=4`$, but a triple collision would require

```math
d^2 \ge 2eI+2\kappa\sqrt{I}=9+6\sqrt{2}>16.
```

This is impossible. The [exact speed comparison](../ThreeBody/SpatialPositiveEscape.lean#L39) settles the entire future before calculating a trajectory.

## How far can we safely predict?

For a particular time $`T`$, take the velocities in the direction of the request. Reverse them for a negative time. The program first checks angular momentum and a [quadratic bound on size](Safety.md). It can then use two more tests at nonnegative energy.

1. **Is there enough inward motion to collapse?** If the bodies are already spreading out, or if the squared inward speed falls short of the required value, a [positive lower bound on size](../ThreeBody/SpatialPositiveSafety.lean#L44) persists in the requested direction.
2. **Could the bodies get there that soon?** For inward motion, use the [series for the earliest possible time](PositiveTime.md#calculating-the-interval). Let $`L`$ be a finite lower estimate. If $`|T|<L`$, then [throughout the interval](../ThreeBody/SpatialPositiveEarly.lean#L24) the moment of inertia stays at least

```math
I\left(\frac{L-|T|}{L}\right)^2 > 0 .
```

The program uses [exact comparisons](../ThreeBody/SpatialPositiveDyadic.lean#L37) to approximate the energy from below. If the speed test leaves collapse possible, [some finite number of terms succeeds](../ThreeBody/SpatialPositiveComplete.lean#L42) precisely when the requested duration is strictly below the exact lower endpoint. Equality is important. In the zero-energy example in the [table of fall times](PositiveTime.md#a-worked-example), the bodies meet at $`2/3`$. The [test declines that endpoint](../ThreeBody/SpatialPositiveExamples.lean#L58).

The [forecast program](../ThreeBody/SpatialPositiveAnswer.lean#L40) returns certified position estimates on guaranteed queries. It [preserves the answers](../ThreeBody/SpatialPositiveAnswer.lean#L53) from the more limited test. No part of this calculation chooses a motion after a triple collision.
