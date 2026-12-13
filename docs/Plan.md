# A position forecast with a finite budget

[Project](../README.md) · [The clock bound](Horizon.md) · [Rounding errors](Steps.md) · [Proof index](ProofIndex.md#34-a-position-budget-from-the-starting-data) · [All audited steps](AuditPlan.md) · [Run the example](../checks/README.md#evaluating-the-position-budget)

Suppose you want the three positions at noon, within a meter. You know the masses, starting positions and velocities. **Can you put a limit on the size of the search before calculating any of the motion?**

For nonzero total angular momentum, [Lean checks that you can](../ThreeBody/SpatialInitialBudget.lean#L64). The limit depends on the inputs, the requested time and the permitted position error. It covers any number of close approaches and collisions of two bodies. It works even if noon is the instant of contact.

The price of this general guarantee can be enormous. On the [seven-pass input](Seven.md), the bound on the number of short steps has **4,682 decimal digits**. Treat it as a mathematical guarantee. A useful estimate for this example would need to be much smaller.

The [quadratic test](Safety.md) supplies another way to guarantee a position budget. It can work even at zero angular momentum, for times when the test proves a positive size bound.

## What the proof gives you

For three positive masses with distinct starting positions in space, choose a nonzero component of angular momentum about the center of mass. Choose any finite physical time $`T`$ and positive position tolerance $`\varepsilon`$.

[The formulas](../ThreeBody/SpatialInitialBudget.lean#L26) set three integers.

| Integer | What it controls |
| --- | --- |
| $`S`$ | Maximum number of half steps in either direction before the final two readings |
| $`n`$ | Resolution of the grid for those readings |
| $`p`$ | Absolute state accuracy in bits at an endpoint |

One finite list of candidate intervals then suffices. **At least one candidate passes even for the worst allowed rounding errors.** The choice of successful candidate need not depend on how those errors turn out. Every passing pair of endpoint states, calculated within the [step error allowances](Steps.md#what-the-calculation-must-get-right), gives [positions within the requested tolerance](../ThreeBody/SpatialFiniteAnswer.lean#L28). The proof restores the motion of the center of mass at $`T`$.

The [main statement](../ThreeBody/SpatialFiniteAnswer.lean#L61) ties the budget to a physical Newtonian motion. The [work estimate](../ThreeBody/SpatialTotalTerms.lean#L49) counts complete 26-entry series coefficients. An arithmetic implementation must still control its internal errors. The proof does not give a bound on processor time, memory, or the cost of obtaining accurate input data. Deciding whether all three meet at zero angular momentum is a separate problem.

## Why the intervals overlap

Imagine that the requested time falls exactly on a grid point. A rounded clock might report either side of noon. A test based on the sign at that point could remain ambiguous forever.

The [grid](../ThreeBody/SpatialMesh.lean#L30) deliberately overlaps. It puts at least one full grid spacing on **both** sides of the desired point. The width of each interval is three spacings. Even if the rate of physical time drops to zero, the [cubic lower bound](../ThreeBody/SpaceMeterInverse.lean#L55) forces enough physical time to pass on either side. We can therefore calculate the precision needed for an unambiguous comparison.

The limits are set as follows.

**1. Choose the number of steps.** From the [two-clock estimate](Horizon.md), take an upper bound $`L`$ on the absolute auxiliary time and a common positive lower bound $`b`$ on the height and clock barrier at the target. Let $`\delta`$ be the series width. Choose $`S>2L/\delta+1`$. [The nearest center](../ThreeBody/SpatialNearest.lean#L51) puts the final argument strictly between $`-1/3`$ and $`1/3`$.

**2. Set the grid spacing.** Put $`D=\min(1,b/4,\varepsilon(b/2)^3/32)`$. Choose $`n>64/D`$ and write $`h=1/n`$. At each center try the intervals indexed by $`k=0,\ldots,n`$,

```math
\left[\frac{k-1}{n}-\frac12,\ \frac{k+2}{n}-\frac12\right].
```

Intervals that leave the allowed range $`[-1/2,1/2]`$ can be skipped. The guaranteed interval stays inside the range.

**3. Bound the clock change.** At a separation of one grid spacing, [the auxiliary clock moves by at least](../ThreeBody/SpatialDistances.lean#L44) $`\delta h/2`$. Use the [local clock constants](../ThreeBody/SpaceMeterData.lean#L17) computed at $`b/2`$. Put $`u=\min(\delta h/2,\rho)`$ and $`G_0=g u^3`$. Each good endpoint is separated from the requested physical time by at least $`G_0`$.

**4. Set the precision.** Choose $`p`$ so that

```math
2^{-p}<\min\!\left(h,\frac{b\,G_0}{4(1+|T|)}\right).
```

[These choices](../ThreeBody/SpatialAllowance.lean#L48) cover both the clock comparison and the position error. [The proof of the test](../ThreeBody/SpatialDecisive.lean#L21) applies to all allowed endpoint approximations. Strict inequalities let an implementation use conservative integer bounds. It need not decide whether an unknown real number is exactly an integer.

## Counting the terms

The count here covers an exhaustive search. [Reusing the series](Reuse.md) reduces the coefficient budget and covers all times in the same window.

For $`m`$ half steps and one final step, let

```math
N(m)=\max(p,4)+\left\lceil\frac{m+1}{16}\right\rceil+9.
```

Calculate each endpoint independently, starting over for every candidate. Each trial uses $`2(m+1)N(m)`$ vector terms. There are $`2(S+1)(n+1)`$ candidates, counting both directions. [Lean bounds the sum](../ThreeBody/SpatialTotalTerms.lean#L39) by

```math
4(S+1)^2(n+1)N(S).
```

This counts an exhaustive search that shares no work. Reusing earlier calculations or stopping on the first pass can reduce the cost. A much smaller bound would also be possible if we could keep the clock estimates closer to the actual motion.

## What happens on the seven-pass input?

For the [exact starting positions and velocities](../ThreeBody/SevenVelocity.lean#L19), ask for the three positions at time 12 within one millionth of a distance unit. This is **one position query**. A list of all close passes needs further work to exclude missed events and borderline cases.

[Lean checks this instance](../ThreeBody/SpatialSevenForecast.lean#L53), including the [initial invariants](../ThreeBody/SpatialSevenData.lean#L41) and a [numerical interval for the inertia bound](../ThreeBody/SpatialSevenForecast.lean#L30). The theorem also covers [every nonzero common multiplier](../ThreeBody/SpatialSevenForecast.lean#L44) of those starting velocities and any requested time and tolerance.

A [separate interval calculation](../checks/series/plan.py) evaluates the budget. The numbers below are rounded except for the bit count.

| Quantity | Value |
| --- | ---: |
| Maximum half steps $`S`$ | $`1.34\times10^{4681}`$ |
| Grid resolution $`n`$ | $`7.30\times10^{616}`$ |
| State accuracy $`p`$ | 19,617 bits |
| Terms per step on the longest route | $`8.40\times10^{4679}`$ |
| Candidate intervals | $`1.96\times10^{5298}`$ |
| Sum of term counts for the full list | $`1.48\times10^{14659}`$ |
| Upper bound on that sum | $`4.43\times10^{14659}`$ |

The calculation used 20,000 and 32,000 bits of working precision. Both runs isolated the same integers and verified the strict inequalities. The script evaluates the budget without running the search.

The [observed seven close passes](Seven.md) and the [conditional budget of 864 steps](EncounterBudget.md) use another algorithm, a different clock and additional estimates. Neither number measures the work predicted by this theorem.
