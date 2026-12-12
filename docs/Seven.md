# Seven close passes

[Starting data and results](ResearchMap.md#4-what-happens-after-repeated-close-encounters) · [Proof index](ProofIndex.md) · [Run the checks](Verification.md)

**The reported calculations found seven passes. Lean checks the numbers and proves a rule for counting every pass if the required bounds hold. The solver still has to establish those bounds for the actual trajectories.**

## The experiment

Three masses of 3, 4 and 5 start at the [listed positions and velocities](ResearchMap.md#4-what-happens-after-repeated-close-encounters), with $G=1$. Count local minima of a pair’s separation strictly below $0.6$ during the open interval $0<t<12$. Multiply all three initial velocities by the same number $\lambda$ between $-2$ and $2$. With $\lambda=1$ the original velocities are unchanged.

The calculations use two different ways to express their results.

* Two runs for $\lambda=1$ used 72 and 144 time steps. Each reports a lower and an upper bound for the time and distance of each pass.
* A separate calculation over the whole range of multipliers produced fourteen polynomials, one for each time and distance. Each comes with a stated error radius. Preparing the formulas required integrating a family of trajectories.

## Independent changes to the inputs

There are two families of starting data. For the common multiplier $\lambda$ in the experiment above, [`Seven.spin_value`](../ThreeBody/SevenVelocity.lean#L28) proves that the angular momentum in the $yz$ plane is $3\lambda/250$. Thus [triple collision is impossible for every nonzero multiplier](../ThreeBody/SevenVelocity.lean#L37), including values beyond the range of the polynomials. The calculation is inconclusive at $\lambda=0$.

A second family varies the three masses, the gravitational constant, nine position coordinates and nine velocity coordinates **independently** by at most $2^{-16}$ from the original values at $\lambda=1$. The endpoints are included. See [`Seven.initial`](../ThreeBody/SevenVelocity.lean#L19), [`Seven.velocities`](../ThreeBody/SevenVelocity.lean#L22) and [`Seven.Neighborhood`](../ThreeBody/SevenNeighborhood.lean#L20).

**Lean checked.** Across these 22 intervals the same [angular momentum component stays above $1/100$](../ThreeBody/SevenNeighborhood.lean#L71). Hence [no input in this range can lead to triple collision](../ThreeBody/SevenNeighborhood.lean#L104) in the [specified class of motions](StartingData.md#which-motions-count). This check uses only the starting data. It gives no lower bound on the distance between a particular pair.

**Draft work estimate.** A separate calculation proposes that every input in this range still has exactly seven qualifying passes. For rational inputs and a target of $b$ bits, it budgets 864 steps in a transformed time variable. The number of terms per step grows with the requested precision. The calculation uses a common set of bounds prepared for the entire range. Confirming that every step stays within those bounds and that every pass is counted remains outside the Lean proof. The earlier fourteen polynomials only apply to a common velocity multiplier.

## What the numbers say

These time and distance ranges are deliberately wider than the individual polynomial intervals. They enclose every value the formulas allow, including the stated radii. The last two columns describe the original velocities, rounded to six decimals.

| Pass | Pair | Time range | Distance range | Time at $\lambda=1$ | Distance at $\lambda=1$ |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 1 | B–C | 1.879–1.880 | 0.009–0.010 | 1.879348 | 0.009705 |
| 2 | A–C | 3.024–3.025 | 0.571–0.572 | 3.024215 | 0.571449 |
| 3 | B–C | 3.800–3.801 | 0.061–0.062 | 3.800511 | 0.061151 |
| 4 | A–C | 6.897–6.898 | 0.103–0.104 | 6.897699 | 0.103244 |
| 5 | B–C | 8.759–8.760 | 0.008–0.009 | 8.759772 | 0.008528 |
| 6 | A–C | 9.962–9.963 | 0.461–0.462 | 9.962827 | 0.461677 |
| 7 | B–C | 11.611–11.612 | 0.165–0.166 | 11.611852 | 0.165602 |

The [table theorem](../ThreeBody/SevenTable.lean#L39) proves that the times are strictly ordered, that all distances fall strictly between zero and the cutoff, and that the fifth pass is closest, for every allowed value of every output. For example, its distance is strictly below $0.009$ while all others exceed $0.009$. [`Seven.nominal`](../ThreeBody/SevenTable.lean#L56) proves that each of the fourteen polynomial intervals at the original input is contained in both reported run intervals. It also checks the six-decimal rounding. [`Seven.compatible`](../ThreeBody/SevenTable.lean#L63) proves the corresponding intersections are nonempty.

### Reading the exact data

In [the integer table](../ThreeBody/SevenData.lean#L196), $0,1,2$ stand for A, B and C. The argument is $x=\lambda/2$, so the original input is $x=1/2$. Each [output](../ThreeBody/SevenArithmetic.lean#L62) gives an integer $c_0$, a list $c_1,\ldots,c_{12}$, a radius $r$, a rounded value in millionths and two boxes. Its formula is

$$
\left| y - 2^{-96}\sum_{j=0}^{12} c_j x^j \right| \le 2^{-96}r .
$$

A [box](../ThreeBody/SevenArithmetic.lean#L52) with $n$ bits denotes the interval $[2^{-n}\mathrm{lo},2^{-n}\mathrm{hi}]$. The two runs report 288-bit and 240-bit boxes, respectively. These are integer data in the repository. Their origin in numerical integrations is outside the Lean proof.

[`Seven.Output.envelope`](../ThreeBody/SevenArithmetic.lean#L96) bounds the contribution of nonconstant terms for all $|x|\le1$ by the sum of their absolute coefficients. [`Seven.digits`](../ThreeBody/SevenDigits.lean#L26) checks the input integers using kernel computation. [`Seven.widths`](../ThreeBody/SevenTable.lean#L22) checks that each *recorded* error radius is less than $2.2\times 10^{-25}$. That number is the size of the stated error allowance. The much wider ranges in the table include changes as the input varies.

[`Seven.tasks`](../ThreeBody/SevenDigits.lean#L36) counts 168 nonconstant coefficient slots. Evaluating with Horner’s rule takes one multiplication and addition per slot, before scaling and forming the interval endpoints. This cost excludes producing the coefficients, validating the solver and the bit cost of arithmetic.

## What would prove that no encounter was missed?

A close pass can fit entirely between two samples. The solver needs to show where the separation is falling or rising throughout each step. Here is the rule formalized in [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100).

1. Use a [continuous, strictly increasing clock](../ThreeBody/SevenClock.lean#L14) that reaches the end of the requested time range. Local minima are preserved under this change of time.
2. In each [proposed time bracket](../ThreeBody/SevenMinimum.lean#L16), write the derivative of separation as $k g$ with $k>0$. Show that $g$ changes from negative to positive and that its derivative is at least some $m>0$ throughout the interior. [`Seven.Bracket.one_minimum`](../ThreeBody/SevenMinimum.lean#L87) proves exactly one minimum occurs there.
3. Check an estimated zero $z$ with $|g(z)|\le R$. The true zero is within $R/m$ of $z$ by [`Seven.Bracket.residual`](../ThreeBody/SevenMinimum.lean#L93). For an output whose derivative has magnitude at most $C$, add $CR/m$ to the approximation error at $z$. [`Seven.Approx.contains`](../ThreeBody/SevenClock.lean#L98) checks this bound.
4. For every pair and every other point within the time and distance limits, rule out a minimum using a nonzero derivative or strictly falling separation immediately to the right. This includes boundaries between steps.

The precise input is [a complete cover](../ThreeBody/SevenCount.lean#L45). Given one, [`Seven.Cover.exhaustive`](../ThreeBody/SevenCount.lean#L73) identifies the entire set of minima and [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100) proves its size is seven. **There is no Lean construction of that cover from the starting state in this repository.** To finish it, a checker would need to validate the transformed Newtonian flow, the interval remainders, every derivative and clock bound, and coverage of all three pairs. Agreement among the tables alone cannot do that.
