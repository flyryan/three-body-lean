# Seven close passes

[Starting data and results](ResearchMap.md#4-what-happens-after-repeated-close-encounters) · [Proof index](ProofIndex.md) · [Run the checks](Verification.md)

**All starting speeds in this experiment give seven close passes through time 12.** The [480-step check](Ribbon.md) covers the full range from reversing and doubling the starting velocities to doubling them forward. It includes release from rest. The [two-measurement calculation](Recovery.md) works backwards from the times and distances to the multiplier.

The [original run](Encounters.md) counts local minima below 0.6 and shows each occurred during its own visit. A [more precise test](../ThreeBody/SpatialNominalResult.lean#L49) gives smaller errors at the original input. In a [short interval around it](Predictions.md), $`|\lambda-1|\le 500\cdot2^{-144}`$, all fourteen errors are less than a quarter of their allowance.

![Curves of distance against time for all three pairs with the seven minima marked.](data/seven-passes.svg)

At the same starting velocities, [a longer forecast](LongRun.md) finds 13 visits by time 24 and 27 by time 49. The velocity experiment here concerns the first twelve units of time.

For the original input, [Lean proves the automatic program will return all three positions](Cartesian.md#the-seven-pass-input) at time 12 to within one millionth of a distance unit. The automatic series program has been tested at short times. The [full calculation](Twelve.md) uses Newton’s equations in physical time and checks a proposed sequence of polynomials. A separate search has a [budget for getting the positions at time 12](Plan.md#what-happens-on-the-seven-pass-input) from the starting data alone. One forecast cannot tell us how many close passes occurred along the way.

One member of the family starts at rest. For that exact triangle the [kernel proof through time 72](Kernel.md) reaches a region from which the lightest body can never return. It also rules out every collision within the remaining pair. The seven-pass calculation by itself does not establish these conclusions.

## The experiment

Three masses of 3, 4 and 5 start at the [listed positions and velocities](ResearchMap.md#4-what-happens-after-repeated-close-encounters), with $`G=1`$. Count local minima of a pair’s separation strictly below $`0.6`$ during the open interval $`0<t<12`$. Multiply all three initial velocities by the same number $`\lambda`$ between $`-2`$ and $`2`$. With $`\lambda=1`$ the original velocities are unchanged.

Two sets of numbers let us compare the prediction with the trajectory.

* Two runs for $`\lambda=1`$ used 72 and 144 time steps. Each reports a lower and an upper bound for the time and distance of each pass.
* A separate calculation over the whole range of multipliers produced fourteen polynomials, one for each time and distance. Each comes with a stated error radius. Preparing the formulas required integrating a family of trajectories.

## Independent changes to the inputs

There are two families of starting data. For the common multiplier $`\lambda`$ in the experiment above, [`Seven.spin_value`](../ThreeBody/SevenVelocity.lean#L28) proves that the angular momentum in the $`yz`$ plane is $`3\lambda/250`$. Thus [triple collision is impossible for every nonzero multiplier](../ThreeBody/SevenVelocity.lean#L37), including values beyond the range of the polynomials. The calculation is inconclusive at $`\lambda=0`$.

A second family varies the three masses, the gravitational constant, nine position coordinates and nine velocity coordinates **independently** by at most $`2^{-16}`$ from the original values at $`\lambda=1`$. The endpoints are included. See [`Seven.initial`](../ThreeBody/SevenVelocity.lean#L19), [`Seven.velocities`](../ThreeBody/SevenVelocity.lean#L22) and [`Seven.Neighborhood`](../ThreeBody/SevenNeighborhood.lean#L20).

**Lean checked.** Across these 22 intervals the same [component of angular momentum](../ThreeBody/SevenNeighborhood.lean#L71) stays above $`1/100`$. Hence [no input in this range can lead to triple collision](../ThreeBody/SevenNeighborhood.lean#L104) in the [specified class of motions](StartingData.md#which-motions-count). This check uses only the starting data. It gives no lower bound on the distance between a particular pair.

**Lean proof and program runs.** With [independent changes to all 22 inputs](Transport.md) of up to $`2^{-41}`$ each, all seven visits survive through time 12 and the fifth remains closest. An allowance of $`2^{-62}`$ per input preserves all 27 visits through time 49. The [higher precision calculation](Families.md) uses narrower ranges.

**Work estimate with a conditional Lean proof.** A separate calculation proposes that every input in this range still has exactly seven qualifying passes. For rational inputs and a target of $`b`$ bits, it budgets 864 steps in a transformed time variable. The number of terms per step grows with the requested precision. The calculation uses a common set of bounds prepared for the entire range. The [work and precision proof](EncounterBudget.md) checks the search rule and work formulas. Establishing that every step stays within those bounds for the physical motion remains outside Lean. The earlier fourteen polynomials only apply to a common velocity multiplier.

## Reproducing the coefficient checks

The [coefficient table](data/response_cube.json) and the [independent arithmetic check](data/check_readings.py) are included here. Run this from the root of the repository with Python 3.10 or later. It uses only the standard library.

```sh
python3 -B docs/data/check_readings.py
```

The script checks the file digest, the reference state and pair labels. It adds up the absolute values of 22 linear and 253 quadratic coefficients for each of 14 outputs, and compares every total, constant and real error allowance to the numbers supplied to Lean. For the [inverse problem](Measurements.md#checking-the-numerical-bounds), it computes the 91 inverses by exact rational elimination and checks the reported error multipliers. All comparisons use exact arithmetic. Decimal output is for display.

[Lean checks the sums and the projection onto twelve coordinates](../ThreeBody/ReadingProjection.lean#L16) from the 3,850 integer coefficients. It proves the [forward comparison](../ThreeBody/ReadingForward.lean#L38) given the stated real error estimates, and verifies [all 91 inverse bounds](ReadingTable.md) for the stored quadratic model. The comparison of the JSON file to the Lean integers runs separately.

### How to read the file

The first nine input values are the three positions in body order, with coordinates $`x,y,z`$ for each body. The next nine are the velocities in the same order. The last four are the three masses and gravity. Subtract the listed center to get a displacement vector $`x`$. Each component must have absolute value at most $`2^{-16}`$. The pair indices start at 0.

For each encounter there is a time and a distance. Each is approximated by a separate polynomial

```math
c + \sum_i l_i x_i + \sum_{i\le j} q_{ij} x_i x_j .
```

Read the upper-triangular quadratic terms in row order, starting with $`(0,0),(0,1),\ldots,(0,21),(1,1)`$. Divide all coefficients and error numerators by $`2^{224}`$. The center and radius are already rational numbers. The first value of each pair in `real_error` or `complex_cubic` is a radius exponent $`j`$, meaning $`2^{-j}`$. The second is an integer numerator. The three `errors` entries bound coefficient errors at degrees zero, one and two.

Let $`L`$ and $`Q`$ be the sums of the absolute linear and quadratic coefficients. With $`r=2^{-16}`$ and the stated real error bound $`E`$, every covered reading is within $`Lr+Qr^2+E`$ of $`c`$. Lean proves [this inequality](../ThreeBody/SevenCube.lean#L99) and [checks the fourteen resulting ranges](../ThreeBody/SevenCube.lean#L123). For all values in those ranges, [consecutive times differ by more than three quarters of a unit](../ThreeBody/SevenCube.lean#L139). The distances are positive and below the cutoff, and the fifth pass is the closest. That separation exceeds the margin needed by the [40-bit output test](EncounterBudget.md#why-an-uncertain-sign-can-be-enough).

This is a check of the reported data. Producing the polynomials and proving the stated error bounds for Newtonian motion are separate numerical steps. The [common-multiplier table](#reading-the-exact-data) uses a different polynomial, input parameter and denominator.

## What the numbers say

These time and distance ranges are deliberately wider than the individual polynomial intervals. They enclose every value the formulas allow, including the stated radii. The last two columns describe the original velocities, rounded to six decimals.

| Pass | Pair | Time range | Distance range | Time at $`\lambda=1`$ | Distance at $`\lambda=1`$ |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 1 | B–C | 1.879–1.880 | 0.009–0.010 | 1.879348 | 0.009705 |
| 2 | A–C | 3.024–3.025 | 0.571–0.572 | 3.024215 | 0.571449 |
| 3 | B–C | 3.800–3.801 | 0.061–0.062 | 3.800511 | 0.061151 |
| 4 | A–C | 6.897–6.898 | 0.103–0.104 | 6.897699 | 0.103244 |
| 5 | B–C | 8.759–8.760 | 0.008–0.009 | 8.759772 | 0.008528 |
| 6 | A–C | 9.962–9.963 | 0.461–0.462 | 9.962827 | 0.461677 |
| 7 | B–C | 11.611–11.612 | 0.165–0.166 | 11.611852 | 0.165602 |

The [table theorem](../ThreeBody/SevenTable.lean#L39) proves that the times are strictly ordered, that all distances fall strictly between zero and the cutoff, and that the fifth pass is closest, for every allowed value of every output. For example, its distance is strictly below $`0.009`$ while all others exceed $`0.009`$. [`Seven.nominal`](../ThreeBody/SevenTable.lean#L56) proves that each of the fourteen polynomial intervals at the original input is contained in both reported run intervals. It also checks the six-decimal rounding. [`Seven.compatible`](../ThreeBody/SevenTable.lean#L63) proves the corresponding intersections are nonempty.

### Reading the exact data

In [the integer table](../ThreeBody/SevenData.lean#L196), $`0,1,2`$ stand for A, B and C. The argument is $`x=\lambda/2`$, so the original input is $`x=1/2`$. Each [output](../ThreeBody/SevenArithmetic.lean#L62) gives an integer $`c_0`$, a list $`c_1,\ldots,c_{12}`$, a radius $`r`$, a rounded value in millionths and two boxes. Its formula is

```math
\left| y - 2^{-96}\sum_{j=0}^{12} c_j x^j \right| \le 2^{-96}r .
```

A [box](../ThreeBody/SevenArithmetic.lean#L52) with $`n`$ bits denotes the interval $`[2^{-n}\mathrm{lo},2^{-n}\mathrm{hi}]`$. The two runs report 288-bit and 240-bit boxes, respectively. These are integer data in the repository. Their origin in numerical integrations is outside the Lean proof.

[`Seven.Output.envelope`](../ThreeBody/SevenArithmetic.lean#L96) bounds the contribution of nonconstant terms for all $`|x|\le1`$ by the sum of their absolute coefficients. [`Seven.digits`](../ThreeBody/SevenDigits.lean#L26) checks the input integers using kernel computation. [`Seven.widths`](../ThreeBody/SevenTable.lean#L22) checks that each *recorded* error radius is less than $`2.2\times 10^{-25}`$. That number is the size of the stated error allowance. The much wider ranges in the table include changes as the input varies.

[`Seven.tasks`](../ThreeBody/SevenDigits.lean#L36) counts 168 nonconstant coefficient slots. Evaluating with Horner’s rule takes one multiplication and addition per slot, before scaling and forming the interval endpoints. This cost excludes producing the coefficients, validating the solver and the bit cost of arithmetic.

## What would prove that no encounter was missed?

A close pass can fit entirely between two samples. The solver needs to show where the separation is falling or rising throughout each step. Here is the rule formalized in [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100).

1. Use a [continuous, strictly increasing clock](../ThreeBody/SevenClock.lean#L14) that reaches the end of the requested time range. Local minima are preserved under this change of time.
2. In each [proposed time bracket](../ThreeBody/SevenMinimum.lean#L16), write the derivative of separation as $`k g`$ with $`k>0`$. Show that $`g`$ changes from negative to positive and that its derivative is at least some $`m>0`$ throughout the interior. [`Seven.Bracket.one_minimum`](../ThreeBody/SevenMinimum.lean#L87) proves exactly one minimum occurs there.
3. Check an estimated zero $`z`$ with $`|g(z)|\le R`$. The true zero is within $`R/m`$ of $`z`$ by [`Seven.Bracket.residual`](../ThreeBody/SevenMinimum.lean#L93). For an output whose derivative has magnitude at most $`C`$, add $`CR/m`$ to the approximation error at $`z`$. [`Seven.Approx.contains`](../ThreeBody/SevenClock.lean#L98) checks this bound.
4. For every pair and every other point within the time and distance limits, rule out a minimum using a nonzero derivative or strictly falling separation immediately to the right. This includes boundaries between steps.

This argument assumes [a complete cover](../ThreeBody/SevenCount.lean#L45). Given one, [`Seven.Cover.exhaustive`](../ThreeBody/SevenCount.lean#L73) identifies all the minima and [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100) proves there are seven. This approach in a changed clock still needs validated estimates. The [full speed-range proof](Ribbon.md) works directly with physical time.
