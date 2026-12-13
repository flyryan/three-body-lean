# How much work would seven close passes take?

[The seven-pass experiment](Seven.md) · [Proof index](ProofIndex.md) · [Run Lean](Verification.md)

Suppose a calculation has to find every close pass during twelve units of time. Can we choose the amount of work before following the bodies?

**For one proposed method, Lean checks the arithmetic and the search rule.** Applying that guarantee to the actual motions still requires a separate proof of the numerical bounds over the [22 input intervals](Seven.md#independent-changes-to-the-inputs). The proposal uses one calculation for the whole range to justify the budget for subsequent runs at individual inputs.

There is a [separate guarantee for a single position forecast](Plan.md) when angular momentum is nonzero. It needs no information from the trajectory. Finding all close passes requires checking the whole interval between the start and the forecast time.

## What the numbers mean

A target of 40 bits asks for time and distance intervals narrower than a trillionth of a unit. In the proposed method, the solver changes the clock so it can take short steps in physical time near a close encounter. It divides the new time interval into 864 equal parts. Each part is called a *cell*.

**At 40 bits the plan calls for 828,364,320 coefficient products and at most 1,194 state evaluations.**

* **Step size and precision.** Each step covers $`1/12`$ of a unit in the changed clock. The method uses polynomials through degree 68 and keeps 291 digits after the binary point.
* **Products.** Each of the 864 steps involves 397 polynomial multiplications. The total counts the individual pairs of coefficients multiplied together.
* **Evaluations.** Adjacent steps share endpoints. The method checks the state at 865 endpoints and at most 47 additional midpoints for each of the seven passes.
* **Accuracy.** Each reported time or distance lies in an interval of width $`2^{-40}`$, about $`9.1\times10^{-13}`$ of a unit, provided the bounds below hold.

The [numerical values](../ThreeBody/SevenPlan.lean#L66) and the [coefficient count](../ThreeBody/SevenPlan.lean#L55) are exact. The [combined theorem](../ThreeBody/SevenOutput.lean#L64) is conditional on the [scan assumptions](../ThreeBody/SevenScan.lean#L31). The count excludes preparing and checking the bounds for the whole range, reading the input, additions and other operations. The cost of multiplying two integers depends on their sizes. These counts alone cannot predict the running time.

## Why an uncertain sign can be enough

During a close pass, the distance first decreases and then increases. A signed quantity $`g`$ has the same sign as the rate of change of distance. Its zero marks the minimum when it increases through zero.

At a midpoint the solver returns an interval containing $`g`$. A strictly negative interval keeps the right half. A strictly positive interval keeps the left half. **If the interval contains zero, the solver can stop** provided the interval is narrow and $`g`$ increases fast enough. For example, if the slope is at least $`m>0`$ and $`|g|`$ at the midpoint is at most $`R`$, the zero is at most $`R/m`$ away. This covers a zero that lies exactly at the midpoint.

The [search rule](../ThreeBody/SevenBisect.lean#L25) records the number of probes. Lean proves the [two possible stopping conditions](../ThreeBody/SevenBisect.lean#L37) and the [resulting error bounds](../ThreeBody/SevenRefine.lean#L66). For a requested precision of $`b`$ bits put $`B=\max(b,40)`$. The proof uses these assumptions on each selected cell.

* The true signed rate goes from negative to positive with derivative at least $`2^{-12}`$ throughout the interior. Each computed rate interval contains its true value and has width at most $`2^{10}\eta`$, with $`\eta=2^{-B-34}`$.
* The physical time and distance each change at a rate of at most 16 in the new clock. The error in each reported center at the chosen probe is at most $`2^{10}\eta`$.

After $`B+6`$ halvings, even a starting length of one has fallen to $`2^{-B}/64`$. An ambiguous sign gives at least this much accuracy by the slope bound. Moving from the chosen probe to the true minimum changes either reading by at most $`16\cdot 2^{-B}/64`$. Adding the error at the probe still gives [strictly less than half the requested width](../ThreeBody/SevenRefine.lean#L54).

The [integer midpoint](../ThreeBody/SevenOutput.lean#L18) of a measured interval inherits its width as a bound on error. The [output endpoints](../ThreeBody/SevenOutput.lean#L35) use a radius of exactly $`2^{-B-1}`$. A final [separation check](../ThreeBody/SevenOutput.lean#L49) shows that a true gap of at least $`2\cdot 2^{-B}`$ between events suffices to keep their returned time intervals disjoint.

## How the whole scan fits together

The proof uses arbitrary distance functions and a strictly increasing physical clock reaching the end of the experiment. The input to [`Seven.Plan.Scan`](../ThreeBody/SevenScan.lean#L31) has to establish all of the following.

1. Seven designated cells occur in increasing order, one for each listed pair in the experiment. The endpoint test accepts them. Each meets the [slope and measurement conditions](../ThreeBody/SevenRefine.lean#L20) and supplies bounds for both time and distance.
2. For **every** accepted pair and cell, the true distance is continuous, the endpoint derivatives have opposite signs in the correct order, the time limits hold and the left-hand distance is below $`0.6`$. This [forces an interior local minimum](../ThreeBody/SevenGrid.lean#L79).
3. For **every** allowed pair and every time in range below the cutoff, either a sign argument rules out a local minimum or the point lies in one of the designated intervals for that pair. This is the main completeness requirement.

Given these checks, there can be [no extra accepted cells](../ThreeBody/SevenScan.lean#L50). Lean proves [exactly seven qualifying events](../ThreeBody/SevenScan.lean#L119), [ordered times with both readings at each event](../ThreeBody/SevenScan.lean#L81) and [the probe limit](../ThreeBody/SevenScan.lean#L71). This argument is independent of the fourteen polynomials for a common velocity multiplier.

## How precision changes the work

The planned degree and fractional precision are

```math
N=\left\lceil\frac{B+164}{3}\right\rceil,\qquad
P=3N+\lfloor\log_2 N\rfloor+1+80 .
```

A product of two power series needs $`j+1`$ terms for coefficient $`j`$. Adding these counts through degree $`N`$ gives

```math
864\cdot397\frac{(N+1)(N+2)}2
```

product terms. The probe limit is $`865+7(B+7)`$. The [quadratic and linear bounds](../ThreeBody/SevenPlan.lean#L72) concern these two operation counts. They assume the specified 864-cell grid and arithmetic with 397 series products per cell.

For errors measured with coefficient weights $`8^j`$, Lean checks [the roundoff allowance](../ThreeBody/SevenAccuracy.lean#L16) $`(N+1)8^N 2^{-P}\le 2^{-80}`$. It also checks [rounding down to a binary grid during polynomial evaluation](../ThreeBody/SevenAccuracy.lean#L61). If the unrounded prediction is within $`2^8\,8^{-N}2^{120}`$ of the true value, the [rounded result](../ThreeBody/SevenAccuracy.lean#L73) is within $`\eta`$. Establishing that prediction error requires a bound on how errors grow through all 864 cells.

## What remains outside Lean

The current proof does not construct a [`Seven.Plan.Scan`](../ThreeBody/SevenScan.lean#L31) from the masses, gravity, initial positions and velocities. That would require checking the transformed equations, the numerical bounds and error propagation over the entire input range, every endpoint acceptance and exclusion, and the link to the implementation. In particular, the signed-rate, slope and readout estimates are inputs to the theorem.

The [nonzero angular momentum result](Seven.md#independent-changes-to-the-inputs) is different. It follows directly from the 22 input intervals. It rules out a triple collision without counting the close passes.
