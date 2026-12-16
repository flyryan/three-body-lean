# Multiplying all three velocities by one number

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [V1 · The componentwise exponential bound](global_enclosures.md#a-polynomial-certificate-for-each-step)

</details>

Let $`G=1`$, $`(m_0,m_1,m_2)=(3,4,5)`$ and set

```math
\begin{split}
 Q&=((1,3,0),(-2,-1,0),(1,-1,0)),\\ V&=((10^{-6},0,10^{-3}),(-3/(4\cdot10^6),0,-2\cdot10^{-3}),(0,0,10^{-3})).
\end{split}
```

Start from $`(Q,\lambda V)`$ for **any real $`-2\le\lambda\le2`$**. Count strict pair-distance minima with distance below $`3/5`$ and physical time in $`(0,12)`$. The interacting spatial example has $`\lambda=1`$. The center of the family, $`\lambda=0`$, is a planar release from rest.

**Uniform result.** There are exactly seven such minima throughout the interval. Their order and participating pairs are constant. Fourteen polynomials of degree at most 12 enclose all the times and distances as functions of the single input $`x=\lambda/2`$. The absolute error in any one value is below $`2.2\times10^{-25}`$ in these units. The table (`seven_response.json`) lists integer coefficients in increasing order and an integer error radius for each output. Divide everything by $`2^{96}`$. The evaluator (`seven_response.py`) uses rational arithmetic. Its printed decimal approximations are shorter than its returned enclosures.

| Pair | Time at $`\lambda=1`$ | Minimum distance |
|:--|--:|--:|
| $`1,2`$ | 1.879347915762 | 0.009704654227 |
| $`0,2`$ | 3.024215135679 | 0.571448962833 |
| $`1,2`$ | 3.800511468036 | 0.061151195568 |
| $`0,2`$ | 6.897698624372 | 0.103244195386 |
| $`1,2`$ | 8.759772415140 | 0.008528457157 |
| $`0,2`$ | 9.962826678564 | 0.461677399589 |
| $`1,2`$ | 11.611852256087 | 0.165601587256 |

There is a precise advance cost **after** the uniform proof. For any member of the family use 14 Horner evaluations, 168 multiplications and 168 additions, plus input conversion, scaling and the two endpoints per answer. With $`x=p/q`$, $`q>0`$, $`|p|\le q`$, after $`j`$ Horner stages each denominator divides $`q^j`$ before the final dyadic scaling. Numerators are bounded in absolute value by $`q^j`$ times the absolute coefficient sum. Thus this is also a practical bit bound. A given tuple can be checked by ten Gram entries of its two position differences and two velocity differences. In the evaluator the amplitude is recovered from their first mixed product, which is nonzero in the template. Equality of Gram matrices suffices because the induced isometry of spans extends orthogonally. This includes arbitrary translations, boosts, rotations and reflections. With length and time scales $`s,t>0`$, multiply positions by $`s`$, velocities by $`s/t`$, masses by any common factor $`c>0`$, and use $`G=s^3/(ct^2)`$. The time and distance outputs and their cutoffs scale by $`t`$ and $`s`$ respectively.

The proof computes a function of time and a launch parameter over a whole set. It costs substantial work once. It uses no interpolation, sampled spatial trajectory or supplied windows of close approaches. It **does** use dynamical information obtained by solving the family equations, including the central planar motion. This leaves open the stronger request for a practical certificate of success for the interacting case derived without following any trajectory or family.

## Certifying the two-variable series

We give the method underlying the proof program (`verify_seven_response.py`), parameter routines (`global_family.py`) and [integer convolution code](../../checks/src/global_family.hpp). All powers have integer exponents. Let $`z`$ denote fraction of a transformed-time cell, $`0\le z\le1`$, with step $`w>0`$. Use the whole parameter interval $`|x|\le1`$ on every cell.

Initial positions and the scale $`a`$ in the simultaneous flow are constant. Energy has the form $`E=E_0+(E_1-E_0)x^2`$ with $`E_1<0`$, and the unnormalized momenta are linear in $`x`$. Thus the velocity normalization factor is $`h_0(1+c_0 x^2)^{-1/2}`$ where $`c_0=(h_0/h_1)^2-1`$. Subscripts 0 and 1 refer to the coefficients at $`x=0,1`$ of the initial lift, with no evolution. The test verifies $`|c_0|<1`$. The binomial series for $`h`$ and the normalized momenta, and the geometric series for $`e`$ and $`f=-e`$, have tails bounded by the first omitted term divided by $`1-|c_0|`$. Interval coefficients are replaced by dyadic midpoints, adding all radii and the tail to the uniform initial error.

Give the monomial $`z^i x^j`$ weight $`i+3j`$ and truncate at weight $`n`$. The graph recurrence for a trial solution sets the coefficient $`(i+1,j)`$ to a rounded version of $`w\Phi(P)_{ij}/(i+1)`$. The zero-time coefficients come from the preceding endpoint, by adding along fixed $`j`$ at $`z=1`$. To bound the defect, take the absolute coefficient sum over both indices. For each product the omitted terms are bounded by multiplying the sums of magnitudes at each pair of weights whose sum exceeds $`n`$. Round each retained coefficient once, charging at most one unit per retained monomial. Use the same node-error propagation as in the single-variable certificate. The residual includes every time-derivative coefficient mismatch and **all** weight-$`n`$ terms of the vector field, times $`|w|`$. For each power of $`z`$ the nonconstant parameter coefficients widen the coefficient interval by their absolute sum. Thus the guard Jacobian and the componentwise exponential bound (V1) apply to every member at once. Projection to a shorter stored polynomial charges the exact absolute sum of discarded terms to that cell alone. Propagation itself uses all coefficients.

With these uniform bounds, check the full cell list and every pair as in the event test. For an uncertain sign at a single $`z`$, retain parameter coefficients through degree 12 in the radial polynomial and enclose the omitted part in a scalar radius. Intersect the two bounds. This prevents loss of a root near a cell boundary due to treating dependent coordinates independently. All exclusions remain strict. The checked outputs on the two grids were

| Cells | Step | Bits | Weight | Guard parts | Geometry tests | Root probes |
|:--|:--|--:|--:|--:|--:|--:|
| 144 | $`1/2`$ | 300 | 90 | 4 | 438 | 53 |
| 180 | $`2/5`$ | 298 | 77 | 3 | 548 | 53 |

The proof uses guard $`2^{-20}`$, and for readout retains weight at most 56 and parameter degree at most 18. There are no supplied event indices. Coverage is proved past time 12 and the signed enclosures certify exactly one relevant minimum in each selected bracket and no others. Root probes include the two ends and up to five bisections per monotone bracket.

## Eliminating the time variable

Let $`g_i`$ be the checked radial polynomial, with $`d g_i/ds\ge m>0`$ on a bracket. Seek a degree-12 polynomial $`Z(x)`$ in the cell fraction. Use the root at $`x=0`$ of the approximate trajectory and solve successive scalar linear coefficient equations to reduce the residual. This is a proposal only. Check $`Z([-1,1])`$ belongs to the bracket. Compose the cell polynomial and all errors with $`Z`$ by Horner in $`z`$, keeping ordinary polynomials in $`x`$ and absolute remainders. For products use the signed convolution at each degree, adding the absolute sum of terms over degree 12, the rounding error and the two operand-error contributions. If the resulting bound for $`|g_i|`$ is $`R`$, the actual minimum lies within **transformed time** $`R/m`$ of the proposed parameter, by the mean value theorem. In cell fractions use $`R/(wm)`$. For the physical clock and the distance add $`(R/m)\sup |dt/ds|`$ and $`(R/m)\sup |dr_i/ds|`$ to their respective composition remainders. Round the output coefficients to 96 fractional bits, adding the absolute sum of the changes to the output radius.

The 144-cell proof gives the stated table. A separate 180-cell proof gives errors below $`2.2\times10^{-23}`$. For each corresponding output the sum of the absolute coefficient differences is at most the sum of the error radii, a check of overlap over the entire interval. The proof program also compares five fresh integrations at $`\lambda=-2,-2/3,0,1,2`$, checks a scaled and rotated example, rejects out-of-family inputs, and checks the original case against the switched single-pair proof. These sampled comparisons test the implementation. The interval-wide conclusion follows from the residual and root inequalities.
