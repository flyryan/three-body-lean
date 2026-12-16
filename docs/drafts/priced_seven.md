# Allocating a budget for seven encounters

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../EncounterBudget.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

See the [conditional Lean result](../EncounterBudget.md) for the exact scan hypotheses. A family calculation is required before pricing individual runs.

<details>
<summary>Definitions and results used below</summary>

* [Multiplying all three velocities by one number](seven_response.md)

</details>

Consider the benchmark with $`G=1`$, masses $`(3,4,5)`$ and the spatial positions and velocities in the seven-response formula. Use the original units. Let **every** position component, velocity component, mass and $`G`$ vary independently from these values by at most

```math
                          R=2^{-16}=0.0000152587890625 .
```

These are 22 independent real inputs. For instance the perturbation can reverse the small in-plane velocities, and move the starting triangle out of its original plane. Keep the same physical observation interval $`(0,12)`$ and cutoff $`3/5`$.

**Uniform preflight theorem.** Every input in this closed box has exactly seven strict pair-distance minima below the cutoff. The same pairs occur in the same order, with no equality at the cutoff. A fresh calculation from **any** rational point of the box can declare its work allocation before following the motion and is guaranteed to find and enclose all seven to any chosen positive binary precision $`b`$. Put

```math
 \begin{gathered}
     B=\max(b,40),\quad N=\lceil(B+164)/3\rceil,\quad
     P=3N+\lceil\log_2(N+1)\rceil+80,\\ \text{cells}=864,\qquad \Delta s=1/12,\qquad
     \text{product terms}=864\cdot397 (N+1)(N+2)/2,\\ \text{state evaluations}\ \le 865+7(B+7).
 \end{gathered}                                                      \tag{Z1}
```

Use degree $`N`$, $`P`$ fractional bits and dyadic output intervals of width $`2^{-B}`$. The [point solver](../../checks/src/priced_seven.py) implements this for $`1\le b\le5900`$ to fit fixed backend limits. The formulas with arbitrary-size loop indices have no such precision limit. The allocation is polynomial in $`b`$ in bit work, apart from reading and converting the given rationals whose own bit lengths must also be charged.

For example $`b=40`$ gives degree 68, 291 fractional bits, 828,364,320 scalar convolution terms and at most 1,194 state evaluations, for widths below $`10^{-12}`$. Only input-box membership is tested before the allocation. **The scope of the guarantee matters.** A uniform dynamical proof is computed once on the whole box. It uses a nominal motion and solves variation equations. The point algorithm reads neither these trajectories nor any event locations, trajectory coefficients, root estimates, launch sensitivities or event tables. It searches from the starting tuple. A proof of the price and the count using only static invariants, before computing even a reference family, remains a different question.

## Two independent uses of the family proof

The verification (`verify_priced_seven.py`) uses the signed second-order enclosure on 144 reference cells of width $`1/2`$ in simultaneous time, with nominal degree 68, 224 fractional bits and two pieces for the reference Jacobian. The parameter calculation uses 128 fractional bits, degree 14 in cell time and all 22 first and 253 quadratic input terms. It uses the outer parameter scale $`2^{-14}`$ and tests the scale reduced by $`2^{-2}`$. No event locations are given to this computation.

First the full geometry test on this family, with 438 inspections and 58 point probes, certifies exactly seven qualifying minima. Subdivide each reference cell into six equal parts. For each event there is a small cell with opposite strict radial signs at the ends, both times strictly inside the observation interval and both distances below the cutoff. The tests at its ends stay strict on increasing each coordinate enclosure, including the ten frozen coefficients of the augmented flow, by $`2^{-22}`$ in each direction. On each such cell the derivative of the signed radial polynomial $`g_i=r_i'/(2a^2 d_i)`$ is larger than $`2^{-12}`$. Both the physical clock rate and the absolute gap rate are below 16. The actual check has the following margins. Cell numbers start at zero and are given only for audit.

| Cell | Pair | Lower bound on $`g_i'`$ |
|--:|:--|--:|
| 95 | 1,2 | 0.03496 |
| 201 | 0,2 | 0.01805 |
| 288 | 1,2 | 0.03474 |
| 461 | 0,2 | 0.02197 |
| 594 | 1,2 | 0.03712 |
| 700 | 0,2 | 0.01534 |
| 819 | 1,2 | 0.02408 |

Separately we verify that the point calculation has the claimed accuracy on **all** 864 cells. We give details because an error budget obtained on a single solution need not work after a change of the data.

## A uniform norm on all predictor polynomials

Use the 39-variable system with the nine coefficients and the clock scale added as constant coordinates. Its graph has 934 nodes including the inputs, of which 397 multiply two series. The remaining operations are additions, constants and scalings by fixed integers. Write the time fraction in the small cell as $`z`$. The predictor $`X`$ is formed by the ordinary degree-by-degree recurrence with step $`w=1/12`$, multiplying series by exact integer convolution with one floor per coefficient and integrating with one truncation towards zero. It adds a cell's final coefficients exactly to obtain the next starting values. No interval widening or Jacobian evaluation is needed in the runtime recurrence.

Use the norm $`\sum_k |x_k|\rho^k`$ for $`\rho=8`$. The combined cost of rounding at a multiplication or at a state integration, summed over all coefficients retained at that operation, is at most

```math
                  (N+1)\rho^N2^{-P}\le 2^{-80}=\epsilon .
```

This holds also for integration, since the output degree still does not exceed $`N`$. For the ordinary unweighted norm the same bound has the additional factor $`\rho^{-N}`$.

The [norm verifier](../../checks/src/cell_budget.hpp) uses the family enclosure at the start of each small cell enlarged in every entry by $`2^{-22}`$. Assume for the moment that the runtime starting point lies there. Through degree $`p=16`$ compute boxes for the weighted coefficients $`x_k\rho^k`$ by using $`\rho w=2/3`$ as step and allowing $`\epsilon`$ **per coefficient** at every rounded operation. Interval arithmetic at 112 fractional bits is used for the bounds. For each node let $`b`$ denote the sum of the $`p+1`$ upper magnitude bounds. To bound the sum $`t`$ at degrees $`p+1`$ through $`N`$, add the two input tail bounds at an addition, use the absolute multiplier and an extra $`\epsilon`$ at a scaling, and at a product use

```math
     t_{xy}\le\epsilon+
      \sum_{\substack{0\le i,j\le p\\i+j>p}} b_{x,i}b_{y,j}
                   +b_x t_y+b_y t_x+t_x t_y ,
```

where $`b_{x,i}`$ is the individual coefficient bound. At a state input use trial tail bounds $`t_i`$. Verify after the graph pass that for every field output

```math
         \epsilon+\frac{\rho w}{p+1}
           (b_{\Phi_i,p}+t_{\Phi_i})\le t_i .
```

This closes by induction on the requested degree. The coefficient at the next degree uses only graph coefficients already bounded, and the tail sum through that next degree uses these same prefix bounds. The procedure needs no assumption about an uncomputed coefficient or the eventual value of $`N`$.

The maximum $`b+t`$ is below 64. The full untruncated graph applied to the stored state polynomials also has norm below 64 at every node, verified by positive sums and products starting from the input norms. For the discrepancy of the graph through degree $`N`$, at a product use

```math
                  u_{xy}=\epsilon+(b_x+t_x)u_y+(b_y+t_y)u_x+u_xu_y
```

with zero input error, summation at additions and the corresponding scaling rule. Every $`u`$ is below $`2^{10}\epsilon`$. In the unweighted norm the errors through degree $`N`$ are bounded by $`u\rho^{-N}`$ by the same induction, since the local rounding terms allow this improvement. Projection of products onto a coefficient prefix is causal. Consequently

```math
  \int_0^1 |X'_i(z)-w\Phi_i(X(z))|\,dz
   \le \big[64w+w2^{10}\epsilon+\epsilon\big]\rho^{-N}
   <2^8\rho^{-N}.
```

The first term covers degree $`N`$ and above in the exact field. For the integration rounding, a coefficient error $`a`$ at any positive degree $`k`$ contributes at most $`|a|`$, because $`\int_0^1 kz^{k-1}dz=1`$. This integral estimate bounds the accumulated forcing on every prefix for arbitrarily large $`N`$.

## Global growth, signs and accuracy

The initialization is checked with directed algebraic operations. All lifts use the first Hopf chart on each edge. Both maximizing indices and the energy sign are separated throughout this cube. Lower-precision outer intervals contain all higher-precision evaluations by nested dyadic rounding. Alongside each outer interval a scalar tracks the width of a **single** interval evaluation in units of the last place. For multiplication propagate $`|x|w_y+|y|w_x+2`$ with upper magnitudes, for reciprocal $`|1/x|^2w_x+2`$, for a positive square root $`w_x/(2\inf\sqrt x)+2`$, rounding up. The branches in the algebraic formula are fixed. The largest resulting initial width bound is 174 units. In particular the midpoint initialization costs less than $`2^8\rho^{-N}`$.

On each whole small cell take the certified real state box from the family calculation, enlarge by $`2^{-22}`$ and use interval automatic differentiation to obtain $`A_j\ge w|D\Phi|`$ there. A midpoint treatment of the box in the code can enlarge it by one additional last place. The recurrence on nonnegative vectors

```math
              u_0=\boldsymbol 1,\qquad
              u_{j+1}=\exp(A_j)(u_j+\boldsymbol 1)
```

is evaluated with upward rounding by the exponential test of the all-pairs solver. The largest final entry is below $`2^{120}`$. Entries are nondecreasing. By the integral equation the error throughout each cell is bounded by $`2^8\rho^{-N}u_{j+1}`$. A first-exit argument closes both the real guard and the assumption on the starting point in the norm test, since the resulting maximum is

```math
                    2^{128-3N}\le 2^{-B-36}.
```

Horner evaluation adds at most $`(N+1)2^{-P}`$, so use radius $`\eta=2^{-B-34}`$ at every readout. The comparison here is between the rounded point calculation and the exact trajectory of that input, even though the enclosures used in the proof refer to the whole family.

Test the three signed radial polynomials on every small cell at both endpoints. Accept only strict negative-to-positive crossings with both endpoint times inside $`(0,12)`$ and both endpoint gaps below $`3/5`$. Every such cell must contain a qualifying strict minimum, by analyticity and the derivative signs. Seven specified distinct cells are guaranteed by the family margins. There can be no additional accepted cells since the complete family test counted seven. During bisection on each accepted cell all intervals for $`g_i`$, time and gap have width at most $`2^{10}\eta`$. This is checked by the same interval-width propagation on the enlarged real tubes, starting with width $`2\eta`$ for each state entry.

If the radial interval at a midpoint contains zero, that midpoint is within $`2^{12}2^{10}\eta`$ in transformed time of the true root by the slope test. The resulting readout error, including the point interval width and the factor 16 on time and gap rates, is much less than $`2^{-B-1}`$. Otherwise each strict sign halves the window. After $`B+6`$ halvings the bound from its remaining length and the same speed estimate is also below $`2^{-B-1}`$ including evaluation error. The family proof also checks that successive event-time windows are separated by at least $`2^{-39}`$. This exceeds the sum of the two strict errors about the midpoint readouts plus the two output half-widths, even for $`B=40`$. The solver therefore always returns the stated widths and passes its final ordering check.

For (Z1) the products count the full convolution loops through degree $`N`$, including at the last degree. Further work consists of $`O(934(N+1))`$ other scalar operations per cell, readout by 39 Horner polynomials of degree $`N`$ per point and a fixed number of interval operations per pair and point. The peak integers for the series have $`P+O(1)`$ bits by the norm bounds, and accumulators at most $`2P+O(\log(N+1))`$ bits. Bisection offsets have $`O(B)`$ bits. The controls include a time weight too large to pass the uniform test, a violation of each of the 22 starting bounds, and comparisons of the 14 outputs of three point runs at 40, 60 and 96 bits with a separately enclosed mesh using the physical inputs.
