# Checking a path in physical time

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The original verifier `verify_cartesian_steps.py` is outside this repository. A [separate check of the seven passes](../../checks/README.md#following-the-orbit-to-time-12) is available here.

<details>
<summary>Definitions and results used below</summary>

* [BM · How far can we compute before a lineup?](regular_windows.md)

</details>

This solver works directly with three positions in space and the Newton forces. It offers an independent check of the boundary computations and of the regularized equations. No coordinate transformation, fitted force or time inversion is needed. It requires a positive lower bound on all distances on each accepted step. The method can approach a singular end and give a conditional bound there. For passage through a binary we use the regularized solver.

## A scalar check for each inverse cube

Let $`h>0`$ be the proposed physical step length and $`z\in[0,1]`$ its local variable. Let $`P_i(z)`$ be three vector polynomials approximating positions. The checker makes no assumption on how they were obtained. On each pair put

```math
       R_{ij}=(P_i-P_j)\cdot(P_i-P_j)
```

and take a real polynomial $`W_{ij}`$ for $`R_{ij}^{-3/2}`$. The step implementation (`cartesian_steps.py`) uses integer coefficients with a common scale. It takes $`P_i`$ of degree at most $`n`$ and $`W_{ij}`$ of degree at most $`n-2`$. To build a proposal one can equate coefficients in

```math
      P_i''=h^2\sum_{j\ne i} Gm_j(P_j-P_i)W_{ij},
              \qquad 2R W'+3R'W=0 .
```

In particular $`2kR_0 W_k=-\sum_{j=1}^k(2k+j)R_j W_{k-j}`$. This recurrence is rounded. The following checks are done on the resulting polynomials themselves, with products through their full degrees.

For a scalar polynomial use $`\|p\|_1`$ for the sum of absolute coefficients. In the single-pair notation take

```math
  0 < b\le \sqrt{R(0)-\|R-R(0)\|_1},
  \qquad B\ge\sqrt{\|R\|_1},\quad W(0)>0 .
```

The interval test

```math
  |W R^{3/2}-1|\le
       |W(0)^2 R(0)^3-1|+\tfrac B2\|2R W'+3R'W\|_1
                    =:\epsilon                                      \tag{BQ1}
```

follows by bounding the initial error and integrating the derivative. Thus the Euclidean error of the vector $`(P_j-P_i)W`$ relative to the exact force vector at the trial positions is at most $`\epsilon/b^2`$ in absolute magnitude. Restore the pair subscripts on $`b,\epsilon`$. For a vector polynomial sum the coefficient norms of its coordinates. Define

```math
 \begin{split}
 r&\ge \max_i\left[
   \left\|P_i''-h^2\sum_{j\ne i}Gm_j(P_j-P_i) W_{ij}\right\|_1
                       +h^2\sum_{j\ne i}Gm_j\epsilon_{ij}/b_{ij}^2
                       \right],\\ L&\ge 4h^2\max_i\sum_{j\ne i}\frac{Gm_j}{(31 b_{ij}/32)^3}.
 \end{split}                                                       \tag{BQ2}
```

These two bounds control the force defect and the Lipschitz constant for the normalized position equation in the following test.

## An ordinary step and an endpoint estimate

**Proposed theorem BQ.** Measure position and physical velocity errors in the maximum over bodies of the Euclidean norms. Let $`p,u`$ bound the respective initial errors against $`P(0),P'(0)/h`$, including any rounding in these coefficients. Require

```math
    L\le\tfrac12,\qquad
    \frac{p+hu+r/2}{1-L/2}\le A<\min_{ij} b_{ij}/64 .
```

Then the Newton flow exists throughout the step for every allowed starting state, all distances are at least $`b_{ij}-2A`$, and the two errors throughout the step are bounded by

```math
                         A,\qquad u+(r+L A)/h .                   \tag{BQ3}
```

Indeed, until a first contact with the position error boundary at $`\min b_{ij}/64`$, each relative displacement varies from its trial value by at most $`\min b_{ij}/32`$. The derivative of the gravitational vector has operator norm twice the inverse cube of distance. Allowing both bodies to move gives the factor four in (BQ2), valid throughout the segment joining the trial and the true positions. With $`a`$ the maximum error so far, integrate the acceleration error twice in $`z`$ to get $`a\le p+hu+(r+La)/2`$. This excludes first contact, and integration once gives the velocity bound. Continuation at any earlier maximal time is possible since both positions and velocities stay bounded and the distances stay positive. This proves (BQ3). $`\square`$

The code stores both outward error bounds at the end of the step, treating them as valid on the whole step. Each step may choose a new dyadic scale in time. The step proposal restricts $`h|v_i-v_j|/r_{ij}`$ and $`h\sqrt{G(m_i+m_j)/r_{ij}^3}`$ using the present center data, as suggested by the proof of Theorem BM. It also halves on a failed residual test. The implementation has finite limits on subdivision and cell count, and may return an unresolved result at a given precision.

There is an additional bound when the promise of Theorem BM is supplied. Suppose a checked prefix ends at $`t>0`$ and the desired end is $`T\ge t`$. Use ordinary centered $`I,D=\dot I/2,E`$. By the upper Riccati estimate $`D(s)\le I(s)/s`$ and $`I(s)/s^2`$ is nonincreasing. Consequently for the **whole** remaining interval

```math
              \int_t^T K(s)\,ds\le
                 \frac{T I(t)}{t^2}-D(t)-E(T-t)=:C_t .           \tag{BQ4}
```

Use the virial identity up to each earlier time, then take the limit. Each body lies within $`\sqrt{2C_t(T-t)/m_i}`$ of its position at $`t`$ translated with the center. In the conditional tail calculation (`cartesian_steps.py`) the prefix alone covers every input in its velocity boxes. The conclusion (BQ4) applies to the members satisfying the promise. Containment in a small velocity box is insufficient to establish it.

## Finding all strict minima below a cutoff

For each relative vector $`x`$ and velocity $`v`$ form

```math
                    f=x\cdot v,\qquad f'=|v|^2+x\cdot a ,
```

where $`a`$ is the relative physical acceleration evaluated from the positions. The event checker (`cartesian_minima.py`) uses interval evaluation on closed cells and their subdivisions. It can discard a piece if the distance is at least the cutoff, $`f`$ has strict sign, or $`f'`$ is strictly negative. If the whole distance interval is below the cutoff and $`f'`$ is strictly positive, mark the piece for that pair. All other cases require subdivision or an unresolved result. The cutoff can be omitted to ask for all pair minima.

Join adjacent marked pieces of the same pair. On an increasing block whose outer signs go from strictly negative to strictly positive there is exactly one minimum. Strict positivity on the left or strict negativity on the right excludes such a minimum. An unresolved boundary sign requires more precision or a separate test. This handles a zero at an **internal** grid vertex. Only interior minima are requested. At a trial midpoint $`m`$ with $`f(m)\in[a,b]`$ straddling zero and $`f'\ge c>0`$ throughout the block, a valid subinterval for the root is

```math
                          [m-b/c,m-a/c]
```

intersected with the previous bracket. Stop only when both time and distance widths meet the request. A flat minimum can prevent completion.

## Cross-checks

For the unequal masses $`3,4,5`$ and the right triangle of the direct history test, prescribe time one and $`G=1`$. The direct action calculation with degree 48 and 304 finite cells gives a uniform approximation error below $`3.5\cdot10^{-34}`$ per coordinate. Its launch enclosures are the sole velocity input to a Cartesian solve. At fractions $`1-2^{-k}`$ for $`0\le k\le46`$, both position and velocity component intervals overlap with the action calculation. The 230 Cartesian steps give a final ordinary position error below $`3\cdot10^{-25}`$ and velocity error below $`10^{-11}`$. The conditional box (BQ4) has width below $`6\cdot10^{-9}`$ in every component through the exact end and contains the collision point. The direct theorem supplies the required promise for the selected exact launch.

For the spatial seven-encounter input (`seven.json`) the calculation uses degree 90 and 450 fractional bits. It takes 749 ordinary steps through physical time 12. It finds exactly seven strict interior minima of distance below $`3/5`$, with the closest at the fifth pass. Every reported event time and distance and every final position and velocity coordinate has interval width below $`10^{-16}`$. Reproduction includes comparison with two full regularized runs and 51 rational probes of the polynomial defect, together with damaged input controls. The 749 is an **observed** count. The uniform work guarantee on an input box is for the separate fixed schedule.

The verifier (`verify_cartesian_steps.py`) reads both comparison records after computing the answer. Run **python3 -S** on that script with the **--seven** flag to reproduce the spatial benchmark with only the standard library. For the action cross-check use **python3** in the research environment with the **--collapse** flag.
