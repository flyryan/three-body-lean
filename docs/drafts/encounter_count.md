# Counting strict close approaches

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [BE · A prediction algorithm with error bounds](prediction.md)

</details>

Fix a labeled pair, a positive cutoff $`c`$ and a time interval. An encounter means a **strict local minimum** of the pair distance in the open interval, with value **strictly below** $`c`$. An isolated binary is included. For three pairs we count each qualifying pair separately, even in a tie. Neither uniform sampling of the motion nor unconditional counting of sign changes of tabulated derivatives implements this definition.

## A robust finite search

Take the forward request $`(0,H)`$ of Theorem BE, with $`H`$ strictly inside the lifetime. Use simultaneous time $`s`$ and let $`r_i`$ be a physical edge length. Define the signed radial polynomial $`g_i`$ by $`r_i'=2a^2d_i g_i`$ in the notation of the normalized flow. Explicitly,

```math
 g_i=2\rho_j\rho_k U_i\cdot V_i+
       2Q(U_i)\cdot(g_{ij}\rho_k Z_j+g_{ik}\rho_j Z_k).
```

The derivative $`g_i'`$ is along the same polynomial flow. In particular at an active binary $`g_i=0`$ and $`g_i'>0`$ by the nonzero derivative of $`U_i`$. Put $`s_H=t^{-1}(H)`$ and

```math
 \begin{split}
  L_i(s)&=\min(g_i',\ t,\ H-t,\ c-r_i),\\ M_i(s)&=\max(t-H,\ r_i-c,\ |g_i|,\ -g_i',\ L_i(s)),\\ \eta&=\min_{i,\,0\le s\le s_H+1}M_i(s).
 \end{split} \tag{BF1}
```

The extra unit is an allowance for a last cell. Positivity depends only on $`[0,s_H]`$, since beyond it $`t>H`$. In particular, stationary points above the cutoff need no assumptions. Maxima with strictly negative slope of $`g_i`$ are harmless even at an endpoint. At any remaining zero at or below cutoff the test requires a simple minimum strictly interior to both the time window and the distance cutoff.

**Proposed theorem BF.** If $`\eta>0`$, the required [encounter search](../../checks/src/stable_events.py) in BE with unlimited refinement returns the exact count and enclosures of the physical time and distance of every event. Its bit cost is polynomial in $`1+B+n+S+\log^+(1/\eta)`$. The margin need not be given. There is no mesh-separation hypothesis, including at the boundaries of the integration cells. Simultaneous events of distinct pairs are allowed. The output certifies a merged strict chronology only when the time boxes are strictly separated. The proof concerns the count and individual readings even when it leaves their relative order open.

### Cover and joining rule

On a chain from zero to a physical time strictly past $`H`$, partition each cell into consecutive closed panels. Certify one of the following on every panel for a given pair.

1. A strict sign for $`g_i`$.
2. A strict exclusion by $`t>H`$, $`r_i>c`$ or $`g_i'<0`$.
3. Strict increase $`g_i'>0`$ with $`0<t<H`$ and $`r_i<c`$ throughout.

A partition that passes these tests is a valid certificate even without a supplied promise. Merge consecutive panels of type 3 across **all** joints. Each group has neighbors on both sides since its two outer endpoints satisfy the strict physical inequalities. Neither neighbor can have type 2, by continuity at the common point. Thus the group has strict signs available there from its two neighbors. There is one qualifying minimum precisely for the sign pair $`(-,+)`$. It is unique on that group and there are none on the other panels. In particular a zero at a mesh point does not have to be assigned a sign.

Bisect within each such group, using the enclosing polynomial of the corresponding integration cell. Use two independent tests as in BE. For a lower bound discard only a proved negative left part, and for an upper bound only a proved positive right part. If an evaluation includes zero, its absolute upper bound divided by the certified positive slope floor on the group also bounds the distance to the root. Intersecting with this extra bound is optional. The width estimate does not depend on how small a **certified** slope floor happened to be. Indeed, at an inconclusive comparison of error below $`\eta/2`$, the entire arc between it and the root has $`|g_i|<\eta`$. Since this is a type 3 group, (BF1) implies $`g_i'\ge\eta`$ along that shorter arc. This gives the required error estimate just from the two bisections. Hull the physical time and distance readings on the clipped root bracket over all intersected cells.

### Work without a sampling mesh

A term-by-term interval evaluation of the state can lose cancellations in $`g_i`$. Subdivision to the scale of $`\eta`$ on the entire interval might then require exponentially many panels. Here the series pass uses an additional polynomial test starting at subdivision depth four.

On a positive step of length $`w`$ write $`z\in[0,1]`$ for cell fraction. The series certificate of BE bounds error in the norm

```math
                 \|f\|_*=\sum_{j\ge0}(1+j)|f_j|
```

by $`(p+2)R`$ for a coordinate of radius $`R`$. The two head and tail estimates in BE give the bound for the coefficient sums themselves, including the degree weight. This norm controls value and first derivative, and is submultiplicative since $`1+i+j\le(1+i)(1+j)`$. Form $`g_i`$ by polynomial additions and multiplications in this norm, including the coefficient intervals in the graph. A rounded product of degree $`d`$ adds at most $`(d+1)(d+2)2^{-b}/2`$ in the norm. Any terminal terms dropped are charged their full weighted magnitude. Consequently one polynomial of degree at most $`6p`$ and its ordinary derivative approximate both $`g_i`$ and $`wg_i'`$. The errors are bounded by a polynomial in $`p`$ times $`2^{O(B+S)-p}`$. For the physical time and gap use the degree $`p`$ and $`4p`$ approximations of BE, charging truncation by its actual coefficient norm. The extra scalar drops in this search are each bounded by the larger of the existing allowance and $`2^{-p}`$ in the corresponding units.

Convert these four scalar polynomials on each candidate panel to Bernstein form with exact integers. Use coefficient extrema and the error allowances to test the three alternatives above. In the polynomial test require a slack of at least $`2^{-b}`$ beyond each allowance, by a weak comparison. In particular the coefficients at an exact zero of a threshold polynomial cause no strictness ambiguity. The simpler interval tests may resolve more panels.

For sufficiently large $`p=O(1+B+n+S+\log^+(1/\eta))`$ all allowances including slack are smaller than $`\min(1,w)\eta/4`$. On any panel where the polynomial tests fail, choose an interior point. At that point some sufficient alternative holds with margin at least $`\eta`$ in (BF1). Every one of its needed signed polynomials, shifted by the allowance and slack, is strictly positive there. Since the alternative failed, one of those polynomials has a negative Bernstein coefficient too. Its list therefore has at least one sign variation. The threshold polynomials are fixed over the original step. The variation argument in BE charges at most the sum of their degrees per depth. There are three time comparisons and two each for gap, radial value and radial derivative, with sum of degrees at most $`35p`$. After depth four the number of splitting nodes per depth is bounded by this sum. Depth $`p`$ suffices by the decay of the coefficient ranges under restriction proved in BE. Thus $`128(p+1)^2`$ visits per integration cell per pair suffice. The bounds include the subdivision overhead before depth four. Both depth and visit limits are enforced even on unsuccessful passes. The native attempts use separate finite limits.

The bisected brackets have widths at most a constant times the final mesh plus the point error divided by $`\eta`$. The time and distance Lipschitz bounds on each regularized cell follow from BE. This proves the output precision and work assertions. $`\square`$

The checks (`verify_encounter_count.py`) place a pericenter of a three-mass Euler ellipse exactly on a common cell boundary by integrating both ways and reversing the incoming polynomial. The two simultaneous qualifying minima have gap $`1/2`$ and time widths below $`10^{-34}`$. The distance cutoff exactly $`1/2`$ yields an unresolved count, while $`49/100`$ gives zero. A separate test uses velocities within $`2^{-96}`$ of a circular Euler motion. On $`(0,1/100)`$ the three pairs together use 19 panel visits and four polynomial tests. The count is zero. Neither case requires rounding a zero radial value to a guessed sign.

## Finite windows without margins

The difficulty of a **value** such as the least distance is different from the difficulty of an **exact count**. Take general real input names. On a compact window strictly inside the lifetime, the number $`N`$ of qualifying minima is lower semicomputable. To witness at least $`k`$, it suffices to exhibit $`k`$ disjoint rational closed subintervals inside the window, each with an interior rational sample strictly lower than both endpoint values and the cutoff. Use the same pair throughout for a single-pair count, or require disjointness just within each label for a sum. All these tests are strict. A witnessed minimum is strict locally, since the distance in regularized time is nonconstant analytic and the clock is strictly increasing. Conversely every finite family of strict qualifying minima admits such witnesses. A constant distance causes no witnesses.

A computable upper bound follows from the polynomial differential ideal estimate in the all-time encounter bound. First cover the requested finite interval with a finite regularized chain. The differential ideal gives a uniform bound on the number of isolated zeros on each sufficiently short subinterval of simultaneous time, with no contribution from an identically zero radial polynomial. Thus finitely many parallel $`\mathrm{LPO}`$ tests suffice by asking whether witnesses exist for each count up to this bound. The ideal bound is an existence algorithm and may be very large. Once the count per pair is known, repeat the witness search with arbitrarily small interval lengths. Every disjoint family of the known size then accounts for the whole list. Distances and positions follow by BE and uniform continuity on the prefix.

Even the existence of one event below cutoff has degree $`\mathrm{LPO}`$. Take unit masses, $`G=6/5`$, one body fixed at the origin and the other two opposite about it. Start one at $`(1,0)`$ with velocity $`(0,u)`$, and the other opposite in both coordinates, where $`0.99\le u\le1`$. The outer motion is Keplerian with parameter $`3/2`$ and starts at apocenter. Its first pericenter is in $`(0,2)`$ and has radius $`u^2/(3-u^2)`$. Indeed $`a=(3/2)/(3-u^2)\le3/4`$ and the half-period is $`\pi a^{3/2}/\sqrt{3/2}<2`$. For a center-to-outer pair and cutoff $`1/2`$ the strict question answers whether $`u<1`$. Use $`1-u`$ equal to a scaled nonnegative real coding the presence of a mark. This also gives sharpness of the finite parallel upper bound as a degree for **arbitrary finite batches** with real cutoffs. Use the same $`u=1`$ orbit throughout with independently specified cutoffs $`1/2+x_j`$ for small nonnegative reals $`x_j`$. This batched conclusion does not assert the same lower bound for a single count at a fixed rational cutoff.
