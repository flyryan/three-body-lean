# A prediction algorithm with error bounds

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_prediction.py)

**Research draft.** The full argument has not been verified in Lean.

Run the prediction commands below from the `checks/` directory. The [calculation guide](../../checks/README.md#predicting-positions) gives commands from the repository root.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [BF · Counting strict close approaches](encounter_count.md)

</details>

Here is a concrete interface to the simultaneous spatial flow. It accepts ordinary Cartesian positions and velocities, positive masses, and positive $`G`$. The starting positions must be distinct. Physical times can be negative, zero, or positive. Each of the three bodies may participate in isolated binary collisions. Triple collision terminates the motion on that side.

**Proposed theorem BE.** Given finitely many requests of the following types, with rational data and times strictly inside the lifetime, the [prediction algorithm](../../checks/src/forecast.py) with unlimited series refinement returns enclosing intervals of any specified positive rational width.

* The nine Cartesian position coordinates at a specified time, including at a binary.
* The nine Cartesian velocity coordinates at a specified ordinary time.
* The minimum and maximum of a specified pair distance or of the centered mass inertia $`I`$ on a closed time interval. The interval can consist of a single instant. No simplicity or separation of extrema is required.

Let $`B`$ bound the total input bit length, $`2^{-n}`$ the requested width, and $`S`$ the larger absolute value of the simultaneous parameter $`s`$ needed at either end of the requested time range, including the origin. For velocity requests add to $`B`$ the maximum positive part of the binary logarithm of the inverse shortest gap **at the velocity readings only**. The integer algorithm uses polynomial bit work in $`1+B+n+S`$ and at most $`O(1+B+n+S)`$ fractional bits in the input lift. Constants are independent of the minimum intervening pair separation. The value of $`S`$ need not be supplied. This work estimate charges every regularized step. The compressed calculation in Theorem AA has a stronger bound when very many revolutions fit inside one large step.

The same conclusions hold for Cartesian data given by a refining oracle. At precision $`b`$, require enclosing dyadics of width $`O(2^{-b/2})`$ with bit lengths polynomial in $`b+B`$, where $`B`$ includes logarithmic bounds on input magnitudes and inverse initial gaps. The answer concerns the single underlying state common to these enclosures. Charge the cost of the calls separately. The code accepts rational masses and gravity. Optional strict counts have the additional conditions of Theorem BF.

## Two ways to verify a step

One can try finitely many accelerated plans first. The [native verifier](../../checks/src/global_taylor.cpp) checks the full residual of a polynomial predictor against the differential equation, with integer rounding bounds. The termination proof uses a second construction, [integer Taylor cells](../../checks/src/series_cells.py), which can be run alone with the Python standard library. Neither the number of cells, degree nor precision of the second construction has a fixed mathematical cap. The proof counts bit operations in the usual unbounded-memory model.

Freeze the positive scale $`a_0`$ and physical clock $`t_0`$ at the left endpoint of a cell. Use the bounded 27 coordinates of the simultaneous flow and two local variables

```math
          A=a/a_0,\qquad \tau=(t-t_0)/(C a_0^3).
```

Their initial values are 1 and 0. The same [polynomial graph](../../checks/src/global_flow.py) with clock multiplier 1 applies. Denote its field by $`F`$. All coefficients lie in a fixed compact range. Let $`F^\#`$ evaluate this finite graph with absolute coefficient bounds, additions of magnitudes and products, allowing outward rounding. It majorizes the coefficient norms of each polynomial operation.

Compute through degree $`p`$ by interval recursion

```math
           (j+1)y_{j+1}=[s^j]F(y_0+\cdots+y_j s^j).
```

Here $`s`$ denotes local parameter displacement. Every convolution is enclosed by summing exact integer product bounds before outward division. For a trial positive dyadic width $`w\le1/2`$ form the componentwise upper sums $`L_i=\sum_{j=0}^p |y_{ij}|(2w)^j`$. Require $`L_i\le4`$ and, for some tested $`r`$ with $`0<r\le1/2`$,

```math
             2w F^\#(L+r{\bf 1})\le(p+1)r{\bf 1}.                 \tag{BE1}
```

Then the absolute power series tail past $`p`$, at radius $`2w`$, has each component sum at most $`r`$. Indeed, if this is true through any truncation degree $`k\ge p`$, the contribution through $`k+1`$ uses coefficients of the field of degrees $`p,\ldots,k`$. Their weighted sum is at most the entire majorant at $`L+r{\bf 1}`$. Integration multiplies it by at most $`2w/(p+1)`$. Induction proves the assertion at every finite depth and convergence follows by monotonicity. The series solves the ODE in the open disk by the coefficient identities. Thus it agrees with the real solution.

At signed displacement $`\pm wz`$, $`0\le z\le1`$, a tail allowance $`r2^{-p-1}`$ suffices. Restore $`a,t`$ by interval multiplication and addition using the starting enclosures. The stored polynomial is formed from rounded integer centers, adding all coefficient discrepancies to the allowance. In particular each stored error radius $`R_i`$ bounds the **sum** of absolute differences between the true and stored coefficients in $`z`$. The derivative difference on the cell is at most $`(p+1)R_i`$. For the omitted terms use $`k2^{-k}\le(p+1)2^{-p-1}`$ for $`k\ge p+1`$. These two properties will also give robust stationary point tests.

### Reducing the tail allowance

A tighter test uses the coefficients already computed at every node. At the actual width $`w`$, put the weighted terms of orders $`0`$ through $`p-1`$ in a list $`x_i`$ for each node, and let $`X`$ bound the sum from order $`p`$ on. Test a trial bound $`u`$ on each state tail **above** degree $`p`$ by initializing its high part with $`|y_p|w^p+u`$. At a product node with low lists $`x,y`$ and high bounds $`X,Y`$, use

```math
    X\big(Y+\textstyle\sum y_i\big)+Y\textstyle\sum x_i
       +\sum_{i=1}^{p-1} x_i \sum_{j=p-i}^{p-1} y_j .             \tag{BE3}
```

This counts every pair of orders summing to at least $`p`$. The low lists are actual interval coefficient magnitude bounds from the head recursion, which can be much smaller than propagating absolute values alone. Nonnegative addition and multiplication by constant magnitudes complete the graph. If every field high bound times $`w`$ is at most $`(p+1)u`$, the truncation induction proves both tail sum at most $`u`$ and derivative tail sum at most $`(p+1)u`$ at the working width. The latter follows by differentiating the integral recurrence in $`z`$. Thus taking the better test preserves both certificates. The implementation may halve the chosen width at most twice. A tail and its differentiated bound in the new cell coordinate both shrink by at least $`2^{-p-1}`$ per halving. The guaranteed step floor changes by at most a factor four.

## Why the precision search succeeds

Use $`b=3p+128`$ fractional bits and allow up to $`4p`$ cells per direction. The successive $`p`$ values double from a number of order $`1+n`$ or smaller when the tolerance exceeds one. All estimates below with universal constants can absorb a fixed number of graph operations and fixed powers of $`1+p`$.

For clarity, write $`M=\max_i F^\#_i(2{\bf 1})`$ including the rounding of the graph. The largest exponent in the width search is at least $`6+\max(0,\lceil\log_2 M\rceil)`$ and is universally bounded. At this last candidate $`2wM\le 1/32`$. For starting coordinate magnitudes at most $`11/10`$ the head sums at that width are at most $`5/4`$. To see this, induct on the head length. Assuming the shorter sums at most $`5/4`$, every coefficient sum of a graph node is bounded by the corresponding nonnegative graph evaluation plus $`O((p+1)2^{-b})`$. This follows by induction on the fixed graph, since convolution is submultiplicative in the weighted sum and there are at most $`p+1`$ outward roundings per node. Integration adds at most $`1/32+O((p+1)2^{-b})`$ to the initial bound. The final sums and the rounded trial evaluation preserve the strict room for all large $`p`$. The test with $`r=1/2`$ then succeeds. The accepted widths therefore have a universal positive lower bound.

There is no factor exponential in $`p`$ at each step to be paid for interval dependence. For an accepted step let $`W(x)`$ be the maximum over variables of the sums of coefficient **widths** weighted by $`(2wx)^j`$, $`0\le x\le1`$, through the head. Every value sum is bounded by 4. At any product node the width sum is bounded by the width sum of one input times the magnitude sum of the other, added in both orders, plus rounding. Induct over the fixed graph, including the widths $`D`$ of its constants, and use the integration divisor $`j+1`$ to obtain

```math
 W(x)\le W(0)+C_1\{D+(p+1)2^{-b}\}
                    +C_1\int_0^x W(u)\,du .
```

The constant is universal since all intermediate graph sums are bounded on this fixed box. Gronwall's inequality gives a universal amplification factor per step. The local last two variables are reset, so their input widths are zero.

The initial lift has core, coefficient, scale, center and drift widths at most $`2^{O(B)-p}`$ for sufficiently large $`p`$ relative to $`B`$. All nontrivial divisors and positive square roots in the lift are bounded away from zero by $`2^{-O(B)}`$ on the exact input. The Hopf section uses the better lower bound of two radicands, whose sum is the gap. The absolute energy uses a Lipschitz operation, including at zero. The exact core components stay between $`-1`$ and 1. Thus by induction, including (BE1), their errors through cell $`j`$ are at most $`2^{O(B+j)-p}`$. The same holds for local $`A,\tau`$. The absolute scale multiplies by a bounded factor each step, and the absolute time adds a multiple of $`a_0^3\tau`$. First bound the scale error by iterating the product rule, using $`a\le2^{O(B+j)}`$, then sum the clock errors. Both satisfy $`2^{O(B+j)-p}`$ with changed constants. This triangular order is essential.

A strict time target is passed within $`O(1+S)`$ cells. One may allow one more cell after first passing it. To justify the strict comparison quantitatively, $`a,h`$ on this enlarged prefix lie above $`2^{-O(B+S)}`$ by their logarithmic derivative equations. The cubic clock bound for the simultaneous flow uses only such lower bounds, the mass constants and the bounded core. Explicitly use $`h_0=\inf h`$, $`b_0=d_{\min}k_{\min} h_0^2/2048`$ in the inverse clock argument and replace the lower bound for $`a^3`$ by $`(\inf a)^3`$. Thus

```math
        |\Delta t|\ge 2^{-O(B+S)}|\Delta s|^3
          \quad\text{for }|\Delta s|\le 2^{-O(B+S)} .            \tag{BE2}
```

This applies through binaries. It implies a positive comparison margin after a full extra cell. The nonzero query times themselves are at least $`2^{-B}`$ in modulus. The first clock error therefore cannot obstruct the initial bracket at sufficient precision. These estimates justify the induction with $`p\ge C_2(1+B+n+S)`$, enlarging the universal constant when needed.

## Closed physical windows

For either time direction multiply the clock and targets by its sign. Use the monotone physical clock on the whole chain. At each end of a requested window bisect with strict upper and lower comparisons separately. Discard only portions proved disjoint. The [window routine](../../checks/src/closed_window.py) marks the closed portion proved to lie inside, with possible uncertain strips on either side. If there is no such inner portion retain the entire candidate as uncertain. The clock enclosures themselves need not be monotone. At each search step the proved one-sided inequality is applied to the **true** clock.

In detail, the outer left cut for target $`a`$ advances only at an upper bound below $`a`$, the inner left cut retreats only at a lower bound at least $`a`$. The two tests at the right target $`b`$ are reversed. If the right edge of a cell cannot be shown to reach $`a`$, or the left edge cannot be shown to precede $`b`$, its possible contribution is within an endpoint strip. Every unresolved strip lies within a parameter distance $`2^{O(B+S)-p/3}`$ of an actual time cut, by (BE2) and $`b_{\rm bits}/2`$ bisections. Indeed an inconclusive point is within the clock error of the cut, and a final pair of opposite decisions is separated by at most the bisection mesh. In the case of crossing inner cuts the two strips overlap. The same argument applies across neighboring cells when a cut is outside the cell under test. Horner evaluation on a short interval of width $`\delta`$ costs $`O(p2^{-b_{\rm bits}})`$ rounding plus at most the coefficient sum weighted by degree times $`\delta`$, apart from fixed factors. The signed cell width is bounded away from zero.

Read the requested endpoints separately by interval inversion, using the original state for time zero. This yields attained values even for singleton windows. On uncertain strips only update the *lower* bound on the minimum and the *upper* bound on the maximum. The other bounds use attained values or certain inner portions. The strip error in the observables is at most $`2^{O(B+S)-p/3}`$ up to polynomial factors. Ordinary velocity readout is a smooth rational operation on the lift with the added inverse-gap allowance in $`B`$. Windows spanning time zero are joined by taking the smaller minimum and larger maximum.

On a certain portion one can use endpoint values when the sign of the radial derivative is certified. Otherwise form the scalar polynomial of degree at most $`4p`$ for a distance or $`8p`$ for inertia, using

```math
        r_i=a^2 |U_i|^2,\qquad I=\sum_{i < j}\frac{m_i m_j}{\sum m_i}r_{ij}^2 .
```

A product of polynomials with coefficient norms $`A,B`$ and uniform errors $`u,v`$ needs allowance $`(A+u)(B+v)-AB`$. This also holds for multiple factors. In the inertia calculation a dropped gap tail is added to its gap error before squaring. The allowed drop is at most one in gap units and at most $`\mathrm{tol}/[256w(1+A+u)]`$ for a gap of weight $`w`$, norm $`A`$ and original error $`u`$. Thus each added squared-gap error after weighting is at most $`\mathrm{tol}/128`$. The last scalar truncation costs at most $`\mathrm{tol}/64`$. Coefficient products are exact integer convolutions. Signed digit packing uses a base strictly greater than twice the maximum possible absolute convolution coefficient.

Restrict to the chosen rational interval and convert to Bernstein form. The smallest and largest coefficients give outer bounds. The endpoints give attained inner bounds. Split at the midpoint by de Casteljau until the endpoints realize both outer bounds or the coefficient range is at most $`\mathrm{tol}/4`$. Add the uniform approximation error on both sides and round outwards. Thus the final width test succeeds for all sufficiently large $`p`$ in the stated linear range.

## Work and a terminal identity

The Bernstein derivative coefficients are scaled consecutive differences. Every splitting interval has both signs among them. The total number of sign variations, ignoring zeros, cannot increase on subdivision. Insert the averages between neighbors, delete old interior entries, and repeat on the shorter interior list to obtain the two child polygons with their common vertex. The derivative scaling is positive. Thus only $`O(p)`$ nodes per level split. The derivative coefficient bound on a child in its own coordinates is at most half the parent's bound. This gives depth $`O(1+B+n+S+\log(1+p))`$ at sufficient precision, by the power coefficient sums and the conversion formula. Rational affine substitution, a factorial common denominator and subdivision add polynomially many bits.

Failed rounds are also bounded. Before each series cell the core magnitudes must be at most 2. The head induction with 4 in place of 2 in the majorant gives a fixed smaller radius at which the sums are at most 3, for sufficiently large $`p`$. Hence the unscaled coefficient lengths are $`O(b+p)`$ even before the width search. Finitely many smaller degrees have the same polynomial bound by the fixed recursion. At an accepted head $`L_i\le4`$ bounds the local sums, so even on a failed chain the scale and clock lengths grow at most linearly in the cell count plus $`B+b`$. At most $`4p`$ cells per direction are attempted. All clock searches and Bernstein subdivisions therefore use polynomial bit work on failures too. The finite native prepass has bounded degrees, attempt counts and precision. Its failure, including absence of the compiler, does not enter the proof. This proves BE. $`\square`$

As an additional sufficient test on explicit rationals the code tries

```math
  v_i-\bar v=\omega(q_i-\bar q),\quad
  \ddot q_i(0)=-\tfrac12\omega^2(q_i-\bar q),\quad \omega\ne0 .
```

It requires rational gaps for this test. Direct substitution gives the exact motion

```math
 q_i(t)=\bar q+t\bar v+(1-t/T)^{2/3}(q_i-\bar q),\qquad T=-2/(3\omega).
```

Use the side containing zero, including $`T`$ for positions and window values. The distances are monotone there. Integer cube-root brackets provide all enclosures, with polynomial work by doubling the precision. This branch rejects a query past $`T`$ or a velocity at $`T`$. Other occurrence certificates can be used separately with the terminal clock. There is no general endpoint detector in BE.

## Reproduction

Run **python3 -m src.predict --example binary --series** for the integer calculation, **python3 -m src.predict --example seven** for the spatial encounters, or replace the example option with a JSON file such as the two-sided request (`triangle.json`). The default is a finite budget. The **--complete** option activates unlimited integer refinement under the stated promises. The three-body inputs are integers or quoted rationals, including quoted decimal strings. Indices in files are zero-based. Output decimal endpoints round outwards. The [verification](../../checks/research/verify_prediction.py) also checks the rounded output by exact rational parsing.

In the spatial binary test the initial positions and velocities come from a single-pair chart integrated away from a collision. No event certificate enters the simultaneous flow. Two accepted degree-56 integer cells cover the observation window. The exact event at $`1/4096`$ is tested as the endpoint of each of two windows and as its own singleton, and ordinary velocities are checked on both sides. A second mesh and residual verifier cross-check the states. The unequal-mass seven-encounter test uses 144 accepted cells of degree 82 at 320 fractional bits. A separate 864-cell calculation agrees with all seven time and distance enclosures. The whole-window minimum for pair $`(1,2)`$ in file indices lies in $`(0.0085284571565,0.0085284571567)`$. The inertia maximum exceeds its starting value 60 by between $`6\cdot10^{-12}`$ and $`7\cdot10^{-12}`$. All these checks are specific to the named inputs.
