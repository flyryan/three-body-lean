# Finding a motion between prescribed triangles

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [BJ, BK · How much work to find a direct collapse?](polynomial_collapse.md)
* [BM · How far can we compute before a lineup?](regular_windows.md)

</details>

A motion can be specified by giving two triangles and a travel time. In this problem we give the **three labeled side lengths at each end**, with each triangle free to turn over or rotate. A common translation and a chosen constant center velocity can be restored afterwards. The minimum-action problem with these endpoint conventions has a unique Gram history by Theorem G. Its minimizing lifts have zero angular momentum. We now give a complexity bound for finding the solution, including very unequal masses.

**Proposed theorem BO.** Give rational positive masses, gravity and duration, and two rational positive semidefinite two-edge Gram matrices. Let $`B_0`$ denote the input length. The following cost polynomial bit work in $`1+B_0+n`$.

1. Compute the minimum action to absolute error $`2^{-n}`$.
2. Return continuous piecewise polynomial approximations of the entire minimizing Gram history and one Cartesian lift to uniform absolute error $`2^{-n}`$, with rational coefficients. If either endpoint has a prescribed physical representative, one can align there.
3. At an ordinary endpoint compute the corresponding velocity to the same absolute accuracy.

The assertion includes binary and triple endpoints. For two noncollinear endpoints it gives the unique motion modulo constant orthogonal transformations with zero angular momentum and no intervening line-up. The proof does not test if the minimizing motion between two collinear endpoints is collinear throughout. It does not impose two independent **physical orientations** on the ends.

Two difficulties are a sharp pass at an unknown time and difficulty keeping the shapes in the same plane during optimization. We allow extra spatial coordinates in the search. Its variables form one positive matrix, encoding the inner products of the vector coefficients of a trial trajectory. The error test that locates sharp passes uses just three scalar integrals of the squared distances of that trial. The resulting search is a complexity construction. It uses a different optimization method from the practical action certificates.

## Normalization and error information

Start with positive definite endpoint matrices $`H_0,H_1`$. Normalize time to one and replace gravity by $`T^2G`$. The new action is $`T`$ times the physical one. A controlled quantity is bounded in magnitude by $`2^{O(1+B_0)}`$, and separated means bounded below by a controlled reciprocal. As in (BJ1), joining the ends to zero in half a unit of time each gives a controlled cost. The minimum $`W`$, the kinetic integral, the maximum size and the absolute energy are therefore controlled. In mass columns $`Y=XB^{1/2}`$ the two Riccati estimates give

```math
 Y(t)Y(t)^t\succeq (1-t)^2Y(0)Y(0)^t,\qquad
 Y(t)Y(t)^t\succeq t^2Y(1)Y(1)^t .                              \tag{BO1}
```

Here $`X`$ denotes the minimizing two-edge matrix. Its plane is fixed. The two bounds imply a separated least singular value everywhere. In particular all inverse gaps and all speeds are controlled, by energy. Both ends have ordinary complex time disks of separated radii, by bounding the Newton field about the endpoint states. These bounds use only the data via the action and initial and final gaps.

Let $`Q`$ be any trial in arbitrary dimension with the same endpoint Grams and action at most $`W+e`$. Use the supporting identity of Theorem G for the exact minimizer. The trial need not be horizontal. On a band $`I`$ of length $`D`$ as in (BM1), use the variables of the local lemma (BM2). In pair notation put

```math
  \rho_i=\frac{m_jm_k}{m_j+m_k},\qquad
  \nu_i=D^2 T^2G(m_j+m_k),\qquad c_i=\rho_i\nu_i,\qquad
  a_i=\frac{c_i}{D V_i}                                         \tag{BO2}
```

for pair $`i=jk`$. Here $`V_i=\max_s(r_i+|x'_i|)`$, with $`s`$ running from zero to one on this band for the **true** motion. Let $`y_i`$ be the scalar distance for the same pair in the trial. The potential remainder alone gives, **for every subinterval** $`J`$ of this unit band,

```math
 \begin{split}
 \int_J \Phi(r_i,y_i)\,ds&\le De/c_i,\\ \Phi(r,y)&=\frac1y-\frac{3}{2r}+\frac{y^2}{2r^3}
       =\frac{(y-r)^2(y+2r)}{2yr^3}
                   \ge\frac{(y-r)^2}{2r^3}.
 \end{split}                                                      \tag{BO3}
```

The integrand is nonnegative. This is a useful asymmetry. A trial with a small excess cannot be far away throughout an important close passage. The estimate retains the correct mass factor when even the sum of the two masses passing close is very small.

## Locating the important passages

Hereafter $`C,c`$ denote effective absolute constants that may change between inequalities. Write $`A\lesssim B`$ for $`A\le C B`$, and $`A\asymp B`$ for both inequalities. In this subsection work with a single pair and suppress its suffix. The symbols $`c_i,a_i`$ keep their meanings in (BO2). Define the computable root mean square

```math
              B_J^2=|J|^{-1}\int_J y^2\,ds,\qquad B_*=B_{[0,1]} .
```

For a positive threshold $`h_0<1`$ first subdivide uniformly to dyadic lengths $`\le h_0`$ on the unit band. Further bisect a cell $`J`$ of length $`h`$ whenever **some** pair satisfies both tests

```math
           B_*\le\frac{c_i}{M De},\qquad B_J\le A h B_* .         \tag{BO4}
```

The constants $`A,M`$ are fixed sufficiently large, in that order. Comparisons can be made using squares. Call an interaction important on this band if $`a_i\ge M_1 e`$, for a further fixed large $`M_1`$. This last condition is used only in the proof.

**Mesh lemma.** The test has two properties.

- On each final cell $`J`$, all important pairs have $`r_i\ge h V_i`$ throughout.
- At a given refinement depth only a bounded number of cells pass (BO4). At most $`O(1+B_0)`$ further depths are needed.

To prove this let $`b=De/c_i`$. On a subset of absolute positive measure $`r\ge c V`$ by (BM2). Integrate $`1/y\le\Phi+3/(2r)`$ there and apply Jensen and Cauchy–Schwarz. On the full interval also use the squared estimate of (BO3). This gives

```math
             c/B_*\le b+C/V,\qquad
             B_*\le V+(2b V^3)^{1/2}.
```

Thus $`B_*\asymp V`$ if the first test in (BO4) passes, for sufficiently large $`M`$. Indeed $`b\le1/(M B_*)`$ first implies $`V\lesssim B_*`$ and then $`bV\lesssim1/M`$. Also $`B_*\asymp V`$ whenever $`b V\le1`$. For an important pair $`bV\le1/M_1`$, so the first test passes by choosing $`M_1`$ sufficiently large compared with $`M`$. If $`\min_J r\le h V`$ then $`\sup_J r\le2hV`$ since $`|x'|\le V`$. Formula (BO3) gives

```math
               B_J\le 2hV+(16 b h^2 V^3)^{1/2}\lesssim h B_* .
```

This fixes the required lower threshold for the absolute constant $`A`$.

Conversely, when both tests pass,

```math
     1/(A B_*)\le h/B_J\le\int_J (1/y)\,ds
                              \le b+3h/(2\min_J r).
```

Take $`M\ge2A`$ as well. It follows that $`\min_J r\lesssim h B_*\lesssim h V`$ and hence $`\sup_J r\lesssim h V`$. The measure bound of (BM2) limits the number of disjoint such cells of any one length. Finally (BO1) bounds $`V/\min r`$ by a controlled number. Thus there can be only linearly many further depths. This proves the mesh lemma.

## Approximating the true minimizer on the selected mesh

We show that one can reduce the action error by a fixed factor on this new mesh. The proof uses the true solution to exhibit a good trial. Neither the solution nor the list of important pairs is used by the search.

Take dyadic bands $`[D,2D]`$ and their reflections between two equal end caps of length $`\delta=2^{-p}`$ with $`p=O(1+B_0)`$ sufficiently large that each cap has an ordinary complex extension on a disk of four times its length. Their number is $`O(1+B_0)`$. On each middle band use the mesh lemma. Further split every final cell into a fixed sufficiently large number of equal pieces. Polynomial degrees will be $`O(1+B_0+|\log e|)`$ for $`0<e\le 2^{O(1+B_0)}`$.

Work in the band variable $`s`$. For the contribution $`F_i`$ of one interaction to the acceleration, measured in the mass norm, (BM2) gives

```math
              \int_0^1\|F_i\|_B\,ds
                 =\sqrt{\rho_i}\int_0^1\nu_i/r_i^2\,ds
                         \lesssim\sqrt{D a_i}.                  \tag{BO5}
```

The equality follows by summing the two mass-weighted body accelerations in quadrature. In particular the total impulse in norm from the interactions that are not important is $`O(\sqrt{D e})`$. Projection of a mass velocity onto relative velocity for pair $`i`$ has norm $`1/\sqrt{\rho_i}`$. If $`i`$ is important then

```math
             \sqrt{D e/\rho_i}\lesssim\sqrt{\nu_i/V_i}
                                   \lesssim V_i.                 \tag{BO6}
```

On a final cell $`J`$ of normalized length $`h`$ consider the equation retaining only the important interactions. Start it at the exact position and velocity at the left end of **each** smaller piece of $`J`$. We justify a uniform analytic time radius $`c h`$ about each such start. On $`J`$ every retained distance is at least $`h V_i`$, so its values vary by a factor at most two. Keep the retained displacements within a quarter of their starting lengths. Scale their velocities by $`V_i`$ and time by $`h`$. In these units the retained vector field is bounded by an absolute constant, as follows.

1. In the equation of a retained displacement $`i`$, its internal acceleration is bounded in magnitude by $`C V_i/h`$. Use comparability on $`J`$ and the impulse bound for this displacement in (BM2).
2. If both interactions with the third body are retained, their difference is bounded by $`C V_i/h`$ by the complex inverse-square difference estimate. Indeed $`l`$ on $`J`$ is then bounded by $`C/h`$ since it has bounded integral and all distances are comparable with their respective starting values.
3. If just one external interaction is retained, integrate the norm of its contribution on the **true** $`J`$. The integral is at most the sum of the integrals of the full relative acceleration, the internal acceleration and the omitted contribution. The first is at most $`C V_i`$ by $`|x_i''|\lesssim l r_i`$, the second by (BM2), and the third by (BO5)–(BO6). The retained external contribution is now a single inverse-square force. Its magnitude on the real cell varies by at most a factor of four. Its size in the indicated complex ball is therefore at most $`C V_i/h`$.

This verifies the field bound. The retained relative coordinates are closed under the truncated equations. When all three are kept, use the compatible subspace. If none are kept the continuation is affine. Picard iteration on a smaller ball gives the claimed disk. All remaining Cartesian variables can be obtained by integrating the retained accelerations. Their absolute values and those of the band velocities on a smaller disk are controlled, since the reciprocal cell lengths, inverse gaps, masses and inverse masses are controlled. Choose the fixed extra subdivision such that each piece lies within a quarter of the disk radius from its start.

The derivative of the retained accelerations in mass norm has norm $`\lesssim l`$ throughout the segment from the true to the truncated solution on that piece. Indeed the displacement for each retained interaction stays close to its starting value on both paths, and the norm of the corresponding force derivative in mass coordinates is at most $`2\nu_i/r_i^3`$ at a real state. For a piece $`K`$ write

```math
                    b_K=\sum_{\text{omitted }i}\int_K\|F_i\|_B\,ds .
```

Gronwall and $`\int l\le4`$ show that the band velocity error is at most $`C b_K`$ and the position error at most $`C |K| b_K`$. Taylor-approximate this analytic solution and correct the endpoints of its position polynomial by linear interpolation to the **true** positions. In the derivative error this costs at most another $`C b_K`$ plus the approximation error. For example approximate velocity uniformly within $`\xi`$ and integrate from the starting point before correcting the right endpoint. Degree $`O(1+B_0+\log(1/\xi))`$ suffices by the disk estimate for $`0<\xi<1`$.

This constructs a continuous position polynomial on each piece. Call the joined path $`X+Z`$. Since $`\sum_K b_K\lesssim\sqrt{D e}`$, choosing $`\xi\le h_0\sqrt{D e}`$ gives on the band

```math
    \int_0^1\|Z'\|_B^2\,ds\lesssim h_0 D e,\qquad
                   \sup\|Z\|_B\lesssim h_0\sqrt{D e}.            \tag{BO7}
```

For the first bound use $`\sum |K| b_K^2\le h_0(\sum b_K)^2`$. The same bounds hold on the two end caps with $`D=\delta`$, without omitting any interaction, by Taylor approximation on the ordinary disks. The errors vanish at every piece boundary.

## Avoiding artificially small distances

Place two extra orthogonal coordinates below $`X+Z`$. Put $`\gamma(t)B^{-1/2}`$ in those two rows. Choose $`\gamma`$ piecewise linear on the bands, zero at the two outer endpoints, and equal at each interior boundary to

```math
             C_2 h_0\sqrt{e\max(D_{\rm left},D_{\rm right})}.
```

Since neighboring band sizes differ by at most two, for sufficiently large absolute $`C_2`$ this dominates $`\|Z\|_B`$ throughout. On each end cap use the velocity approximation and endpoint correction to ensure a bound proportional to distance from the outer endpoint there. The extra kinetic cost is $`O(h_0^2 e)`$ on each band or cap.

Compare the resulting path to $`X`$ by linear interpolation in this enlarged physical space. If the error vector for a gap in the original rows has length $`z`$, its length in the extra rows is at least $`z`$, by the relative projection norm. At every interpolation fraction $`\theta\in[0,1]`$ the squared length of this gap is at least

```math
                  (\max(0,r_i-\theta z))^2+\theta^2 z^2
                                                    \ge r_i^2/2.
```

The first variation at $`X`$ vanishes, because the vector endpoints have been kept fixed. The kinetic excess after removing the linear part costs $`O(h_0 e)`$ per band by (BO7) and the change of time. The potential Hessian is bounded in mass norm on the interpolation by $`C l/D^2`$, so its integrated remainder is at most $`C h_0^2 e`$ per band. On the caps use the ordinary bounds and shorten $`\delta`$ if necessary to ensure $`D\int\mathcal L\,dt\le4`$ there too.

Choose $`h_0`$ a sufficiently small absolute constant divided by the number of bands including the caps. The resulting trial costs at most $`W+e/16`$. The total number of cells, degrees and coefficient bits required for a sufficiently accurate approximation are polynomial. We give details of the search, so that the existence of this trial is enough even though constructing it used the unknown true path.

## Convex search in the coefficients

On the selected mesh take a scalar continuous basis of vertex hats and cell bubbles $`z(1-z)z^j`$ in the local unit coordinate. Use enough bubbles for the indicated degree. If the basis functions are $`f_\alpha`$, stack the blocks $`f_\alpha(t)\mathrm{Id}_2`$ in a matrix $`L(t)`$. Every two-edge path in this space is $`U L(t)`$ in some physical dimension. Search over $`R=U^tU\succeq0`$ alone. Prescribe the first and last vertex diagonal blocks as $`H_0,H_1`$. The functional is

```math
    J(R)=\int_0^1\left[
      \tfrac12\mathop{\mathrm{tr}}\nolimits(B\dot L^t R\dot L)
      +\sum_i\frac{c_i^0}{\sqrt{\ell_i^t L^t R L\ell_i}}
                         \right]dt,\qquad
               c_i^0=T^2Gm_jm_k\quad (i=jk).                    \tag{BO8}
```

The edge covectors $`\ell_i`$ are those of the two-edge problem. This is convex. Every feasible $`R`$ is realized in some dimension by factoring the positive matrix. Theorem G makes $`W`$ a lower bound in every dimension. The next use of (BO4) requires only the piecewise polynomials $`\ell_i^t L^t R L\ell_i`$.

Here are bit details for an implementation of the search. Constants in these bounds can be enlarged by fixed absolute factors.

- Let $`p_1`$ be a sufficiently large constant times $`1+B_0+|\log e|`$. The trial constructed above has basis coefficients bounded by $`2^{O(p_1)}`$. Indeed the degree is $`O(p_1)`$, values are controlled, and a polynomial bounded on a unit interval has power coefficients at most its bound times $`2^{O(\mathrm{degree})}`$, by the Chebyshev expansion. Passing to bubbles takes partial sums. There are polynomially many coefficients.
- Use a box of radius $`2^{p_1^2}`$ for the free entries of $`R`$ and require $`R\succeq 2^{-p_1^3}\mathrm{Id}`$. The block diagonal matrix with the prescribed endpoints and identities elsewhere has separated least eigenvalue and cost at most $`2^{O(p_1)}`$. Indeed the vertex hats give $`\|L v\|^2\ge |v|^2/2`$ and the mesh lengths have controlled reciprocals. Mix a fraction $`2^{-p_1^2}`$ of this matrix with the trial Gram of cost $`W+e/16`$. By convexity and the matrix bound the resulting point has room for a ball of radius $`2^{-O(p_1^3)}`$ in the free variables with $`J\le W+e/8`$. Explicitly, on the search domain the gap squares are bounded below by $`2^{-p_1^3}/2`$. From (BO8) both the gradient and the value are bounded by $`2^{O(p_1^3)}`$. Use a sufficiently small ball compared with the matrix margin and $`e`$ divided by this gradient bound.
- Value and gradient can be computed to any absolute precision $`2^{-j}`$ in polynomial bit work in $`p_1,j`$ and the query length. The nonpolynomial integrands are polynomials times powers $`-1/2`$ or $`-3/2`$ of a positive rational polynomial $`f`$. On one cell partition its range at dyadic levels between $`2^{-O(p_1^3)}`$ and $`2^{O(p_1^3)}`$. Isolate all crossings by univariate rational sign isolation, including tangencies, ignoring identities. For example use the square-free part of the product after omitting identically zero factors. The degree and coefficient bits of this product are polynomial. Isolate into disjoint dyadic neighborhoods so short that their possible integral contribution by the size bound is below the allocated error. On every remaining interval one knows $`b\le f\le2b`$. Expand about $`3b/2`$, with relative argument of modulus at most $`1/3`$. The binomial coefficients for either negative exponent grow at most linearly. Polynomially many terms suffice and each term can be integrated exactly after approximating its scalar factor with enough guard digits. All coefficients and denominators in these polynomial operations have polynomial bit lengths, by common denominators and the degree bounds.
- For a threshold $`v`$ use the central-cut search of (BJ3)–(BJ5) with a volume cap for the box and the stated interior ball. Use exact cuts on the box and positive matrix, by rational symmetric elimination. On passing these tests approximate $`J`$ within $`e/128`$. Accept if the result is at most $`v+2e/128`$. Otherwise the gradient cut, with error at most $`e/256`$ in its pairing with any displacement in the box, keeps all points of true cost at most $`v`$ by convexity. A zero approximate gradient in this case excludes such a point. A failed capped search implies $`v<W+e/8`$. A successful one gives an actual rational trial of cost at most $`v+3e/128`$. Bisect between zero and a controlled strict upper threshold with a successful trial, updating the upper threshold on success, until width at most $`e/8`$. The last retained trial costs less than $`W+e/2`$. This argument does not assume the approximate membership answers are monotone.

Use an initial trial given by stacking $`(1-t)X_0`$ and $`t X_1`$ in orthogonal planes for any endpoint representatives. Its squared distances are rational polynomials separated from zero. A controlled power of two bounding its cost starts the error iteration. Each use of (BO4) constructs a **new** mesh using only the integrals for the preceding trial. It need not keep all previous mesh vertices. Integration over the intersection of the two partitions has polynomial complexity. Repeated halving to any target $`2^{-k}`$ takes $`O(1+B_0+k)`$ searches. On each search one can round all output matrix entries to polynomially many bits using the positive margin and a slightly smaller accuracy allowance, or retain the rational center returned by the rounded ellipsoid procedure. Its stored length is bounded by the parameters of the current search. This avoids any recursion in coefficient bit lengths. All constants used for mesh selection come from (BM2), the fixed analytic disk estimates and finite sums and products. Large absolute choices affect the polynomial's constants.

## Returning a curve in physical space

We detail how to pass from an approximate minimizer in **arbitrary dimension** to a physical answer. For the retained matrix let $`F=L^t R L`$ and $`F_*=X^t X`$. If $`J(R)\le W+e`$ with $`e\le1`$, then

```math
                \sup_t\|F-F_*\|\le C_3 e^{1/4}                  \tag{BO9}
```

with controlled $`C_3`$. Indeed all lengths are bounded by the kinetic and initial bounds. The potential remainder controls the integral of the squared Gram error as in (BK1), since the three squared distances are independent linear forms. The two Gram paths have controlled Hölder constants of exponent $`1/2`$ by Cauchy–Schwarz and the kinetic bound. The argument giving (BK2) proves (BO9). No factor of $`R`$ is needed.

Write $`M=B^{1/2} F B^{1/2}`$. In the correct orientation take the representative with mass columns

```math
       \sqrt{\mathop{\mathrm{tr}}\nolimits M}\,O Z,\qquad
       Z=\frac{\sqrt M}{\sqrt{\mathop{\mathrm{tr}}\nolimits M}},\qquad
       \theta(t)=-\int_0^t\langle J_0 Z,\dot Z\rangle\,dt
```

where $`O`$ is rotation by $`\theta`$, and $`J_0`$ rotation by a right angle. Take these formulas first at the exact Gram path. They give the correct horizontal lift anchored at the positive square root at time zero. The angle formula and the variation comparison in Theorem BK apply on the entire interval by (BO1). At the trial Gram the normalized square root has controlled variation as well. For example factor $`R`$ conceptually and use the kinetic bound to bound the length of $`F`$, then use the separated lower eigenvalue from (BO1) and (BO9) in the two-dimensional square-root formula. The uniform root and angle errors are bounded by controlled multiples of $`e^{1/8}`$. For an anchor at the opposite end, use the same integral starting there.

For precision about the computation, on a cell both $`\mathop{\mathrm{tr}}\nolimits M`$ and $`\det M`$ are rational polynomials, obtained as $`\mathop{\mathrm{tr}}\nolimits(B F)`$ and $`\det(B)\det(F)`$. One may use

```math
       \sqrt M=\frac{M+\sqrt{\det M}\,\mathrm{Id}}
                         {\sqrt{\mathop{\mathrm{tr}}\nolimits M+2\sqrt{\det M}}}.
```

Use the dyadic range partition from the proof of (BO8) on both scalar polynomials. On a joint interval in this partition they have known factor-two ranges. Binomial expansions centered on these ranges give uniform polynomial approximations to their square roots and reciprocal square roots. The sum in the denominator has a factor-two range as well. For this last composition use slightly enlarged bounds for the inner approximation, still with the ratio of deviation to midpoint strictly less than one by an absolute margin. On omitted root neighborhoods one may instead use the range at their midpoint with a factor-two allowance, by a polynomial coefficient derivative bound and choosing the neighborhoods correspondingly short. Constant matrix square roots from $`B`$ and final isometries in fixed dimension require only ordinary algebraic arithmetic. Join the approximants continuously by linear endpoint corrections within their error allowances.

The resulting polynomial approximation $`\widehat Z`$ has at most polynomial total variation. Each of its bounded scalar components is monotone on at most its degree plus one intervals per piece. Therefore integration by parts as in Theorem BK controls the orientation error from the **uniform** error in $`Z`$ without requiring differentiated approximations. The approximate angle integral is a piecewise polynomial of polynomial absolute magnitude. Approximate its sine and cosine by Taylor polynomials on this range. Polynomially many terms suffice, and joins can again be matched. Multiplication and the fixed conversion from mass columns finish the Cartesian lift. A linear number of accuracy bits in (BO9), with sufficiently large constants in $`1+B_0+n`$, suffices. The work to produce these bits, including internal guard digits, is polynomial. To calculate $`W`$ use the value of (BO8) within the chosen optimization and quadrature errors, then divide by the original duration.

## Endpoints on the boundary

Perturb both endpoint Grams by $`a\,\mathrm{Id}`$ for $`a>0`$. If both are zero use $`a`$ times the unit-side equilateral Gram at both. The two-end version of the proof of (BK1)–(BK2) works as follows. Append the same two constant extra rows to a minimizing path, contributing the perturbation to its Gram. Kinetic cost stays fixed and potential decreases. For the converse compress the perturbed path to duration $`1-2a^{3/4}`$, align it into the enlarged space, and attach an opening or closing bridge of duration $`a^{3/4}`$ at **each** end as in Theorem BK. Each bridge may use its own constant rotation matching its inner endpoint. The two outer orientations are free. A fixed small perturbation and the same comparison first give a controlled action bound even when both ends are singular. Thus the value change is at most a controlled multiple of $`a^{1/4}`$. Mixing the two solutions gives uniform Gram difference at most a controlled multiple of $`a^{1/16}`$.

Anchor at a nonzero end if there is one. From that end (BO1) gives the same lower bound on radius as in Theorem BK, passing to the limit in the Gram comparison. The orientation proof there now applies without a change, cutting off a time interval of length $`a^{1/128}`$ at the **opposite** end. If that end is nonzero as well, the estimate up to the cut extends over the omitted interval by the kinetic Hölder bounds applied to both paths, with error at most a controlled multiple of $`a^{1/256}`$. If both endpoints are zero choose the same equilateral orientation, using the radial comparison in Theorem BK. Hence $`O(1+B_0+n)`$ bits in the perturbation exponent suffice in the sense that one may take $`a=2^{-k}`$ with $`k=O(1+B_0+n)`$. Finally, at an ordinary endpoint use the one-sided difference quotient estimate of that theorem to recover the velocity. This proves Theorem BO. $`\square`$
