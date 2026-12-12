# How a change at launch propagates

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

In the spatial polynomial system, the relative coordinates turn rapidly during close approaches. Enclosing the Jacobian by its absolute value for the full duration can replace a turn by a large artificial expansion. We keep the **signed products** of approximate solution matrices across many steps. Each product has an explicit finite error budget. The calculation checks the nonlinear equations on every cell, including during a near collision.

## One step

Consider $`Y_z=w\Phi(Y)`$, where $`z`$ ranges from zero to one. We use two reference curves. One, $`Y_0`$, is either a certified reference solution (in which case its enclosure is used) or a piece of a continuous trial curve with a bound $`R_0`$ on $`|Y_0'-w\Phi(Y_0)|`$. The other, $`P`$, can have much lower degree. We know $`|Y_0-P|\le b`$ by summing the coordinate radii, discarded coefficient magnitudes and rounding errors. In all estimates of vectors and matrices inequalities are entrywise.

We seek an enclosure for $`v=Y-Y_0`$. Compute a matrix polynomial $`U`$ with $`U(0)=1`$ (the identity) and bounds

```math
 |U|\le H,\quad |U'-w D\Phi(P)U|\le R,\qquad |w D\Phi(P)|\le A .
```

The step verifier for polynomials applies column by column to the differentiated arithmetic graph with $`P`$ kept fixed. Only residuals in the tangent equations contribute to $`R`$. The magnitudes $`p_i`$ of the values at nodes of the original graph on $`P`$ and the matrix $`A`$ are enclosed by interval evaluation on the whole cell.

For a trial tube $`|v|\le d`$, propagate $`b_i,d_i`$ up the graph as bounds on the changes from $`P`$ to $`Y_0`$ and from $`Y_0`$ to $`Y`$. Simultaneously bound by $`n_i`$ the second change minus the differential at $`P`$ applied to $`v`$. At inputs $`n_i=0`$. At a product of nodes $`i,j`$ use

```math
\begin{aligned}
 b_{ij}&=p_i b_j+p_j b_i+b_i b_j,\\ L_{ij}&=b_i d_j+b_j d_i+d_i d_j,\\ d_{ij}&=p_i d_j+p_j d_i+L_{ij},\\ n_{ij}&=p_i n_j+p_j n_i+L_{ij}.
\end{aligned}
```

These follow by multiplying the two sums. Add bounds at additions and multiply by an upper magnitude bound at constant scalings. For interval graph constants the same exact constant is used in the two evaluations. Independent variation of a parameter is treated by adjoining it as a state coordinate with zero derivative.

If $`|v(0)|\le e`$, check

```math
 \begin{split}
 l &= \exp(A)\big(Re+R_0+|w|n_{\rm out}\big),\\ He+l&<d .
 \end{split}                                                        \tag{SV1}
```

Indeed $`v-Uv(0)`$ starts at zero and its derivative is $`wD\Phi(P)`$ times itself plus a forcing bounded by the vector in parentheses. The exponential estimate for the polynomial enclosures applies, including its positive tail test. A first exit contradicts strict inclusion. Thus $`l`$ bounds this error everywhere, in particular at the right end. All assertions hold without any stability hypothesis. An excessive radius can simply fail a test.

## Carrying the signs

At grid point $`k`$ use the representation

```math
           v_k=C_k\theta+\sum_{j=0}^k F_{kj}a_j,\qquad
           |\theta_i|\le1,\quad |a_j|\le l_j,\quad F_{kk}=1 .
```

Here $`C_0`$ is optional. Its columns track shared perturbations in the raw input. The initial independent error is $`l_0`$. Use $`e=|C_k|\mathbf1+\sum_j |F_{kj}|l_j`$ only **after** forming the accumulated matrices. On the next step take

```math
 C_{k+1}=\lfloor U(1)C_k\rfloor_u,\qquad
 F_{k+1,j}=\lfloor U(1)F_{kj}\rfloor_u\quad (j\le k).
```

The floor is in integer units $`u=2^{-b_*}`$ with $`b_*`$ fractional bits. Add to every component of the new $`l_{k+1}`$ from (SV1) an upper bound on

```math
 u\left(\#\{\text{columns of }C_0\}+\sum_{j=0}^k\|l_j\|_1\right).
```

The sum covers the single rounding per matrix entry following exact integer accumulation. This proves the representation by induction. At a chosen block length we can replace the whole sum by its enclosing box. With state dimension $`n`$ and block length $`L`$ the signed history needs $`O(n^2 L)`$ scalar storage and at most $`O(n^3 L)`$ additional products per step. Full products from the start are also allowed.

For position and velocity uncertainty alone one can initialize the individual Hopf lifts by intervals. For variable positive masses and $`G`$, include the nine force coefficients and the clock coefficient as ten extra coordinates. Alternatively compute the lift in affine form $`c+C\theta+\eta`$ with bounded independent error $`\eta`$. At products keep the constant and linear terms, charging constant times error and the product of total deviations to the remainder. At a reciprocal or square root, bound the derivative times the incoming error and half the maximum absolute second derivative times the squared total deviation. All coefficient rounding, including subtracting the nominal lift, is charged to $`l_0`$. A maximum or sign branch must be proved on the whole input box when using a single analytic formula. The Hopf section is just one chart with a strictly positive radicand.

## Stress tests

The variation verifier (`verify_variations.py`) uses the signed matrix backend, interface (`global_variations.py`) and affine lift (`affine_launch.py`). The [shared matrix routines](../../checks/src/global_variations.hpp) are included here. The full variation experiment is separate. The benchmark has masses $`(3,4,5)`$, with the spatial velocities of the seven-encounter experiment. All radii are **independent absolute radii** per input coordinate. The cutoff is $`3/5`$. We give upper bounds on full widths.

| Horizon | Uncertain coordinates | Radius | Method | Minima | Largest width of either observable |
|--:|:--|--:|:--|--:|--:|
| 12 | 18 positions and velocities | $`10^{-8}`$ | Signed | 7 | $`0.00050`$ |
| 12 | 22 including masses and $`G`$ | $`2\,10^{-8}`$ | Signed | 7 | $`0.00163`$ |
| 12 | 22 | $`10^{-6}`$ | Affine and signed | 7 | $`0.00158`$ |
| 24 | 18 | $`10^{-16}`$ | Signed trial errors | 13 | $`6.3\,10^{-10}`$ |
| 49 | Exact benchmark | 0 | Signed trial errors | 27 | $`1.2\,10^{-10}`$ |

The first three rows use a reference at 224 bits, degree 68, 144 cells of width $`1/2`$ with two pieces each. All signed matrices have degree 14. The first two use 96 bits, the third 104 bits. The checks on the 22 inputs also run at radius $`10^{-16}`$. At the indicated numerical settings, a fixed-mass input radius $`10^{-6}`$ with interval initialization and a 22-input radius $`2\,10^{-6}`$ with affine initialization both cause rejection. These are checks on the arithmetic, with no inference of physical instability from a rejected enclosure.

For the last two rows the calculation includes the trial defect directly, without an input trajectory. The settings (bits, degree, matrix degree, cells, block length) are respectively $`(108,30,14,288,96)`$ and $`(128,36,12,600,60)`$. At the ninth encounter the gap of bodies 1 and 2 lies strictly between $`0.00041479`$ and $`0.0004148`$ at a time in $`(15.829,15.830)`$. Even the 24-unit family passes through this encounter with the count and the later arrivals controlled. At 24 the largest time width is below $`1.6\,10^{-10}`$, at 49 below $`4\,10^{-11}`$. Separate integrations of the central state at 420 and 740 bits, of degrees 145 and 284 respectively with four pieces per cell, use positive matrix bounds without signed history. All 8,352 and 17,400 coordinate enclosures at step ends in the checks lie strictly inside their signed counterparts. The same containment holds for both observables at every reported minimum. Both checks use the same polynomial equations.

These estimates control propagation for the given lengths. They do not give a uniform rate for an indefinitely long orbit or an advance work bound for finding an unspecified number of minima.
