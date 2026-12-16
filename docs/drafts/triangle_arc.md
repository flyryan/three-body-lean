# Checking a calculated path between two triangles

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [BJ · How much work to find a direct collapse?](polynomial_collapse.md)
* [BL · An error bound throughout a fall](direct_history.md)
* [BO · Finding a motion between prescribed triangles](two_triangles.md)

</details>

Here the first triangle is placed in space. For the second we give the three **squared** side lengths and leave its orientation free. Both triangles are noncollinear. We specify a positive travel time, zero angular momentum and the center velocity. Theorem G gives exactly one motion between them without an intervening alignment. Theorem BO gives a complexity bound. The following implementation uses a numerical boundary calculation with an independent rational error test. This is a faster proposal method for the examples, with no assertion of convergence on all inputs.

## Error from two matrix polynomials

Normalize time to run forward from zero to one. In the notation of the two-edge action, let $`H_0,H_1`$ be the endpoint Grams and include the factor $`T^2`$ in $`c_i`$ for this section. Use the normalized action $`W`$. Take continuous piecewise polynomial trials $`F,S`$ for the Gram and symmetric momentum. Check

```math
 \begin{split}
     F(0)=H_0,\quad F(1)=H_1,\quad F\succeq l_F\mathrm{Id},\quad
     d_i=\ell_i^t F\ell_i,\qquad C\succeq l_C\mathrm{Id},\\ D_F=\dot F-C S F-F S C,\quad
     -\dot S-S C S=\sum_i\beta_i\ell_i\ell_i^t,\qquad \beta_i>0 .
 \end{split}                                                       \tag{BP1}
```

Positive lower bounds $`l_C,l_F`$ are required, and the latter can be local. Suppose

```math
 P_0\ge\int_0^1
  \left[\frac{\|D_F\|_F^2}{8l_Fl_C}
       +\sum_i\frac{c_i}{\sqrt{d_i}}
        \left(\frac{\beta_i^2 d_i^3}{c_i^2}-1\right)^2\right]dt .  \tag{BP2}
```

These checks use rational polynomial coefficient sums and outward bounds on roots. Let $`X`$ denote the true edge motion. Take a continuous polynomial trial $`\widehat X`$ starting at the prescribed edges and let

```math
    \rho\ge\int_0^1\|\dot{\widehat X}-\widehat X S C\|_B\,dt,\qquad
    K_0\ge\|C^{1/2}S(0)C^{1/2}\|_{\rm op}.
```

**Proposed theorem BP.** The mass position error is bounded at every time by

```math
        \sup\|X-\widehat X\|_B\le
                    \sqrt{2(1+K_0)P_0}+(1+K_0)\rho.              \tag{BP3}
```

Let $`U`$ be an upper bound on $`W`$, put $`A=\min_i\mathop{\mathrm{tr}}\nolimits(B H_i)+5U`$ for $`i=0,1`$ and let $`\sigma(t)`$ be a positive lower bound on the smaller singular value of $`X B^{1/2}`$. For any $`0<h\le1/2`$ the error in the **physical** edge velocity when using the true edges and the test momentum satisfies

```math
       \|(\dot X-X S C)/T\|_B
                    \le\frac{2(P_0/h+A h)}{T\sigma(t)}.           \tag{BP4}
```

The trial in (BP4) is evaluated using an enclosure of $`X`$ from (BP3). In particular the starting velocity can be obtained with the known $`X(0)`$. The velocity estimate is also valid at the arrival.

**Proof.** Integrating the kinetic square with the trial $`S`$ gives an affine lower bound of slopes $`-S(0)/2,S(1)/2`$ in the two endpoint Grams. Minimize each remaining scalar term $`c_i/\sqrt{d}+\beta_i d/2`$. A horizontal lift of $`F`$ gives an upper trial at the specified endpoints. The difference is bounded by (BP2), by the same square and scalar calculations as for the direct action test. The lift need match only the first physical orientation. It follows that the total of the nonnegative kinetic and potential remainders for the true motion is at most $`P_0`$, also on every restriction of the motion. In particular

```math
       \tfrac12\int_0^1\|\dot X-X S C\|_B^2\,dt\le P_0.
```

The rate inequality of (BP1) bounds the forward mass propagator from $`s`$ to $`t`$ by $`(1+K_0t)/(1+K_0s)`$. Its square integrates over $`0\le s\le t`$ to $`t(1+K_0t)`$. Apply variation of constants to the two residuals as in (BL1) to obtain (BP3).

For the velocity fix $`t`$ and take the longer of the two subintervals meeting there, of length at least $`1/2`$. On this subinterval choose an affine scalar $`f`$ equal to one at $`t`$ and zero at the opposite endpoint. Take any symmetric matrix $`D`$ of unit Frobenius norm in the physical plane. Compare the action on the exact motion with that on $`L X`$, where

```math
                    L=(\mathrm{Id}\pm h f D)^{1/2}.
```

The endpoint Gram at $`t`$ changes by $`\pm h X(t)^t D X(t)`$. The terms involving $`L^t L`$ and $`L^t\dot L`$ in the kinetic energy are affine in the signed parameter, since the factors commute. The remaining term is at most $`h^2 \dot f^2 I/4`$ by diagonalizing $`D`$ and using $`h\le1/2`$. The integrated kinetic remainder is therefore at most $`h^2\max I/2`$. By the kinetic integral $`\max I\le 2\min(I(0),I(1))+4U`$. The potential remainder is at most $`3U h^2`$ by the scalar Taylor estimate in (BJ6). Together these give $`A h^2`$.

The first variation is the endpoint term with the true symmetric rate $`S_*(t)`$, of sign determined by the chosen interval. The lower action plane at this endpoint uses the same sign and the test rate $`S(t)`$. The two values at the unperturbed point differ by at most $`P_0`$. Comparing both signed variations gives

```math
               \|X(S_*-S)X^t\|_F\le2(P_0/h+A h).
```

The singular value comparison of (BL3) gives (BP4). $`\square`$

For a crude $`U`$ the checker (`triangle_arc.py`) uses

```math
  U=\tfrac43\mathop{\mathrm{tr}}\nolimits(B(H_0+H_1))
                         +\tfrac32(V(H_0)+V(H_1))
```

or an outward upper bound. This joins two homothetic trials at total collision halfway along. By (BO1) we may take

```math
       \sigma(t)=\max((1-t)\sigma_0,t\sigma_1)
                     \ge \frac{\sigma_0\sigma_1}{\sigma_0+\sigma_1},
```

where $`\sigma_0,\sigma_1`$ are lower endpoint estimates. Determinant over trace can improve the lower estimate for the square at a query. Each scalar component of body $`i`$ is covered using the corresponding mass error divided by $`\sqrt{m_i}`$.

## Building a proposal

For zero gravity put $`K_i=B^{1/2}H_i B^{1/2}`$ and find the positive symmetric matrix $`M`$ with $`M K_0 M=K_1`$. In dimension two the formula is

```math
             M=\frac{K_1+\sqrt{\det K_0\det K_1}\,K_0^{-1}}
                        {\sqrt{\mathop{\mathrm{tr}}\nolimits(K_0 K_1)
                              +2\sqrt{\det K_0\det K_1}}}.
```

This follows from the two by two square-root formula. Here $`K_0`$ denotes a matrix, separately from the scalar norm bound in (BP3). The free motion in mass columns is $`Y(0)((1-t)\mathrm{Id}+t M)`$. This formula avoids taking a determinant after multiplying two poorly conditioned matrices. The proposal (`triangle_trial.py`) subdivides based on this free motion, using the relative speeds divided by lengths, pair frequencies and the symmetric rate norm. These indicators are used only to suggest a grid.

On each cell we Taylor-expand the six equations for $`F,S`$ at its midpoint. The initial guesses come from the free motion. We solve for continuity of all six entries at all inner knots and the two prescribed endpoint Grams. A complex-step Jacobian supplies Newton corrections. After higher-precision iterations the coefficients are rounded to rationals and linear terms enforce all joins exactly. The test (BP1)–(BP4) then starts afresh. Either proposal failure or a failed positivity check is inconclusive.

## A rapid encounter between two light bodies

Set $`T=G=1`$ and use masses $`10^{-10},2\cdot10^{-10},1`$. Put $`\epsilon=1/1000`$. Use the starting placement given by $`v=-1`$ and the **side lengths only** of the triangle given by $`v=3/2`$ in

```math
       (0,0),\qquad (\epsilon,v),\qquad
                        (2\epsilon/3,30+2v/3).
```

Here $`v`$ is a coordinate. No speed or time of passage is supplied. The center is at rest. A 99-cell proposal of degree 24, with shortest cell $`1/12288`$, gives a uniform coordinate allowance below $`4.4\cdot10^{-26}`$. A 124-cell calculation of degree 28 gives less than $`2.7\cdot10^{-32}`$. The directed Cartesian forward calculation (`cartesian_steps.py`) uses just the velocity enclosures of the first solve and the starting data. It proves exactly one interior minimum of the distance of the two light bodies on $`[0,1]`$, with

```math
  \begin{split}
     0.4000005756319928 &< t_{\min}<0.4000005756319932,\\ 0.0010004324799300 &< r_{\min}<0.0010004324799303 .
  \end{split}
```

The positive lower bound on the derivative of $`x_{01}\cdot\dot x_{01}`$ near this minimum exceeds six.

The reproduction program (`verify_triangle_arc.py`) also checks an asymmetric transition from $`(1,3),(-2,-1),(1,-1)`$ with masses $`3,4,5`$ to squared lengths $`(6,11,25)`$ in time one, with a nonzero center velocity. Two further tests use identical endpoint shapes and sizes. By uniqueness the time reverse has the same Gram path. Differentiation at the midpoint and horizontality force zero centered velocity there. The checks include these symmetries, a tilted equilateral example, two orders and grids in all four cases, interval comparisons with forward Cartesian integration, and defective trial functions. These experiments use the practical proposal. They do not measure the running time of the ellipsoid search in Theorem BO.
