# An error bound throughout a fall

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [S5–S8 · Starting at a triple collision](ejection_chart.md)
* [BJ · How much work to find a direct collapse?](polynomial_collapse.md)

</details>

There are two ways to recover a complete trajectory from a certificate of collapse. One uses a gap between action bounds. The other starts at the limiting shape and retains the direction of a labeled side. Both work in a fixed system of Cartesian axes. Positions have a meaning at total collision, although their time derivatives generally diverge there.

## A position estimate from a velocity calculation

**Proposed theorem BL.** Consider the two-edge variables and the piecewise polynomial test in the direct velocity theorem. Measure time $`t`$ from the ejection and normalize its range to $`[0,1]`$, so that the potential coefficients contain the factor $`T^2`$. Let $`P_0`$ bound the integral in (5), including its infinite tail. For the actual minimizing ejection $`X`$, set $`x=-\log t`$, $`S=R(x)/t`$, $`C=B^{-1}`$, and

```math
              K\ge\|C^{1/2} R(0) C^{1/2}\|_{\rm op}.
```

Start a continuous piecewise polynomial $`\widehat X`$ in $`x`$ at $`X(1)`$, and stop it at some $`L>0`$ where the constant test tail begins. Let

```math
   \rho\ge\int_0^L\|\widehat X_x+\widehat X R C\|_B\,dx,\qquad
   b_L\ge\|\widehat X(L)\|_B .
```

Use zero after this cutoff. Then

```math
 \begin{split}
  \|X(e^{-x})-\widehat X(x)\|_B
   &\le \sqrt{2P_0(1+K)}+(1+K)\rho
       + b_L\,{\bf1}_{\{x>L\}} .
 \end{split}                                                    \tag{BL1}
```

The center moves uniformly. Divide the bound by $`\sqrt{m_i}`$ for the error in a coordinate of body $`i`$. The incoming elapsed fraction is $`1-e^{-x}`$. At fraction one all three positions equal the terminal center exactly.

**Proof.** The dual lower bound used for (5) is obtained by completing the kinetic square and subtracting the minimum of the remaining scalar terms. Those terms have nonnegative remainders. A trial upper bound minus the dual lower bound is at most $`P_0`$. Thus

```math
              \tfrac12\int_0^1\|\dot X-X S C\|_B^2\,dt\le P_0.
                                                                  \tag{BL2}
```

The singular boundary term at zero vanishes since $`R`$ is bounded and $`X=o(\sqrt t)`$. This also holds for each restriction $`[0,t_0]`$, retaining all the nonnegative remainders on this shorter interval.

The matrix $`A=C^{1/2}S C^{1/2}`$ satisfies $`\dot A+A^2\preceq0`$ cell by cell and is continuous on $`t>0`$. By the scalar comparison leading to (BJ8), a backward propagator of $`\dot Z=Z S C`$ from $`u`$ down to $`t`$ has mass operator norm at most

```math
                M(t,u)=\frac{1+K(1-t)}{1+K(1-u)} .
```

Its square integrates over $`t\le u\le1`$ to $`(1-t)(1+K(1-t))`$. Apply variation of constants and Cauchy–Schwarz to (BL2). This gives the first term in (BL1). Apply the bound $`1+K`$ to the integrable polynomial defect to obtain the second. To treat the omitted tail, first continue the trial by the exact linear equation from its last value. There $`R-R C R`$ is positive definite by the three positive weights. The eigenvalues of $`C^{1/2}R C^{1/2}`$ belong to $`(0,1)`$, so this continuation contracts in mass norm as $`x`$ increases. Discarding it incurs at most $`b_L`$.

The direct history calculation (`direct_history.py`) uses a local variable $`z`$ from zero to one on each cell of length $`\Delta x`$. It proposes coefficients from the linear equation by rounding with a common denominator. It then recomputes the full polynomial
$`\widehat X_z+\Delta x\,\widehat X R C`$, **including every high degree** created by the product. The sum of the absolute values of all coefficients in all entries, multiplied by $`\sqrt{\mathop{\mathrm{tr}}\nolimits B}`$, bounds this cell's contribution to $`\rho`$. Each new starting value is the exact sum of the preceding coefficients. An upper bound for $`K`$ is $`\sqrt{\mathop{\mathrm{tr}}\nolimits((R(0) C)^2)}`$.

To read a rational time fraction, range-reduce the remaining fraction $`t`$ to $`2^{-j}a`$, $`1\le a\le2`$. Use the power series for twice the inverse hyperbolic tangent at $`(a-1)/(a+1)`$ and at $`1/3`$. The remainder after $`n`$ terms is bounded by $`(9/4)3^{-2n-1}`$ in either case. Intersect the resulting interval for $`x`$ with every relevant cell and take a hull, including the constant tail if necessary. This rule also works for an interval of queries. Arithmetic errors in a readout and uncertainty in the physical center are added separately. In particular (BL1) bounds the approximation error for **each** time. It does not bound the physical distance traveled over an interval.

## A velocity estimate at any ordinary time

Write $`S_*(t)`$ for the exact horizontal rate at a point $`0<t\le1`$. Write $`U_*`$ for (BJ1), using the greatest covered duration if a bracket is supplied. For any $`0<h\le1/2`$,

```math
            \|X(t)(S_*(t)-S(t))X(t)^t\|_F
                         \le 2(P_0/h+3U_* h).                    \tag{BL3}
```

In fact the exact path on $`[0,t]`$ has a supporting action plane of slope $`S_*(t)/2`$. The dual test on this interval gives a lower plane of slope $`S(t)/2`$, within $`P_0`$ at the true endpoint by the nonnegative remainders. Vary the whole restricted path on the left by $`(\mathrm{Id}\pm hD)^{1/2}`$ with $`D`$ symmetric of unit Frobenius norm in the physical plane. The change of terminal Gram is $`\pm h X(t)^t D X(t)`$. The kinetic term is affine and the error from linearizing the potential is at most $`3U_* h^2`$, as in (BJ6). The linear term equals the supporting slope since both signs can be tested. Comparing the two signs with the lower plane proves (BL3).

Let $`\sigma`$ be the least singular value of $`Y=X(t)B^{1/2}`$ on its two columns. Divide (BL3) by $`\sigma T`$ for a bound on the mass error of the trial physical edge velocity $`-X(t)S(t)C/T`$. Indeed $`X(S_*-S)X^t`$ is the product of $`X(S_*-S)C^{1/2}`$ and $`Y^t`$. Compute a lower bound for $`\sigma^2`$ by determinant over trace. One can always use $`t^2`$ times a lower bound for the terminal $`\sigma^2`$, by the monotonicity in (BJ2). Use the enclosed true $`X(t)`$ in the trial velocity. This gives an absolute velocity enclosure for all pre-collision queries. It can be very wide close to the singularity.

## An independent lift through line-ups

For a solution certified by the equilateral chart, retain the normalized Jacobi columns $`(x,y)`$ from (S5). View them as a unit column $`Z=(x,y)^t`$ of two complex numbers and use the real-linear matrix function

```math
        A(S)=\begin{pmatrix}S_1&S_2-i S_3\\S_2+i S_3&-S_1\end{pmatrix}.
```

Then $`ZZ^*=(\mathrm{Id}+A(S))/2`$. Zero spin and unit length give $`Z^*Z'=0`$. Differentiate the projector and apply it to $`Z`$ to get

```math
        Z'=\tfrac12 A(S')Z,\qquad
        (\dot X,\dot Y)^t_{\rm in}
             =-r^{-1/2}\big(Z/u+\tfrac12 A(W)Z\big),              \tag{BL4}
```

where $`X,Y`$ here are the two unnormalized Jacobi vectors, prime means derivative in log radius, and the dot refers to physical time. Conversely, the horizontal lift from one chosen point in the fiber satisfies this linear equation and is therefore unique. It remains regular at an ordinary line-up. The computation requires the expanding ejection clock and excludes a binary in this chart.

There is no need to start integration with an unknown orientation at infinite depth. At a finite cut near the pole choose $`x=\sqrt{(1+S_1)/2}`$ real positive and $`y=(S_2+iS_3)/(2x)`$. Append (BL4) to the twelve real equations (S5) and integrate the polynomial system with the same residual test. Conjugate both columns if an orientation reversal is needed, then use the phase taking the final unit column to the observed initial placement. For unit columns $`Z_1,Z_2`$ in the same fiber this multiplier is $`Z_1^* Z_2`$.

For the entire remaining tail use the analytic chart of (S6)–(S7) with its three positive rates $`\lambda`$. Choose the same section at the pole for $`Z_0`$. In multi-index notation its horizontal extension is given by

```math
 (\alpha\cdot\lambda) Z_\alpha=
      \tfrac12\sum_{0<|\beta|,\ \beta\le\alpha}
              (\beta\cdot\lambda) A(S_\beta)Z_{\alpha-\beta}.
                                                                  \tag{BL5}
```

Here the four real components of the columns are expanded as real analytic functions. The coefficients of the real linear operator in (BL5) extend by complexification of these four coordinates. Let $`D(a)`$ be the sum of the absolute weighted coefficients of the three nonconstant shape polynomials at polyradius $`a`$, and $`\Delta(2a)`$ the error in (S7) there. The test in the lift calculation (`pole_history.py`) is

```math
                       D(a)+24\Delta(2a)\le1 .
```

Indeed the sum of the three omitted weighted coefficient norms is bounded by $`3\sum_{\alpha\ge0}2^{-|\alpha|}\Delta(2a)=24\Delta(2a)`$ by Cauchy. Each row of the real form of $`A`$ contains exactly one occurrence of each of the three entries up to sign. Since $`\beta\cdot\lambda\le\alpha\cdot\lambda`$, the maximal absolute coefficient sum over the four components of $`Z`$, truncated at order $`m`$, is at most one plus half its value at $`m-1`$. Hence it is at most two, uniformly in $`m`$. The error after degree $`m`$ at arguments of maximum modulus $`u_0<a`$ is bounded componentwise by $`2(u_0/a)^{m+1}`$. This proves convergence and the differential equation. Uniqueness with the limiting column follows by integrability of $`S'`$ from minus infinity. Match the two phases at the cut, using the same reflection as in the finite calculation.

In particular the limiting normalized configuration has a certified direction. At the physical collision all edges vanish. The limiting direction refers to the approach, and does not specify an outgoing solution.

## Checks in physical coordinates

The history verifier (`verify_histories.py`) computes from rational initial placements. Its first control is the tilted equilateral triangle $`(0,0,0),(1,1,0),(1,0,1)`$ with masses $`1,2,5`$, $`G=1`$ and a moving center. At zero centered energy the duration is $`2^{3/4}/6`$. At elapsed fraction $`1-s^3`$, positions relative to the center equal their initial values times $`s^2`$ and relative velocities equal those starting positions times $`-2/(3Ts)`$ for $`s>0`$. The verifier compares points and intervals, including a point in the discarded tail and the common position at $`s=0`$.

Here are upper bounds in (BL1) rounded up, per coordinate and uniform in time. The second and third columns specify the input and the number of finite log-time cells. The force constant is one.

| Triangle and masses | Duration | Cells | Position error |
|:--|--:|--:|--:|
| Tilted equilateral, $`1,2,5`$ | $`2^{3/4}/6`$ | 160 | $`9\cdot10^{-22}`$ |
| Right triangle, $`3,4,5`$ | 1 | 164 | $`2.8\cdot10^{-17}`$ |
| Right triangle, $`3,4,5`$ | 2 | 164 | $`2.3\cdot10^{-17}`$ |
| Thin isosceles, $`1,1,1`$ | 1 | 244 | $`2.7\cdot10^{-14}`$ |
| Scalene, $`1,1.01,1.02`$ | direct at $`E=1`$ | 176 | $`1.4\cdot10^{-18}`$ |

The right triangle has vertices $`(1,3),(-2,-1),(1,-1)`$. The two durations give positive and negative centered energy respectively. The isosceles triangle has base from $`(0,0)`$ to $`(1,0)`$ and height $`10^{-6}`$. Its large factor $`1+K`$, about $`1.65\cdot10^6`$, is included in the estimate.

For the scalene triangle $`(0,0),(1,0),(0.49,0.05)`$ take the direct row of the three-launch table (`collapse_launches.json`). Supply its duration bracket of width $`10^{-28}`$ to the action solver. Independently solve from the pole. Compare the physical positions and velocities at 19 depths from zero to 80, where depth is $`\log(r_{\rm initial}/r)`$. Compute the remaining time directly as $`b r^{3/2}`$ when forming elapsed fractions. The intervals overlap at all 19 depths. The largest position interval width from the action method in this check is below $`3\cdot10^{-18}`$. At depth 8 the maximum velocity interval width is below $`7\cdot10^{-12}`$, at depth 24 it is about $`0.157`$, and at depth 80 it exceeds $`10^{37}`$. The last comparison of velocities carries little information. The chart, which keeps the factor $`r^{-1/2}`$ separate, is more useful there.

For all three motions the verifier repeats the pole calculation with different precisions, truncation orders and cut depths. The limiting normalized Jacobi components agree within the enclosures. For orientation, consider the side from body 0 to body 1 relative to its initial direction. In order of direct, early and late line-up, the limiting angles in degrees are approximately $`0.430353`$, $`-0.345881`$ and $`-0.119219`$. The sign and separation tests use interval components of the unit vectors. These angles are rounded for display. A further forward calculation starts with the verified velocity boxes and uses the spatial regularization. The 216 planar position and velocity component comparisons, at six depths for each motion, agree, with forward widths below $`3\cdot10^{-9}`$. These comparisons test consistency. Existence is proved by the action and shooting tests, and the assertion that the example has no further solutions requires the velocity cover.
