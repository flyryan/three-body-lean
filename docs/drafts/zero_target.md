# Computing a zero-energy launch

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [X · A second mass threshold at zero energy](zero_boundary.md)

</details>

Here is a quantitative test of the distinction between ray limits and the other zero-energy launch rules. It includes the exact mass at which the two real decay rates merge. All motion in this calculation is on the isosceles invariant set, with both Jacobi coordinates nonzero along the entire forward ray. The classification in Theorem X allows arbitrary masses and shapes.

Let the outer bodies have masses one, the middle one mass $`M`$ and

```math
   55/4\le M<221/12,\qquad G=\frac{2\sqrt2}{9(4M+1)} .
```

The first mass-orthonormal Jacobi column points horizontally from left to right, the second vertically from the outer midpoint to the middle body. Their lengths are $`r\cos\phi,r\sin\phi`$ respectively, with $`r=\sqrt I`$. The normalization makes $`r_*=1`$ at the Euler limit. Use $`s=(3/2)\log r`$, $`x=\sin\phi`$ and $`p=dx/ds`$, with positive radial velocity. The potential at radius one is

```math
 V=\frac{2}{9(4M+1)}
       \left[(1-x^2)^{-1/2}+4M(1+2x^2/M)^{-1/2}\right].
```

Time is recovered from the increasing radius by

```math
        v=\sqrt r\,\dot r=\sqrt{\frac{2V}{1+9p^2/(4(1-x^2))}},
        \qquad dt/ds=\frac{2r^{3/2}}{3v}.
```

The horizontal and vertical scaled speeds in the mass coordinates are
$`v(\sqrt{1-x^2}-3xp/(2\sqrt{1-x^2}))`$ and $`v(x+3p/2)`$ respectively. No radial equation is discarded: at zero energy the shape equation and positive radial speed imply it by differentiation of energy.

## A convergent expansion from infinity

Write $`c=2/M`$ and

```math
   B(t)=\frac{(1-t)^{-1/2}-8(1-t)(1+ct)^{-3/2}}
                {(1-t)^{-1/2}+4M(1+ct)^{-1/2}}.
```

The horizontal shape equation is
$`\phi_{ss}=(1+9\phi_s^2/4)(2V_\phi/(9V)-\phi_s/3)`$.
Substituting $`x=\sin\phi`$ gives

```math
  x_s=p,\quad (\partial_s+\alpha)(\partial_s+\beta)x=N(x,p),\quad
  N=\tfrac29 x[B(x^2)-B(0)]
               +\frac{((B(x^2)/2-1)x-3p/4)p^2}{1-x^2}.          \tag{X8a}
```

Here $`\alpha=(1-\sqrt{1-56/(4M+1)})/6`$, $`\beta=1/3-\alpha`$ and
$`\alpha\beta=-2B(0)/9`$. We seek a convergent pair of odd power series $`(x,p)`$ in the following two variables:

```math
 \begin{array}{c|c|c|c}
    &z_1&z_2&x_{\rm lin}\\ \hline
 \alpha<\beta&a e^{-\alpha s}&b e^{-\beta s}&z_1+z_2\\
 \alpha=\beta&(b+as)e^{-\alpha s}&(a/\epsilon)e^{-\alpha s}&z_1
 \end{array}
 \qquad \epsilon=1/24 .
```

These give exactly the coefficients in (X1), since $`u=x\sqrt{1-x^2}`$ differs from $`x`$ only cubically. Put $`D=-\alpha z_1\partial_1-\beta z_2\partial_2`$, adding $`\epsilon z_2\partial_1`$ at equality. Use $`p_{\rm lin}=D x_{\rm lin}`$. On each odd homogeneous degree $`n\ge3`$ apply $`(D+\alpha)^{-1}`$ then $`(D+\beta)^{-1}`$ to the already determined degree-$`n`$ part of $`N`$. This gives $`x_n`$, with $`p_n=Dx_n`$. Only smaller input degrees have been used. The implementation (`zero_target.py`) performs this recursion with outward interval arithmetic, resolving the triangular Jordan matrix directly at equality.

For rigor take the norm given by the sum of absolute coefficients weighted by $`\rho^n`$, using the maximum of the two component norms. The solution operator from $`N`$ to the nonlinear parts of $`x,p`$ has norm at most

```math
     C=\begin{cases}
          1/(2\alpha(3\alpha-\beta)),&\alpha<\beta,\\
          24,&\alpha=\beta.
        \end{cases}
```

In the simple case the multiplier is bounded by
$`\max(1,\zeta)/((\zeta-\alpha)(\zeta-\beta))`$ for $`\zeta\ge3\alpha`$. In the double case the inverse of either factor has norm at most $`1/(n/8-1/6)`$ by the finite geometric series in the nilpotent part, of norm $`\le n/24`$. For the $`p`$ bound use $`D=(D+\alpha)-\alpha`$. These estimates give the stated constant including $`n=3`$.

For any norm bound $`l\le1/4`$ on the inputs, $`\|N\|\le3l^3`$. Indeed for $`\|t\|\le1/16`$ the changes in the numerator and denominator of $`B`$ from their constant terms have norms at most $`16\|t\|`$ and $`18\|t\|`$. Use the binomial majorants $`2\|t\|`$ for the change of an inverse square root and $`3c\|t\|`$ for the change of $`(1+ct)^{-3/2}`$, the latter by bounding the $`n`$th coefficient by $`n+1`$ and using $`c<1/6`$. The denominator starts at $`1+4M\ge56`$. Thus $`\|B-B(0)\|\le\|t\|/2`$, $`\|B\|\le1/4`$ and the cubic bound follows. On the ball of radius $`R\le1/32`$ the derivative norm is at most $`24R^2`$ by Cauchy's inequality on complex lines using radius $`R`$ and the bound for $`2R`$.

Choose $`R`$ with $`24CR^2<1/2`$ and take $`\rho=R/4`$. The linear pair has norm at most $`R/2`$, so the equation for the whole pair is a contraction mapping the ball of radius $`R`$ into itself. For $`q=\max(|z_1|,|z_2|)/\rho<1`$ and last odd degree $`n`$ the error in either component is at most

```math
                            3CR^3 q^{n+2}.                         \tag{X8b}
```

Normalization of the variables by $`\rho`$ **before** interval evaluation prevents loss of accuracy from large coefficients at the upper edge where $`3\alpha-\beta\downarrow0`$.

For distinct rates and $`a>0`$, $`x_{\rm lin}\ge(a+\min(0,b))e^{-\alpha s}`$ for $`s\ge0`$. At equality $`a\ge0`$ gives $`x_{\rm lin}\ge b e^{-\alpha s}`$, while the variable norm falls at least as fast as $`e^{-s/8}`$ by the triangular equation. The nonlinear remainder is bounded by (X8b) with $`n=1`$, with at least three times the corresponding norm decay rate. Thus it suffices that the indicated leading lower coefficient exceed $`3CR^3 q(0)^3`$. This proves positivity of $`x`$ for the entire infinite interval. The other coordinate is positive by $`\|x\|<1`$. The size clock has infinite physical duration since $`v`$ tends to $`2/3`$.

## Applying the boundary condition away from the line

At a fixed positive size-clock value $`S`$ use the shifted coefficients $`(a e^{-\alpha S},b e^{-\beta S})`$ or $`(a e^{-\alpha S},(b+Sa)e^{-\alpha S})`$ for the double root. The preceding power series and positivity check supply the whole tail. Integrate (X8a) backward to size one, adjoining

```math
       U=(1-x^2)^{-1/2},\quad W=(1+cx^2)^{-1/2},\quad
       J=(U+4M W)^{-1}
```

by polynomial differentiation. Check all denominators and both column lengths on every cell. For a chosen rule $`b=k a-m`$ use two rational values of $`a`$ giving opposite signs of the error in $`x(0)`$ at the prescribed height. An interval run over their entire bracket verifies regularity, positivity and hence the continuity needed for the intermediate value theorem. Theorem X proves uniqueness. The same interval run gives the velocity enclosure. Root guesses and secant updates have no evidentiary role.

The following table uses $`x(0)`$ as the shape coordinate, $`r(0)=1`$, $`p(0)=dx/ds`$ at the start. The two last columns are within $`10^{-10}`$ of the exact values.

| $`M`$ | $`x(0)`$ | $`k`$ | $`m`$ | $`a`$ | $`p(0)`$ |
|---:|---:|---:|---:|---:|---:|
| 14 | 0.2 | 1 | 0 | 0.0995293451 | $`-0.0336197212`$ |
| 14 | 0.4 | 1 | 0 | 0.1966686550 | $`-0.0684591921`$ |
| 14 | 0.4 | 2 | 0.05 | 0.1482713922 | $`-0.0702492180`$ |
| 13.75 | 0.2 | 4 | 0 | 0.0418350420 | 0.0038991131 |
| 13.75 | 0.2 | 8 | 0 | 0.0235416041 | $`-0.0118605314`$ |
| 13.75 | 0.4 | 8 | 0 | 0.0417700360 | $`-0.0369171633`$ |
| 17 | 0.2 | 1 | 0 | 0.0984738724 | $`-0.0337315410`$ |

For example, with $`M=14`$ the rule $`b=a`$ selects different slow coefficients at the first two triangles. A ray limit would select the same coefficient. In the two rows with $`M=13.75`$ and $`x(0)=0.2`$, the normalized height initially changes in **opposite directions**. Each ray stays strictly on the same side of the line and approaches the same Euler shape at infinity.

The verification (`verify_zero_target.py`) uses degree 31 for the tail and a 320-bit dyadic grid for the seven rows. Backward steps of length $`1/4`$ and order 48 start at $`S=76,96,105`$ for $`M=14,13.75,17`$ respectively. A separate integration from the resulting initial velocity uses the mass-position equation, with $`Y=X/r`$, $`Z=\sqrt r\,\dot X`$, $`H=1/\langle Y,Z\rangle`$:

```math
         Y_s=2(HZ-Y)/3,\qquad
         Z_s=Z/3+(2/3)H\,\nabla U(Y).
```

It checks both $`x,p`$ at each of 48 common sizes in every run. The analytic tests also cover $`M=55/4+10^{-40}`$ and $`M=221/12-10^{-8}`$ at smaller initial heights. The local method can require a smaller chart near either threshold. A failed inequality is inconclusive. The proof of which distant targets realize these launch rules uses (X7)–(X9) and is separate from the velocity computations.
