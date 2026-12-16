# The energy curve of direct collapse

[Subject index](README.md#negative-energy-and-collapse-times) · [Reader’s guide](../NegativeEnergy.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_direct_fold.py)

**Research draft.** Lean checks the [strict bounds on the minimum](../../ThreeBody/StrictSize.lean#L88) for every nonequilateral triangle and the [equilateral count](../RadialLaunches.md). The general curvature tests in this draft still need review.

The [Lean proof](../TwoLaunches.md) gives an exact count on an explicit interval of negative energies for every triangle. The tests below aim to cover all energies for particular triangles.

<details>
<summary>Definitions and results used below</summary>

* [L · Bounding earlier lineups](lineup_bound.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

Fix the labelled noncollinear starting triangle, positive masses, $`G`$ and center velocity. A direct launch reaches total collision while staying off the line until that instant. Let $`E(T)`$ be the centered energy of the unique direct launch with duration $`T`$. We give tests on the **starting geometry alone** that determine the multiplicities of this entire curve, including its least energy. The tests cover an open set with three different masses and three unequal sides. They also cover every isosceles triangle with equal base masses and altitude at least $`4/9`$ of the base, for any positive apex mass. A velocity estimate in this section applies to all noncollinear starts.

## The count and two geometric tests

Write $`X`$ for the two mass-orthonormal columns in the plane, $`I=\mathop{\mathrm{tr}}\nolimits(X^tX)`$ and

```math
  r(X)=\sqrt{1-4\det(X^tX)/I^2}.
```

Here $`r`$ denotes the radius in the normalized **shape disk**. The mass radius at the prescribed endpoint is $`R_0=\sqrt{I_0}`$. With $`c_i=Gm_jm_k`$, $`b_i`$ representing the gap $`j,k`$, use $`U=\sum c_i/|X b_i|`$, $`U_0`$ its initial value and $`\kappa=\min \sqrt I\,U`$.

**Theorem AO.** Under either test below, the function $`\mathcal E(u)=E(u^{-1/2})`$ is strictly convex with strictly positive second derivative for every $`u>0`$. There is exactly one minimum $`E_*<0`$ at a finite duration $`T_*`$. The complete direct count is

| Energy $`e`$ | Number | Nature of the duration roots |
|:---|:---:|:---|
| $`e<E_*`$ | 0 | |
| $`e=E_*`$ | 1 | quadratic |
| $`E_*<e<0`$ | 2 | both simple |
| $`e\ge0`$ | 1 | simple |

The functions $`E_*,T_*`$ are computable on this domain and locally analytic in the data. For a nonequilateral placement,

```math
                 -U_0 < E_*<-\kappa/R_0 .
```

For an equilateral placement the two extremes agree with $`E_*`$. These are exact statements about real energies. A finite-precision measurement straddling $`E_*`$ need not select a row.

**Disk test.** Put $`L=\max m_i/\min m_i`$ and $`B=\max |b_i|^2/\min |b_i|^2`$, where $`|b_i|^2=1/m_j+1/m_k`$. Choose $`r<1`$ at least $`\max\{r(X_{\rm end}),(B-1)(1+L)\}`$. Define

```math
 \begin{gathered}
 g=\frac{1+r}{1-r},\qquad p=\frac{Lg-1}{Lg+1},\qquad W=L\sqrt{Bg},\\ \Delta=\frac{27}{32}\frac{(1-p^2)^3}{(1-3p^2/4+p^3/4)^2}
                       \frac{27W}{(2+W)^3}.
 \end{gathered}
```

It suffices that

```math
              r^2(2-r^2)<1-r^2,\qquad (2-r^2)\Delta>1 .          \tag{AO1}
```

For example the equal-mass disk of radius $`0.42`$ passes, as do all inputs with $`L\le5/4`$ and $`r(X_{\rm end})\le0.31`$. For this last check use $`B\le(1+L)/2`$, since two extreme reciprocal sums share their middle term. Use $`r=0.31`$ in (AO1).

**Meridian test.** Suppose the two base masses agree and the two side lengths to the apex agree. Let $`m`$ be the apex mass divided by one base mass, and let $`J`$ be the closed interval between $`1/4`$ and the squared base length divided by four times the squared side length. Put $`k(\theta)=\theta/(1-\theta)`$. It suffices that

```math
 \max_J k\ \le\ \min_{\theta\in J}
       \left(k(\theta)+\frac{1}{4m\,\theta^{3/2}(1-\theta)}\right). \tag{AO2}
```

The right side is evaluated by clamping the squared positive root of $`8m s^5+5s^2=3`$ to $`J`$. In particular, when $`m\le32`$ this covers every altitude at least that of the equilateral triangle on the same base. Indeed $`3/[4\theta^{3/2}(1-4\theta)]`$ has minimum greater than $`32`$ on $`(0,1/4)`$, attained at $`3/20`$.

A second sufficient condition for the same meridian is the following inequality with $`s=\max J`$.

```math
 \frac{3(m+2)(1-s)}{1+4m s^{5/2}}\ \ge\ 2-\frac1{4s^{3/2}}.      \tag{AO11}
```

Either (AO2) or (AO11) suffices. Their union allows very tall triangles and part of the range of flat triangles.

## The third variation behind the count

Reverse time from total collision and use the unit time interval. Put

```math
   K=\tfrac12\int_0^1\|X'\|^2 dt,\qquad V=\int_0^1 U(X)\,dt,\qquad
   a(u)=\min(uK+V),\qquad u=T^{-2}.
```

The endpoint is fixed. By the fixed-time theorem and the analytic direct chart, the minimizer is the direct motion. One has $`a(u)=W_T/T`$, $`a'=K`$, $`\mathcal E=2u a'-a`$. All variations below refer to an ordinary full-rank endpoint. To justify the differentiations, the chart in the analyticity proof for the two measurements gives bounded parameter derivatives of $`t^{-2/3}X`$ and of $`t^{1/3}X'`$ of every fixed order. Indeed its holomorphic contraction works on a complex neighborhood, and the integrated rotation equation has exponentially decreasing coefficients there. Cauchy estimates give the derivative bounds. Scaling allows $`u`$ to vary in a neighborhood of any positive value. All gaps are comparable to $`t^{2/3}`$ at zero. These bounds also justify variations of the Gram path by scalar multiples $`f(t)H(t)`$ with smooth $`f`$ vanishing at $`1`$.

Use $`H=X^tX`$ and the symmetric $`S`$ with $`X'=XS`$. The kinetic functional of $`H`$ is

```math
 K(H)=\frac12\int\mathop{\mathrm{tr}}\nolimits(H S^2)\,dt,\qquad H'=SH+HS.
```

Every nearby positive path of the indicated regularity lifts with the prescribed terminal factor by this equation. The possible singularity at zero causes no boundary contribution, since $`H=O(t^{4/3})`$, $`S=O(t^{-1})`$ and the same bounds hold for their parameter variations. Equivalently the integrand is the maximum over symmetric $`D`$ of $`\mathop{\mathrm{tr}}\nolimits(H'D-HD^2)/2`$. In direction $`R`$ let $`P`$ solve

```math
               HP+PH=R'-SR-RS .
```

The second and third directional derivatives of $`K`$ are $`\int\mathop{\mathrm{tr}}\nolimits(H P^2)`$ and $`-3\int\mathop{\mathrm{tr}}\nolimits(R P^2)`$. In the maximum formula substitution of $`S+\epsilon P`$ has error of order four for $`H+\epsilon R`$, because the maximizing argument differs by order two. For the derivatives used here the estimates after factoring $`t^{4/3}`$ out of $`H,R`$ and $`t^{-1}`$ out of $`S,P`$ are uniform down to zero.

Take $`R=-u\partial_u H`$, $`U_i=c_i/|X b_i|`$ and

```math
 \delta_i=\frac{b_i^t R b_i}{2 b_i^tH b_i},\qquad
 Q=-u^2 a''=\mathcal H[R,R],
```

where $`\mathcal H`$ is the path Hessian of $`uK+V`$. Stationarity gives $`\mathcal H[R,\cdot]=uK'[\cdot]=-V'[\cdot]`$, hence

```math
      Q=\int\sum_i U_i\delta_i
       =u\int\mathop{\mathrm{tr}}\nolimits(HP^2)+3\int\sum_i U_i\delta_i^2. \tag{AO3}
```

Differentiating the stationary value a third time gives
$`u^3 a'''=3u K''[R,R]-(uK+V)'''[R,R,R]`$. Terms with the second path derivative cancel by differentiated stationarity. The third derivative of $`V`$ is $`-15\int\sum U_i\delta_i^3`$. Combining these formulas with $`\mathcal E''=3a''+2ua'''`$ gives the identity

```math
 u^2\mathcal E''=
     6u\int\mathop{\mathrm{tr}}\nolimits(R P^2)
       +3\int\sum_i U_i\delta_i(1-6\delta_i+10\delta_i^2).       \tag{AO4}
```

Thus $`R\succeq0`$ throughout the arc suffices. The polynomial in parentheses is at least $`1/10`$.

In particular there is a quantitative lower bound under this positivity hypothesis. Test (AO3) by the path variation $`(1-t)H`$ and use Cauchy-Schwarz for the positive Hessian. Since $`I(t)\le2ta/u`$, one obtains

```math
  Q\ge \frac{(\int(1-t)U)^2}{u\int I+3\int(1-t)^2U}
     \ge\frac{2\kappa^2u}{9a^2},\qquad
  \mathcal E''(u)\ge\frac{\kappa^2}{15u a^2}.                   \tag{AO5}
```

The numerator estimate uses $`U\ge\kappa/\sqrt I`$ and $`\int_0^1(1-t)t^{-1/2}dt=4/3`$. The trial $`t^{2/3}X_{\rm end}`$ gives $`a\le 2uI_0/3+3U_0`$.

## The scaling variation

Keep $`u`$ fixed and vary the placement by multiplying the endpoint by a positive scalar. The derivative $`J`$ at scalar one satisfies $`J=X+3u\partial_u X`$ by homogeneity. Define matrices on the **physical** two-plane by

```math
 A=J X^{-1},\qquad M=\mathop{\mathrm{sym}}\nolimits A,\qquad
 G_x=XX^t,\qquad B_x=u A'G_x,\qquad n_i=X b_i/|X b_i|.
```

In particular

```math
 R=\tfrac23 X^t(1-M)X,\qquad n_i^t M n_i=1-3\delta_i .            \tag{AO6}
```

Here $`1`$ in a matrix formula denotes the identity. The following system holds for the variation by any terminal deformation, with $`M(1)=1`$ in the scaling case:

```math
 \begin{aligned}
   u M'&=\mathcal D_t B_x,&
   \mathcal D_t C&=\mathop{\mathrm{sym}}\nolimits(C G_x^{-1}),\\ B_x'&=3\mathcal C_t M,&
   \mathcal C_t N&=\sum_i U_i(n_i^t N n_i)n_i n_i^t .
 \end{aligned}                                                   \tag{AO7}
```

Indeed differentiating $`X'=XS`$ in the deformation gives $`B_x=u X (\delta S)X^t`$, symmetric. Differentiate again using $`uX''=-X\sum_i U_i b_i b_i^t/|Xb_i|^2`$ to obtain (AO7). The chart at zero gives $`B_x(0)=0`$. Also $`M(0)=0`$, because the leading equilateral factor at fixed $`u`$ is independent of the endpoint up to physical rotation.

For a fixed interior time $`b`$, $`B_x(b)=\mathcal R_b M(b)`$ for a positive definite self-adjoint operator on the three-dimensional space of symmetric matrices with trace inner product. In fact each terminal symmetric value $`N`$ at $`b`$ is realized by varying the endpoint there by $`N X(b)`$, by applying the direct chart to that prefix. The scaling variation restricted to this prefix need not itself have symmetric $`A(b)`$, but it solves the very same two-boundary problem for $`M`$. Its solution with any prescribed $`M(b)=N`$ minimizes

```math
 \int_0^b\{u\langle M',\mathcal D_t^{-1}M'\rangle
               +3\langle M,\mathcal C_t M\rangle\}\,dt          \tag{AO8}
```

among variations of this regularity vanishing at zero. This follows by integration by parts, with endpoint value of the form $`\langle N,B_x(b)\rangle`$. Both operators in (AO8) are positive definite, since the three rank-one projectors span. Polarization and uniqueness prove the assertion. Finiteness and the endpoint limit follow from the same chart estimates. In particular a uniform eigenvalue ratio bound $`K_0`$ on both coefficient operators gives that bound on $`\mathcal R_b`$. Compare the minimizing path for a unit endpoint with its image under a constant orthogonal map of the symmetric matrix space taking the endpoint to any other unit endpoint. The image is an admissible test in the integration-by-parts comparison.

## Why the disk test suffices

First the entire direct arc stays inside the prescribed disk. Write $`z_i`$ for the linear functions of the normalized mass Gram disk coordinates with

```math
       |X b_i|^2=\tfrac12 I |b_i|^2(1+z_i).
```

Their gradients have norm one and are obtained by doubling the arguments of $`b_i`$. Also $`\sum c_i |b_i|^2 z_i=0`$. At disk radius $`s`$ one has $`\max z_i\ge s/(1+L)`$ and $`\min z_i\le-s/(1+L)`$. Indeed orient the three gap vectors cyclically. Their positive dependence makes the three directions surround zero, and the pairwise angles are obtuse with absolute cosine at least $`1/(1+L)`$. The three gaps on the circle of doubled arguments are the three supplementary angles doubled, all at most $`2\arccos(1/(1+L))`$.

At $`s>(B-1)(1+L)`$ one has $`\mathop{\mathrm{tr}}\nolimits L(Y)-2U(Y)>0`$ for $`Y=X/\sqrt I`$, with $`L(Y)`$ the Newton force matrix. The sign is that of

```math
                 -\sum_i c_i |b_i|^2 z_i
                           [|b_i|^2(1+z_i)]^{-3/2}.
```

If there is only one positive term in the signed $`z_i`$ list, its squared-length factor $`|b_i|^2(1+z_i)`$ is larger than those of every negative term. If there is only one negative term, its factor is smaller than those of all positive terms. These follow from $`1+s/(1+L)>B`$ and $`B(1-s/(1+L))<1`$. This proves the sign using the vanishing weighted sum. At the equilateral limit that difference is zero. On the full-rank arc the normalized area $`\sqrt{1-s^2}/2`$ satisfies (L3), valid for every energy. An interior minimum outside the disk would have strictly negative second derivative, a contradiction.

Consequently $`G_x`$ and $`\mathcal D_t^{-1}`$ have eigenvalue ratios at most $`g`$. To bound $`\mathcal C_t`$, normalize its trace to three. In unit-mass coordinates the shape disk radius is at most $`p`$. Indeed the mass norm of centered relative positions is the minimum of $`\sum m_i|q_i-c|^2`$ over translations $`c`$, between the extreme masses times the corresponding unit-mass minimum. Apply this to every physical component along a direction. Hence the unit-mass physical covariance has eigenvalue ratio at most $`Lg`$.

For a unit-mass disk radius $`s\le p`$, divide the squared sides by their mean. They become $`1+s\cos(\phi+2i\pi/3)`$, with product at most $`1-3s^2/4+s^3/4`$. The Gram determinant of the three physical projectors $`n_i n_i^t`$ is twice the product of the three squared sines of the side angles. This follows by expanding their inner products $`(n_i^t n_j)^2`$. Using the triangle area, it is at least

```math
                \frac{27}{32}\frac{(1-s^2)^3}{(1-3s^2/4+s^3/4)^2}.
```

This decreases on $`[0,1)`$ by differentiation. The weight ratio $`\max U_i/\min U_i`$ is at most $`W`$. After normalization of their sum to three, their product is at least $`27W/(2+W)^3`$. To see this, vary each unnormalized weight separately on $`[1,W]`$. The product divided by the cube of the sum has its minimum at an endpoint in each variable, and checking the corners gives the claim. This proves the determinant lower bound $`\Delta`$ for the normalized $`\mathcal C_t`$.

For three positive eigenvalues summing to three with ratio $`K`$ of greatest to least, their product is at most $`4K/(1+K)^2`$, by maximizing in the middle eigenvalue. Since $`(g-1)/(g+1)=r`$, condition (AO1) therefore bounds $`\mathcal R_b`$ by a ratio $`K_0`$ with

```math
                  \frac{K_0-1}{K_0+1}<\sqrt{\frac{1-r^2}{2-r^2}}. \tag{AO9}
```

At an eigenvector $`v`$ of $`M`$ of unit length with eigenvalue $`\lambda`$ of greatest absolute value, put $`C=\mathcal D_b(vv^t)`$. Then

```math
 \langle C,M\rangle=\lambda\, v^t G_x^{-1} v,\qquad
 \frac{\|C\|_F^2}{(v^tG_x^{-1}v)^2}\le
             \tfrac12(1+1/(1-r^2)).
```

The latter follows by expanding the symmetric part and using the bound $`(g+1)^2/(4g)`$ on $`v^tG_x^{-2}v/(v^tG_x^{-1}v)^2`$. For a positive matrix with spectrum in $`[a,b]`$ this ratio bound follows from $`z^2\le(a+b)z-ab`$ on that interval. Write $`\mathcal R_b`$ as the midpoint of its extreme eigenvalues times $`1+`$ an operator of norm at most $`(K_0-1)/(K_0+1)`$. Equations (AO7), (AO9) and $`\|M\|_F\le\sqrt2|\lambda|`$ now give

```math
                        \lambda\,v^t M' v>0
```

whenever $`M\ne0`$. Thus the operator norm cannot have a positive interior maximum. At such a maximum, the fixed unit vector attaining the norm there would contradict the displayed strict derivative. As $`M(1)=1`$, (AO6) proves $`R\succeq0`$.

## Why the meridian test suffices

In Jacobi axes adapted to the label interchange the motion is diagonal with positive entries $`x,y`$, by reflection and direct uniqueness. The base length is proportional to $`x`$, and the squared side length is $`a x^2+b y^2`$ for fixed positive $`a,b`$. Set $`\theta=a x^2/(a x^2+b y^2)`$. Write $`U_b`$ for the base term and $`U_s`$ for the sum of the two equal side terms. Then $`U_b/U_s=1/(4m\sqrt\theta)`$. The variable $`\theta`$ stays in $`J`$. Indeed, writing $`\lambda_x=-x''/x`$, $`\lambda_y=-y''/y`$, the difference $`\lambda_y-\lambda_x`$ has the sign of the inverse cubed side length minus the inverse cubed base length, by direct subtraction of the two force equations. It has the sign of $`\theta-1/4`$. Now $`(y^2(x/y)')'=(\lambda_y-\lambda_x)xy`$ excludes a positive overshoot or negative undershoot of the endpoint range of $`x/y`$.

For the two diagonal entries of $`M`$, (AO7) gives

```math
 -u(\mathop{\mathrm{diag}}\nolimits(x^2,y^2) Z')'+3C Z=0,\qquad
 C=\mathop{\mathrm{diag}}\nolimits(U_b,0)+
       U_s\binom{\theta}{1-\theta}(\theta,1-\theta),
```

with $`Z(0)=0`$, $`Z(1)=(1,1)^t`$. Here $`C_{12}/C_{22}=k`$ and $`C_{11}/C_{12}`$ is the function minimized in (AO2). Choose $`v=\max_J k`$. The constant $`(1,-v)`$ has residual nonnegative in the first coordinate and nonpositive in the second. Thus $`Z_1\le1`$ and $`Z_2\ge-v`$. In detail, subtract the constant and test by the positive part of the first difference and the negative part of the second, the latter taken nonpositive. The off-diagonal coefficient is positive, so the form dominates the positive quadratic form on the truncated differences. The endpoint terms vanish and the residual sign forces both truncated parts to vanish. Applying the reversed comparison to $`(-1/v,1)`$ gives $`Z_2\le1`$. This again proves $`R\succeq0`$.

## A second meridian comparison

Use units in which the base masses and $`G`$ are one. For physical half-base $`d`$, altitude $`f`$ and side $`q=\sqrt{d^2+f^2}`$, write

```math
 x=\sqrt{2}\,d,\qquad y=\sqrt{2m/(m+2)}\,f,\qquad
 g_1=x^2,\quad g_2=y^2 .
```

The diagonal forces $`L_i=u\lambda_i`$ are

```math
 L_1=\frac1{4d^3}+\frac m{q^3},\qquad L_2=\frac{m+2}{q^3}.
```

Put $`N(t)`$ equal to the restriction of $`\mathcal R_t`$ to diagonal matrices, in the diagonal basis. This restriction is invariant by the reflection symmetry. Then

```math
 u\,\mathop{\mathrm{diag}}\nolimits(g_1,g_2) Z'=N Z,\qquad
 N'=3C-N\mathop{\mathrm{diag}}\nolimits(1/(u g_1),1/(u g_2))N .
```

For the differential equation, take two regular variations whose diagonal endpoint columns are independent at time $`t`$. They remain independent nearby and solve the same equations on every prefix. Differentiating the first identity on that neighborhood gives the second. Also $`N(t)=O(t^{1/3})`$ at zero by using the linear trial $`\tau N_0/t`$ in (AO8) for a unit terminal value $`N_0`$. Indeed $`g_i(\tau)=O(\tau^{4/3})`$ and $`C(\tau)=O(\tau^{-2/3})`$. Thus $`N_{12}>0`$. Its equation has the form $`K'=3C_{12}-bK`$ with $`b>0`$, so the initial contribution from any cutoff tends to zero and the forcing is positive.

Fix distinct $`i,j`$, set $`p=g_i'/(2g_i)-g_j'/(2g_j)`$ and suppose on the whole arc that

```math
                3(C_{jj}-C_{ij}^2/C_{ii})\ \ge\ g_j(L_j-L_i).
```

The equations of motion give $`u(g_j p)'=g_j(L_j-L_i)-u g_jp^2`$. Completing the square in (AO8) gives

```math
 \begin{aligned}
 &Z(t)^t N(t) Z(t)-u g_j(t)p(t)Z_j(t)^2\\ &\quad=\int_0^t\left[u g_i Z_i'^2+u g_j(Z_j'-p Z_j)^2
                 +3Z^t C Z-g_j(L_j-L_i)Z_j^2\right]\,d\tau\ \ge0 .
 \end{aligned}
```

The boundary term at zero vanishes since $`g_j p=O(t^{1/3})`$.

Consider $`F=(Z_i^+)^2+(g_j/g_i)(Z_j^-)^2`$. When $`Z_i>0>Z_j`$, the left side of the preceding equality is $`u g_i F'/2`$. When both entries are positive, $`Z_i'>0`$ by entrywise positivity of $`N`$. If both are nonpositive, the same square bound applied to a prefix variation with terminal entries $`0,Z_j(t)`$ gives $`N_{jj}\ge u g_j p`$. The extra contribution $`N_{ij}Z_i Z_j`$ to $`u g_i F'/2`$ is nonnegative. The remaining sign pattern has $`F=0`$. Thus $`F`$ is nondecreasing, and $`F(1)=1`$ proves $`Z_i\le1`$.

For $`j=1`$, the Schur complement in parentheses is $`U_b=1/(2d)`$ and $`g_1(L_1-L_2)\le U_b`$. Hence the altitude entry $`Z_2\le1`$ for **all** these triangles. For $`j=2`$ the complement is $`U_s(1-\theta)^2/(1+4m\theta^{5/2})`$, so division by $`g_2/q^3`$ gives precisely the inequality in (AO11) at the current $`\theta`$. Its left side decreases and its right side increases. Thus checking the upper endpoint suffices for $`Z_1\le1`$. In particular both bounds hold at every mass ratio if the altitude is at least $`4/9`$ of the base. Indeed $`\theta\le81/145`$, and after multiplication the difference has sign equal to that of

```math
       4-6\theta+1/(4\theta^{3/2})+m(3-2\theta-8\theta^{5/2}),
```

whose constant and linear coefficients in $`m`$ are positive there.

## Consequences and a bound without either geometric test

Under either test (AO5) holds. The limits of $`\mathcal E`$ are $`0`$ from below at zero and $`+\infty`$ at infinity by the direct graph theorem. Strict convexity proves the count and nondegenerate merger. A distinct time gives a different launch by uniqueness of the ordinary initial value problem before collision. The implicit function theorem applies to the minimum. To compute it, search for three positive rational durations with the middle energy strictly below both neighboring energies and negative. Arbitrarily narrow such brackets exist. Certified energies and convex extrapolation give converging bounds on the minimum. The exhaustive polynomial certificates for the graph give computability even when a particular numerical proposal fails.

At $`H=\kappa/R_0`$, the radial comparison (NC3) at $`P/2`$ gives energy strictly below $`-H`$ unless the placement is equilateral. Energy cannot equal $`-U_0`$ except at rest. A direct ejection coming to rest extends by reversal to a full-rank open arc from zero back to zero. The fixed-time comparison makes it minimizing. Replacing by the same radius at equilateral shape decreases the action strictly unless it was equilateral throughout. This proves the strict endpoint claims. For the equilateral case the radial brake realizes both equalities.

There is a useful **unconditional** consequence of (AO3). For any ordinary noncollinear endpoint,

```math
       \int\sum_i U_i(1-3\delta_i)^2\le V-3Q\le V.
```

Thus $`\|B_x(1)\|_F\le3V`$ by (AO7) and Cauchy-Schwarz. In the ordinary two-edge coordinates used in the rational checker, let $`H_0=(h_{ij})`$ be the raw Gram and let $`P_T`$ denote the symmetric scaled momentum at the prescribed placement. If $`X_{\rm raw}`$ is its edge matrix, then

```math
             \partial_T P_T=-\tfrac{2T}{3}
                    X_{\rm raw}^{-1}B_x(1)X_{\rm raw}^{-t}.
```

Indeed $`J=X+3u\partial_u X`$ gives $`\delta S=3u\partial_u S`$ and $`du/dT=-2u/T`$. The conversion to raw momentum is congruence by the square root of the edge mass matrix. Using $`V\le a`$, monotonicity of $`a`$ in $`u`$ and $`a(T^{-2})=2D(T)/T-3E(T)`$, we obtain for $`S_1\ge T>0`$

```math
 \max_{ij}|(P_{S_1}-P_T)_{ij}|
 \le (S_1^2-T^2)\,a(T^{-2})\,
                  \frac{\max(h_{11},h_{22})}{\det H_0}.            \tag{AO10}
```

The inverse row norms have squares $`(H_0^{-1})_{ii}`$. This estimate gives linear loss in the clock width, including for placements outside the two curvature tests. It does not imply positivity of the duration response there.

## Four resolved examples

In the [direct fold solver](../../checks/src/direct_fold.py) the initial search uses a local quadratic and secants only for proposals. At three times $`T_0<T_1<T_2`$ the [action test](../../checks/src/collapse_action.py) proves strict descent followed by ascent in the sampled energies. With $`u_i=T_i^{-2}`$ and true energies $`e_i`$,

```math
 0\le e_1-E_*\le\max\left\{
   (e_0-e_1)\frac{u_1-u_2}{u_0-u_1},\ (e_2-e_1)\frac{u_0-u_1}{u_1-u_2}\right\}.
```

Indeed each secant continued across the opposite interval lies below the convex graph there. A separate proof covers the whole duration box for the velocity, with (AO10) giving an additional enclosure. To locate a crossing we require strict opposite inequalities at its two ends.

Take the following placements in three-space.

* S has masses $`(8,9,10)`$, $`G=1/27`$, positions $`(0,0,0),(1,0,0),(13/20,9/20,3/5)`$. It passes (AO1) with $`r<0.267`$, $`\Delta>0.591`$.
* I has unit masses, $`G=1/3`$, positions $`(0,0,0),(1,0,0),(1/2,3/8,0)`$. It passes (AO2) outside (AO1).

For S the time $`T_*`$ is within $`10^{-9}`$ of $`1.0058523280625`$. Its energy satisfies

```math
     -9.579469011004478425 < E_*<-9.579469011004478418 .
```

For I the time is within $`10^{-9}`$ of $`0.7402393916875`$ and

```math
     -1.316935585733430508 < E_*<-1.316935585733430505 .
```

The two durations on each row have separate enclosures of width $`2\cdot10^{-12}`$. The printed centers are within $`2\cdot10^{-12}`$ of the roots. Signs describe the initial rate of change of size in the **incoming** problem.

| Case | Energy | First time | Second time | Signs |
|:---|---:|---:|---:|:---:|
| S | $`-9.579469011004`$ | 1.005852041955 | 1.005852614187 | $`-,-`$ |
| S | $`-9.575`$ | 0.978886015310 | 1.034226578181 | $`-,+`$ |
| I | $`-1.316935585733`$ | 0.740238854661 | 0.740239928718 | $`-,-`$ |
| I | $`-1.31`$ | 0.677452209766 | 0.814739360563 | $`-,+`$ |

All individual velocity component widths are below $`5\cdot10^{-10}`$ in S and $`2\cdot10^{-9}`$ in I. In the first row the first body's two initial $`x`$ velocities differ by more than $`3.91\cdot10^{-7}`$ at the same center velocity. Thus even the sign of the starting dilation together with the energy need not select the direct launch. The [replay](../../checks/research/verify_direct_fold.py) checks both cases and tests the interval transfer at two other placements outside the geometric tests.

For two more tests let the masses be $`(1,1,100)`$, $`G=1/102`$, base endpoints $`(0,0,0)`$ and $`(1,0,0)`$, and apex $`(1/2,f,0)`$. Both pass (AO11) outside (AO1) and (AO2). The times of minimum energy are within $`10^{-5}`$ of $`0.61012125`$ for $`f=4/9`$ and $`34.860678125`$ for $`f=10`$, respectively. The corresponding minimum energies obey

```math
 \begin{aligned}
 -2.940491988 &< E_*(4/9)< -2.940491987,\\ -0.19873162033598 &< E_*(10)< -0.19873162033596 .
 \end{aligned}
```

At $`f=4/9`$ and energy $`-2.9404`$, the two times are within $`10^{-6}`$ of $`0.605805125`$ and $`0.614495`$. The shorter fall starts by contracting, the longer by expanding. At $`f=10`$ and energy $`-0.19873`$, both start by contracting and their times are within $`10^{-6}`$ of $`34.734494125`$ and $`34.98771325`$. These checks use lengths $`152`$ and $`256`$ in logarithmic time. With the default mesh and tolerance the proposal fails to certify the minimum for both placements.

## Why the matrix condition cannot be universal

Take masses $`(1,2,10)`$, $`G=1/13`$, and positions $`(0,0,0),(1,0,0),(5/4,1/14,0)`$. At one fifth of the **incoming** duration, the squared first gap is greater than $`0.56334`$ for $`T=2/5`$ and less than $`0.55863`$ for $`T=9/20`$. These disjoint inequalities use the uniform path enclosures (`direct_history.py`) at a single specified fraction. Since $`R=(T/2)\partial_T H`$ at fixed time fraction, the mean value theorem forces a strictly negative quadratic form on the first gap vector somewhere between these durations. Thus even monotonicity of each individual squared distance fails.

The general sign of (AO4) for highly distorted placements remains a separate question. The matrix-positivity test supplies a sufficient condition. No upper bound of two for motions with earlier line-ups is implicit in this calculation.
