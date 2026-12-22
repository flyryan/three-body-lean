# Zero shear at equal exterior gaps

> **Experimental.** Candidate elimination at zero shear. The [formal proof](README.md#zero-shear) reaches a necessary system. Its exclusion below is still open in Lean.

**Calculation, 21 December 2026.** The proposed exclusion concerns a turning plane with limiting gaps proportional to $(1,r,1)$ and masses different from their reversal. At zero shear, the first eleven volume coefficients appear to rule out every such solution. The sixth through eleventh coefficients give six equations. Three large eliminants leave six candidate positive values of $r$. The equations that survive a zero pivot rule them all out.

The [Lean result](LineApex/Apply.lean) starts with a formal recurrence and proves the necessary equations through order eleven. The [exact calculation](review/elimination-probes/rebuild.sh) below uses integer polynomials and finite fields. The full implication from a Newtonian motion to the exclusion is still being formalized. The [other shear](MirrorSign.md) has a different argument.

## A signed change of scale

Work on columns of four particle values modulo a common translation. Let

$$
\begin{gathered}
 X=(0,1,1+r,2+r),\\
 T_0=(0,0,1,1),\qquad E=(0,1,1,0),\\
 T=T_0+eE.
\end{gathered}
$$

The bracket $[T^i E^j]$ uses slopes. For each $a<b$, put $d=X_b-X_a$ and

$$
 q=\frac{1}{d^2}
 \left(\frac{T_b-T_a}{d}\right)^i
 \left(\frac{E_b-E_a}{d}\right)^j .
$$

Add $\mu_bq$ at $a$ and $-\mu_aq$ at $b$. The [central mass equations](MirrorSign.md#the-central-mass-family) give $[1]=(1+r/2+h)\mathbf 1-X$, $0<r<3/2$, $\mu=C+hB_0$. Reversal sends $h$ to $-h$. The skew force matrix is invertible, so an unpaired order gives $h\ne0$.

Write $P=[T]_E$, $K=[T^2]_E$, subscripts denoting coordinates in $X,T,E$. The [zero-shear eigenline exclusion](../../albouy/Wintner/uneven/masses/spacing/profiles/LineZero/Chart.lean) gives $P\ne0$ on a true solution. This qualification matters when removing spurious factors. The first-order transverse column will be

$$
 Y=-\frac K2 X+PT,\qquad Z=[Y].
$$

Here is the normalization in the notation of the original [family](../../albouy/Wintner/uneven/LineGuard/Orbit.lean). At $X^{\ast}=2X$ write $m^{\ast}=8\ell\mu$, with contraction rate $\ell>0$. Use $t_{\ast}$ for the last entry of the shape column. Then

$$
\begin{aligned}
 k&=(\delta-t_{\ast})/2,\\
 d&=((2+r)\delta-rt_{\ast})/2,\\
 p^{\ast} X^{\ast}+(0,0,\delta,t_{\ast})
   &=(2p^{\ast}-k)X+dT_0+kE .
\end{aligned}
$$

If $d\ne0$, take $e=k/d$. If $d=0$, exchange $T_0,E$, take $T=E$ in the original notation and replace $d$ by $k\ne0$ in the scaling. This is the direction at infinity.

Set $c=a\ell\ne0$. Substitute $\tau/c$ for the old parameter and multiply the three position columns by $1/2,cP/d,c/2$. The inverse cube for an edge gains a factor eight. In the coefficient of order $n$ the determinant gains the nonzero factor $c^{2-n}P/(4d)$. This is a formal substitution valid for either sign of $c$. The first coefficients are now $0,Y,X$ by the [fifth equation](../../albouy/Wintner/uneven/LineGuard/Fifth.lean), which requires $2pP+d'K=0$ for $Y=pX+d'T$, here $d'=P$. The three weights of the squared norm become

$$
 1,\qquad R=\left(\frac{d}{2cP}\right)^2,\qquad
 W=\left(\frac{g}{c}\right)^2 .
$$

## Five eliminants that survive singular pivots

In the basis $X,Y,Z$ let $V_n$ be the coefficient of order $n$ of the determinant divided by $R$. Equivalently take the determinant in relative particle coordinates and divide by $R\det(X,Y,Z)$. For the force recurrence use the moment of each slope monomial. In particular $[1]=-X$, $[Y]=Z$, $[Y^2]_Z=0$ modulo translations. One way to generate the inverse cube is to divide the squared length by its initial value to obtain $Q=1+O(\tau)$, then solve

$$
 2QF'+3Q'F=0,\qquad F(0)=1 .
$$

The [generator](review/elimination-probes/eleven.py) gives 348 monomials in row eleven. The [Lean calculation](LineApex/Check.lean) checks both coverage of the required moment indices and equality with the signed determinant. An independent test in absolute particle coordinates uses no projected moment tables.

Write $G=V_6$. The [earlier equations](Ribbon.md#the-two-free-scales) and the new row have the following form.

$$
\begin{aligned}
 V_7&=B+HR,\\
 V_8&=a_0+bR+DW,\\
 V_9&=J(R)+j(R)W,\\
 V_{10}&=K_0(R)+k_0(R)W+CW^2,\\
 V_{11}&=\sum_{i+j\le3,\ j\le2} L_{ij}R^i W^j .
\end{aligned}
$$

The polynomials $J,K_0$ have degree at most two and $j,k_0$ degree at most one. An [exact relation](LineApex/Height.lean) gives

$$
 C=\lambda D-\frac{4105}{9408}G,
 \qquad \lambda=-\frac{895}{672}.
$$

Thus subtracting $\lambda W V_8$ and using $G=0$ makes row ten $K_0+k_1W$ with $k_1=k_0-\lambda(a_0+bR)$. No inversion of $D$ is involved.

For a polynomial $p$ of degree at most $m$, define $p^{[m]}=\sum_i p_i(-B)^i H^{m-i}$. Put $V=Ha_0-bB$. The first three necessary conditions are

$$
\begin{aligned}
 S_9&=D J^{[2]}-V j^{[1]}=0,\\
 S_{10}&=D K_0^{[2]}-V k_1^{[1]}=0,\\
 S_{11}&=\sum_{i,j}L_{ij}(-B)^i(-V)^j\\
 &\qquad\cdot H^{3-i-j} D^{2-j}=0.
\end{aligned}
$$

Indeed $HR=-B$ and $HDW=-V$. If a pivot is zero, some of this information can disappear. Retain two additional equations. First, eliminating $W$ between rows nine and ten before applying the first relation gives

$$
 S_d=k_1^{[1]}J^{[2]}-j^{[1]}K_0^{[2]}=0 .
$$

Second, set $p=DJ-(a_0+bR)j$ and $q=DK_0-(a_0+bR)k_1$. Write $m_{ij}=p_iq_j-p_jq_i$ for their coefficient minors, padding both to degree two. Their common root forces

$$
 S_c=m_{02}^2-m_{01}m_{12}=0 .
$$

The [homogeneous proof](LineApex/Result.lean) uses a nonzero first coordinate of the scale triple. Neither $H$ nor $D$ needs to be nonzero.

## From five equations to four univariate factors

For a finite direction put $t=re$. First suppose

$$
 t\ne0,\qquad t^2\ne1,\qquad (2+r)^2t^2\ne r^2 .
$$

The remaining directions are treated below. Use $v=t^2$ and $z=h/t$. The [calculation of the moments](review/elimination-probes/derive.py) gives rational functions of $r,t,h$ with denominators strictly positive for $r>0$. It keeps the full signed masses, including the common additive constant in the acceleration before taking differences. The simultaneous change $(t,h)\mapsto(-t,-h)$ accounts for the parity of the monomials. After clearing denominators, substitute $h=tz$ and remove the common power of $t$. For $G,S_9,S_{10},S_{11},S_d,S_c$ the exponents are respectively $1,8,8,12,11,16$.

The transformed $G$ has degree two in $z$. Form the five resultants in $z$ with this quadratic. Use the full degrees throughout, so specializations where a leading coefficient vanishes still give necessary conditions. The [factor check](review/elimination-probes/auditfaces.py) verifies each product over the integers. In the first three resultants set aside the powers of $v$, $v-1$, $(r+2)^2v-r^2$ and nonzero polynomials of $r$ with nonnegative coefficients. Denote the remaining factors by $A,B_1,C_1$ respectively. For the last two retain the full resultants $D_1,E_1$.

| Equation | Factor | Degree in $r$ | Degree in $v$ |
|---|---|---:|---:|
| $S_9$ | $A$ | 305 | 23 |
| $S_{10}$ | $B_1$ | 338 | 24 |
| $S_{11}$ | $C_1$ | 474 | 35 |
| $S_d$ | $D_1$ | 576 | 58 |
| $S_c$ | $E_1$ | 960 | 92 |

A common solution forces $r$ to be a root of

$$
 \gcd\bigl(\mathrm{Res}_v(A,B_1),
            \mathrm{Res}_v(A,C_1)\bigr).
$$

### Why the determinant calculation is exact

For two integer polynomials $F,H$ with degrees $m,n$ in $v$, the Sylvester determinant has degree at most $n\deg_r F+m\deg_r H$ in $r$. Each coefficient is bounded in absolute value by

$$
 (m+n)!\,\lVert F\rVert_1^n\lVert H\rVert_1^m ,
$$

where each norm sums absolute values of all coefficients. This follows by expanding the determinant, since every summand has exactly $n$ factors from $F$ and $m$ from $H$.

Use transform lengths strictly larger than the degree bounds. Evaluate at all roots of unity of that length for each prime, compute the fixed-size Sylvester determinant, then invert the transform. The [integer reconstruction](review/elimination-probes/crt.py) verifies that the product of the distinct primes exceeds twice the bound. Thus the centered residues determine each coefficient uniquely. There are two extra primes per determinant outside that product.

| Pair | Size | Degree bound | Length | Primes used | Actual degree |
|---|---:|---:|---:|---:|---:|
| $A,B_1$ | 47 | 15,094 | 16,384 | 860 | 14,986 |
| $A,C_1$ | 58 | 21,577 | 32,768 | 1,238 | 21,413 |

The [second implementation](review/elimination-probes/cert.cpp) uses a different elimination, root and transform ordering. It verifies the full coefficient arrays. The two primitive integer polynomials have a common divisor of degree 2,524. The calculation takes their **greatest** common divisor before checking the two exact divisions. The product decomposition has just four factors with a possible positive zero after discarding polynomials with nonnegative coefficients. No irreducibility assumption is used.

### Removing the last candidates

The [residual check](review/elimination-probes/auditlast.py) works separately for each such factor $M$. The decimal column only helps locate the obstruction. The proof uses the entire polynomial $M$.

| Degree of $M$ | Approximate positive zeros | Successive gcd degrees in the second variable |
|---:|---|---|
| 171 | 0.74943142 | 23, 1, 1, 0 |
| 220 | 0.22054161, 0.97922572, 1.06871464 | 23, 2, 2, 2, 0 |
| 15 | 1.05158322 | 21, 0 |
| 14 | 0.93114357 | 21, 0 |

For the first two rows use $A,B_1,C_1,D_1,E_1$ in order, stopping at the first constant gcd. Degree 171 needs the determinant equation. Degree 220 needs the quadratic resultant as well.

The last two rows require a cancellation **in characteristic zero**. Work modulo $M$ over the rationals. At degree 15 divide $A,B_1,C_1$ by $v^2,v^2,v^3$. At degree 14 put $u=(r+2)^2v$, multiplying each polynomial of degree $n$ by $(r+2)^{2n}$ before substituting. Divide by $(u-r^2)^2,(u-r^2)^2,(u-r^2)^3$ respectively. The divisions are by monic polynomials and the remainders are checked to be zero. The removed factors are nonzero for the real solution under consideration. There is no assumption that they stay nonzero modulo a prime.

For each row the computation works independently at $p=1000003,1000033,1000037$. Here is the reason a modular calculation suffices. Over the localization of the integers at $p$ the leading coefficient of $M$ is a unit. After imposing $M$, the leading coefficient in the second variable of the first remaining polynomial is also a unit. Indeed it is coprime to $M$ modulo $p$, so the determinant of multiplication by that coefficient is invertible over the localization. Both monic reductions are therefore possible and the quotient by the equations is a finite module. Every Euclidean step in the residual ring explicitly inverts a unit. The last gcd is one, so the module reduces to zero. Nakayama's lemma makes the module zero already over the localization. It remains zero after extension to the complexes. This argument would fail if a leading coefficient lost invertibility and a common root escaped to infinity.

## Omitted directions

**The direction at infinity.** Change from $T=T_0+eE$ to $T'=E+\epsilon T_0$ and use $E'=T_0$, where $\epsilon e=1$. Then $P'=-\epsilon^2P$, $K'=-\epsilon^3K$ and $Y'=-\epsilon^3Y$. Thus the corresponding sixth equation is the negative of the cubic coefficient at infinity. In [the central formulas](review/cuda-probes/sites.py) write $-960G$ with the common positive denominator. Its coefficient of $e^3$ has numerator $U_0+U_2 h^2$. The two inner masses are $a/b\pm h c/d$ with $a,b,c,d>0$. The polynomials $U_2$ and $-U_0 c^2 b^2-U_2 a^2 d^2$ have nonnegative coefficients and are nonzero. Positivity of both masses gives $|h|<ad/(bc)$, excluding that equation.

**The direction $t=0$.** Remove $h,h^8,h^8$ from the numerators of $G,S_9,S_{10}$ since $h\ne0$. The first remaining polynomial depends on $r$ alone and has degree 15. It is coprime to the resultant of the other two in $h^2$.

**The two exact boundaries.** Substitute $v=1$ or $v=r^2/(2+r)^2$, clearing the positive denominators. The transformed $G$ and $P$ have a common factor linear in $z$. It cannot vanish because $P\ne0$. Take the remaining linear factor of $G$ and its three resultants with $S_9,S_{10},S_{11}$ in $z$. For the second boundary their gcd has degree 179 with nonnegative coefficients. For $v=1$ it is

$$
  (r+1)^4(r+2)^4 L(r)^8,\qquad \deg L=15 .
$$

Every coefficient of $(2+2x)^{15}L(3x/(2+2x))$ is negative, so $L$ has no zero on the physical interval.

These checks keep both signs of $t$ and allow either original clock sign. The [computation record](Computation.md) includes timings, hashes and deliberate errors. The [input inventory](review/elimination-probes/SHA256) covers the generator and its controls.
