# Counting all launches by a deadline

[Subject index](README.md#negative-energy-and-collapse-times) · [Reader’s guide](../NegativeEnergy.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_prompt_collapse.py)

**Research draft.** The full argument has not been verified in Lean.

The [energy curve](direct_fold.md) counts direct launches. The deadline is essential when allowing earlier lineups.

<details>
<summary>Definitions and results used below</summary>

* [N · Deciding collapse by a deadline](finite_clock.md)
* [S · Isolating possible launches](launch_atlas.md)
* [AO · The energy curve of direct collapse](direct_fold.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

We give a domain where the merger of two direct velocities governs the **whole** set of collapse velocities by a stated physical time. The exclusion includes possible earlier binary encounters. The test applies simultaneously to all starting velocities with the specified centered energy, in the plane or space.

Write $`R=\sqrt I`$ for the mass radius, $`R_0`$ for its initial value and $`\kappa=\min RU`$. At energy $`-H<0`$ use the dimensionless initial size and physical period

```math
         x_0=HR_0/\kappa,\qquad
         P=\pi\kappa/(\sqrt2 H^{3/2}).
```

The period is the time from ejection to recollapse for the equilateral motion at this energy. A collapse by a deadline means that **first** total collision occurs at or before the deadline.

**Theorem AP.** Suppose that the dimensionless conditions (AP1) below hold, and that one of the curvature tests in Theorem AO passes.

* At nonnegative energy there is exactly one collapse velocity.
* For $`0<x_0<1`$ there is exactly one collapse velocity by $`P/2`$. Its duration is less than $`P/2`$. Other collapse times are at least the late endpoint of (NC2).
* For $`x_0\ge1`$, **all** collapses by $`P`$ are direct, and all direct collapses occur before $`2P/3`$. Thus in this band the count by $`P`$ is exactly two above $`E_*`$, one at $`E_*`$ and zero below $`E_*`$.

The center velocity is fixed. In the last item, any additional route to total collision would have to survive beyond $`P`$ and pass through an earlier line-up. The proof does not restrict what happens at those later times. In particular the zero count can occur for an entire sphere of physically admissible velocities.

## Dimensionless starting conditions

For normalized mass Gram $`A=X^tX/I`$ write

```math
 n=(A_{11}-A_{22},2A_{12},2\sqrt{\det A}),\quad
 \sigma=n_3/2,\quad p=n_{\rm equilateral},\quad s=|n-p|/2.
```

Use the same orthonormal Jacobi axes throughout. Up to the first alignment this is the upper half of the unit sphere. Write $`W=\sum_{i<j}m_i m_j`$, $`M=\sum m_i`$ and $`P_m=W/M`$. Use index $`i`$ for the gap omitting body $`i`$, with vector $`b_i`$ as in Theorem AO. Put

```math
 \begin{aligned}
 a_i&=m_jm_k/W,\quad k_i=P_m|b_i|^2/2,\\
 f_i&=(P_m/2)(b_{i1}^2-b_{i2}^2,\,2b_{i1}b_{i2},\,0),\quad
 \Lambda=\lambda_{\max}\Big(\sum_i a_i f_i f_i^t\Big).
 \end{aligned}
```

The hypotheses are

```math
\begin{gathered}
 V_0=R_0U_0/\kappa\le1.012,\quad s_0\le0.117,\quad p_3\ge0.997,\\
 \max k_i\le1.06,\quad\Lambda\le0.534,\qquad
 V=RU/\kappa\ge1.12\quad\text{when }\sigma\le1/4 .
\end{gathered}
\tag{AP1}
```

The last inequality is a single fixed-mass circle test by convexity as in (S2). It may be verified by a rational covering. To evaluate the other quantities, $`f_i\cdot f_j=P_m^2/(2m_k^2)-k_i k_j`$ for distinct $`i,j,k`$, which gives the trace and trace of the square needed for $`\Lambda`$. With the raw edge Gram $`(x,y,z)`$ and edge mass matrix $`B`$, one has

```math
 s_0^2=\frac{\det B}{I_0 P_m}
                  \left(x+z-y-\sqrt{3(xz-y^2)}\right).
```

This follows by expanding $`n\cdot p`$ and the mixed determinant of the two edge Grams. For the placement S in Theorem AO, $`I_0=4249/540`$ and the [arithmetic check](../../checks/research/verify_prompt_collapse.py) proves (AP1), with a shell bound above $`1.1238`$. All inequalities are strict there, hence the result covers an open set.

The squared gaps relative to the equilateral ones at the same radius are $`1+\delta_i=k_i+f_i\cdot n`$. Thus $`\delta_i=f_i\cdot(n-p)`$, $`\sum a_i\delta_i=0`$ and $`V=\sum a_i/\sqrt{1+\delta_i}`$. For $`2ks<1`$, where $`k\ge\max k_i`$, set

```math
  j=\sqrt{1-2ks},\qquad
  C(s)=2\Lambda\,\frac{2+j}{j(1+j)^2}.
```

Then

```math
                       V\le 1+C(s)s^2.                           \tag{AP2}
```

Indeed $`\sum a_i\delta_i^2\le4\Lambda s^2`$, and the remainder after the linear term in $`(1+\delta)^{-1/2}`$ is $`\delta^2(2+h)/(2h(1+h)^2)`$ with $`h=\sqrt{1+\delta}\ge j`$. Also

```math
        n_3\ge p_3(1-2s^2)-2s\sqrt{1-p_3^2}.
```

Use the decomposition along $`p`$ with $`p\cdot n=1-2s^2`$. For $`s\le0.405`$ this gives $`\sigma>1/4`$ under (AP1).

## A speed estimate and the cost of another return

In incoming time set $`x=HR/\kappa`$, $`z=-\sqrt R\,\dot R/\sqrt\kappa`$, $`D=x+z^2/2`$ and $`\xi=tH^{3/2}/\kappa`$. Use $`d\tau=\sqrt\kappa\,dt/R^{3/2}`$ and $`w=d(X/R)/d\tau`$. The radial and energy equations read

```math
 \begin{aligned}
  B_0&=\|w\|^2/2=V-D,\quad
  x'=-zx,\quad z'=x-B_0,\quad D'=-z B_0,\\
  \xi'&=x^{3/2},\qquad |s'|\le\sqrt{2B_0}.
 \end{aligned}
\tag{AP3}
```

The derivative of $`n`$ has norm at most $`2\|w\|`$. This follows by differentiating the three quadratic coordinates on the unit matrix sphere in the plane, or from their mutually orthogonal gradients of norm two in the ambient four coordinates. The latter calculation uses the signed determinant on the upper hemisphere. A collapse has zero spin and a noncollinear starting triangle fixes its plane. The absolute derivative bound on $`s`$ is used almost everywhere. The radial comparisons extend through regularized binaries.

Here is a useful strengthening of the delay estimate. If $`x<1`$ and a later increase precedes total collision, let $`b`$ be the greatest subsequent radius in these units including the current time. The peak preceding the last descent has radius at least one. Indeed $`D`$ decreases on that descent and its limit is at least one, by the central-configuration limit or the integrated virial bound in Theorem N. Thus $`b\ge1`$ is attained in the interior. On every increasing part up to that peak, $`D`$ is bounded by its value at the next stationary point, hence by $`b`$. On every decreasing part after the peak, use the preceding stationary point. The induced speed bound is $`|dx/d\xi|\le\sqrt{2(b-x)/x}`$ on the respective parts. Integrating over positive variation on the way up and negative variation on the way down gives

```math
 \begin{aligned}
    \xi_{\rm remaining}&\ge \frac{\pi b}{\sqrt2}-F_b(x)
                      \ \ge \frac{\pi}{\sqrt2}-F_1(x),\\
    F_b(x)&=\int_0^x \sqrt{\frac{y}{2(b-y)}}\,dy
        =\frac{b}{\sqrt2}
           \left(\arcsin\sqrt{x/b}-\sqrt{(x/b)(1-x/b)}\right).
 \end{aligned}                                                      \tag{AP4}
```

One may truncate at the upper endpoint and then take the limit. Consequently, any state with $`x<1`$ and $`\xi>F_1(x)`$ on a collapse by $`P`$ has no further increase. The stronger first inequality in (AP4) also bounds the maximum possible size from a known deadline.

On any final nonincreasing leg one has $`D\ge1`$. If at its start $`\sigma\ge1/4`$, $`x\le X<1`$, $`D\le A<1.12`$, a necessary condition for a line-up is

```math
                  \sqrt A-1\ \ge\
                     \tfrac14\sqrt{(1-X)(1.12-A)} .               \tag{AP5}
```

This is (S2) applied with the two traversals of the quarter-area shell. The same inequality at nonnegative energy holds with $`X=0`$ and $`D`$ replaced by the corresponding normalized $`d`$ of (S1). It is violated for $`A=1.012`$ and $`X=0`$. This proves the nonnegative-energy assertion by the direct theorem.

## Early arrivals

Suppose $`0<x_0<1`$. By (NC3)–(NC4) a collapse by $`P/2`$ is monotone inward. There is a direct arrival in this interval by (NC2), and only one by Theorem AO. To exclude an intervening line-up start with $`1\le D\le1.012`$ and $`z\ge0`$. If $`z\ge1/4`$, then $`x<0.981`$. Otherwise follow the arc until $`z=1/4`$. As long as $`s\le1/4`$ and $`z\le1/4`$, (AP2) gives $`C(s)\le1.5`$ and

```math
      z'\ge1-1/32-1.5/16>0,\qquad ds/dz\le2.1s.
```

Hence $`s\le0.117\exp(2.1/4)<1/4`$. This proves continuation to $`z=1/4`$ since total collision has limiting $`z\ge\sqrt2`$. In both cases the arc has reached $`x<0.981`$ outside the shell. Formula (AP5) is violated with $`A=1.012`$, $`X=0.981`$. This proves the assertion for the early part, including any binary contact. At $`x_0=1`$ we will use the full-period argument.

## An envelope for all starting velocities at $`x_0\ge1`$

The initial speed obeys $`z_0^2\le0.024`$ whenever kinetic energy is nonnegative. As long as $`x>B_0`$, use $`z`$ as the independent variable. The following rational comparison reaches, for every starting speed in that range, a point with

```math
         z>0,\quad x<0.888,\quad \xi>F_1(x),\quad D<1.013,
             \qquad \sup s<0.405 .                               \tag{AP6}
```

The supremum is through the comparison point. Here are the details of the finite verification.

Start from a speed strip $`[a,b]`$ with zero a mesh boundary. Initialize a lower bound $`d=1+\min(a^2,b^2)/2`$ and an upper bound $`A=1.012`$ for $`D`$, an upper bound $`S=0.117`$ on the chord and a lower bound $`t=0`$ on $`\xi`$. For each successive cell $`[a,b]`$ of length $`h`$, including the first partial cell, choose trial increases $`e,f>0`$ for the upper chord and the possible loss of the lower $`D`$. Form

```math
 d_-=d-f,\quad x_-=d_- -\max(a^2,b^2)/2,\quad
 W=\max(0,1+C(S+e)(S+e)^2-d_-),\qquad l=x_- -W .
```

Always use the adverse limits $`k=1.06,\Lambda=0.534`$. Require $`2k(S+e)<1`$, $`l>0`$ and

```math
             h\sqrt{2W}/l<e,\qquad h\max(0,b)W/l<f.             \tag{AP7}
```

The first-exit argument with (AP3) now justifies these bounds throughout the cell. In fact $`B_0\le W`$, $`z'\ge l`$ and $`|ds/dz|\le\sqrt{2W}/l`$. The two left sides in (AP7) suffice as actual increments to $`S`$ and losses to $`d`$. Add $`h\max(0,-a)W/l`$ to $`A`$ and, except on the first strip, add $`h\sqrt{x_-}`$ to $`t`$ using $`d\xi/dz\ge\sqrt x`$. Even an initially partial strip is covered. Strict bounds keep every gap positive, all speeds finite and $`x`$ bounded away from zero. Thus the solution continues through the cell.

At the right endpoint set $`X=A-b^2/2`$. Stop when $`b>0`$, $`0<X<1`$ and

```math
     \sqrt2\, t>355/226-\sqrt{1-X}
                       (1+\sqrt X+(1-X)/6).
```

Indeed $`\pi<355/113`$ and $`\arcsin y\ge y+y^3/6`$ give $`t>F_1(X)`$. For the independent check one can also subtract $`3(1-X)^{5/2}/40`$ on the right.

The [integer comparison](../../checks/src/prompt_collapse.py) uses outward rounding in units $`2^{-54}`$. Its second mesh halves both cell widths. The [independent check](../../checks/research/verify_prompt_collapse.py) uses rational cells with different breakpoints, a list of fixed trial slopes in (AP7), and rounds only propagated values and square roots in units $`10^{-12}`$. Every strip is checked. The maxima in the table are rounded upwards.

| Initial strips | Step after first cell | Cells checked | $`S`$ | $`X`$ | $`A`$ |
|---:|---:|---:|---:|---:|---:|
| 80 of width $`1/256`$ | $`1/1024`$ | 47,769 | 0.404 | 0.888 | 1.013 |
| 160 of width $`1/512`$ | $`1/2048`$ | 190,975 | 0.392 | 0.888 | 1.013 |
| 156 of width $`1/500`$ | $`1/2400`$ | 218,052 | 0.394 | 0.888 | 1.013 |

This proves (AP6) and excludes any line-up through this point. On a collapse by $`P`$, (AP4) prevents any further increase. Now (AP5) is violated with $`X=0.888`$, $`A=1.013`$, excluding every later line-up as well.

## All the direct solutions fit inside the deadline

For $`x_0\ge1`$ necessarily $`1\le x_0\le V_0`$ if a velocity exists. For a direct motion use $`D_{\rm phys}=-\dot I(0)/2`$ in ordinary incoming time. The fixed-time action identity and the endpoint speed give

```math
  \frac{W_T}{HT}=3+\frac{2D_{\rm phys}}{HT}
       \ge 3-\frac{2\sqrt{2I_0(U_0-H)}}{HT}.
```

The trial $`(2-y)y^{2/3}X_{\rm end}`$ on the unit interval has kinetic integral $`67 I_0/42`$ and potential integral at most $`15U_0/8`$, using $`1/(2-y)\le(1+y)/2`$. Thus $`T\ge2P/3`$ would imply

```math
 3-\frac{6(1.012)\sqrt{0.012}}{\pi}
 \le \frac{W_T}{HT}
 \le \frac{67}{42}\frac{9(1.012)^2}{2\pi^2}+\frac{15}{8}(1.012),
```

which is impossible. This proves the last assertion of Theorem AP.

For S, $`\kappa/R_0`$ is between $`9.5660119067`$ and $`9.5660119068`$ and the potential at the prescribed triangle is between $`9.6795856406`$ and $`9.6795856407`$. Thus the two S rows in Theorem AO are exhaustive through their respective periods, including all possible histories. At energy $`-9.60`$ ordinary centered velocities exist, but none can produce total collision by $`P`$. At $`E_*`$ exactly one can. The equality at the merger is a mathematical prescription of a computable real, distinct from any assertion that a rounded energy or rounded velocity lands on it.
