# Minimum separation during a direct fall

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Three bodies leave a total collision at $`t=0`$, with no further collision or line-up up to a time $`T`$. How fast can a side become small? In particular, could two very light bodies whip past each other in a small fraction of the available time? There is a bound independent of all three mass ratios. It is local in **time to the two ends**. There is no assumption of a lower bound on the angles or of an upper bound on the energy.

**Proposed theorem BH.** Put $`d(t)=\min(t,T-t)`$ and $`g_{ij}=G(m_i+m_j)`$. Write $`x_{ij}=q_i-q_j`$, $`r_{ij}=|x_{ij}|`$. Throughout the open arc,

```math
 \begin{split}
 r_{ij}&\ge c\,g_{ij}^{1/3}d^{2/3},\\ |\dot x_{ij}|&\le C(r_{ij}/d+g_{ij}^{1/3}d^{-1/3}),\\ d|\dot x_{ij}|&\le C' r_{ij}.
 \end{split}                                                       \tag{BH1}
```

The constants are absolute. The same bounds apply in time reversal, and $`T`$ can be the first line-up, even at a binary. For $`T=\infty`$ take $`d=t`$. Each gap extends holomorphically as a vector to $`|z-t|<c' d(t)`$ with variation at most $`r_{ij}(t)/4`$. There the analytic inverse lengths use the branches fixed by the real values. All assertions concern ordinary points of the open arc. They are not estimates through an intervening line-up.

Related estimates for periodic solutions use turning angles and action bounds, as described by [Chen and Pan](https://rcd.ics.org.ru/S1560354723040044/). Here the endpoint at total collision and full rank on the open interval give direct estimates without those data.

We give the proof with generous constants in order to specify the uniformity. One may take $`C=2^{130}`$, $`c=2^{-72}`$ and $`C'=2^{203}`$ for the real estimates. The practical value of these constants is the bound on the number of scales. They would give a very inefficient uniform mesh.

## Force integrated over an interval

Use units with total mass and $`G`$ equal to one. This amounts to using $`m_i/M`$ in the equations and dividing all lengths by $`(GM)^{1/3}`$. Work in the center frame. In mass-orthonormal Jacobi columns $`X`$, the symmetric rate matrix $`P`$ of the direct motion satisfies

```math
 \begin{split}
 \dot X=XP,\qquad \dot P+P^2=-L,\qquad
 -\mathrm{Id}/(T-t)\preceq P(t)\preceq\mathrm{Id}/t,\\ L=\sum_{i < j}m_i m_j b_{ij}b_{ij}^t/r_{ij}^3,\qquad
 \mathop{\mathrm{tr}}\nolimits L=\sum_{i < j}(m_i+m_j)/r_{ij}^3.
 \end{split}                                                      \tag{BH2}
```

Here $`X b_{ij}=x_{ij}`$ and $`|b_{ij}|^2=1/m_i+1/m_j`$ by the mass metric. Zero angular momentum and the Riccati bounds follow as in the direct variational argument, with the lower bound obtained by time reversal from any interior right endpoint. Only the open arc is needed.

On any interval $`J`$ of length at most $`2u`$ with $`d\ge u`$ the trace equation and Hölder's inequality give

```math
 \int_J\mathop{\mathrm{tr}}\nolimits L\le4/u,\qquad
 \int_J\frac{\mu}{r_{ij}^2}\le 4\mu^{1/3}u^{-1/3},\qquad \mu=m_i+m_j .
                                                                    \tag{BH3}
```

In particular the integral of the magnitude of each body acceleration is at most $`8u^{-1/3}`$. On any pair this implies

```math
                |\dot x-x/t|\le 256\, d^{-1/3}.                   \tag{BH4}
```

Indeed the left side is bounded by $`\int_0^t (s/t)|\ddot x(s)|\,ds`$. The identity uses $`x(0)=0`$ and $`\lim_{s\downarrow0}s\dot x(s)=0`$. For the latter, sum the acceleration estimate backwards on dyadic intervals up to an ordinary point, obtaining $`\dot x(s)=O(s^{-1/3})`$. On the part up to $`v=\min(t,T/2)`$ use $`[b,2b]`$ with $`b=v/2,v/4,\ldots`$. The weighted sum is at most $`32\sum b^{2/3}/t`$. On the rest use $`T-s`$ between $`b`$ and $`2b`$ with $`b=T-t,2(T-t),\ldots`$, giving at most $`16\sum b^{-1/3}`$. The two geometric sums prove (BH4).

For $`\mu\ge1/2`$ this already gives

```math
                         r_{ij}(t)\ge 2^{-10} d(t)^{2/3}.          \tag{BH5}
```

To see this, put $`D=d(t)`$ and suppose $`r(t)<\eta D^{2/3}`$ with $`\eta=2^{-10}`$. Integrate $`(x/s)'`$ backwards from $`t`$ by (BH4). On $`[t-\eta D/512,t]`$ one has $`r(s)\le 2\eta D^{2/3}`$. Hence the trace integral is at least $`1/(8192\eta^2 D)`$, larger than $`8/D`$ in (BH3).

## The two light bodies

It remains to handle a pair $`i,j`$ of total mass $`\mu<1/2`$. Denote the other body by $`k`$. Use the vectors and lengths

```math
   a_i=q_i-q_k,\quad A_i=|a_i|,\quad a_j=q_j-q_k,\quad A_j=|a_j|,
       \qquad x=a_i-a_j,\quad r=|x|.
```

Both $`A_i,A_j`$ satisfy (BH5). Fix the time $`t`$, put $`D=d(t)`$, and define

```math
            H_*=\mu^{1/3}D^{-1/3}+r(t)/D .
```

We prove $`|\dot x(t)|\le2^{130}H_*`$. When $`r(t)\ge\min(A_i(t),A_j(t))/4`$ this follows at once from (BH4)–(BH5). Suppose henceforth that $`r(t)`$ is smaller. Write $`A=A_i(t)`$, or $`A_j(t)`$ when working with $`j`$.

First we bound the angular speeds **at this instant**. Write $`y=(m_i a_i+m_j a_j)/\mu`$, $`\ell_i=a_i\wedge\dot a_i`$. In the Jacobi columns proportional to $`x,y`$, the equation $`\dot X=XP`$ gives $`\dot x=P_{11}x+\lambda y`$ for some scalar $`\lambda`$. Consequently

```math
 |y\wedge\dot x|\le |y|r/D,\qquad
 y\wedge\dot y=-\frac{m_i m_j}{\mu^2m_k}\,x\wedge\dot x .
```

The latter equality is zero angular momentum. Its mass factor is at most $`1/2`$. By (BH4)–(BH5), $`|\dot a_i|\le 2^{19}A_i/D`$ and similarly for $`j`$. Both distances and $`|y|`$ are at most $`2A`$. Expanding $`a_i=y+(m_j/\mu)x`$ and $`a_j=y-(m_i/\mu)x`$ therefore gives

```math
                           |\ell_i(t)|\le 2^{25}A\, r(t)/D         \tag{BH6}
```

and likewise for $`j`$. The estimate is independent of the ratio of the two light masses.

Next compare each light body's radial motion with the equation for one central mass. Write

```math
 \begin{split}
 \ddot a_i&=-a_i/A_i^3+f_i,\qquad
 f_i=m_j(a_i/A_i^3-a_j/A_j^3-x/r^3),\\ \ddot A_i&=-1/A_i^2+F_i,\qquad
 F_i=(a_i/A_i)\cdot f_i+|\ell_i|^2/A_i^3 .
 \end{split}                                                       \tag{BH7}
```

The corresponding equations hold with $`i,j`$ interchanged. By (BH3),
$`\int_J |f_i|\le12\mu^{1/3}u^{-1/3}`$ on the same intervals. The coefficients of the heavy distances are bounded by $`\mu`$, and in those terms one can use the larger pair masses in (BH3) with the factor $`m_j/(m_i+m_k)`$ or $`m_j/(m_j+m_k)`$. In particular

```math
 \int_0^t(s/t)|f_i(s)|\,ds\le 2^{10}\mu^{1/3}D^{-1/3}.
```

We will also need

```math
                \int_0^t(s/t)|F_i(s)|\,ds\le 2^{125}H_* .         \tag{BH8}
```

The angular term is the main point of the estimate.

For $`s\le t/2`$ use $`\ell_i'=a_i\wedge f_i`$ with $`\ell_i(0+)=0`$ by (BH4) and the initial size estimate obtained by its integration. For $`0<b\le s`$ that integration gives

```math
              A_i(b)\le (b/s)A_i(s)+2^{11} b^{2/3}.
```

Thus summing the torque on dyadic intervals $`[b,2b]`$ ending at $`s`$ gives

```math
 |\ell_i(s)|\le 2^{32}\mu^{1/3}A_i(s)s^{-1/3}.
```

For example the two sums before using (BH5) are bounded by
$`12\mu^{1/3}\sum_b [2A_i(s)b^{2/3}/s+2^{12}b^{1/3}]`$.
Hence the early angular integrand without the weight is at most
$`2^{74}\mu^{2/3}s^{-4/3}`$. Its weighted integral is at most $`2^{75}\mu^{2/3}t^{-1/3}`$.

For $`s\ge t/2`$ put $`u=D+t-s`$, so $`u/3\le d(s)\le u`$. Integration of (BH4) gives
$`|a_i(s)-(s/t)a_i(t)|\le2^{10}(t-s)^{2/3}`$, using the integral of $`d^{-1/3}`$ on that interval. Together with (BH5) this yields

```math
     2^{-25}(A+u^{2/3})\le A_i(s)\le A+2^{10}u^{2/3}.
```

Integrate the torque **back** from $`t`$. In bands $`b\le D+t-v\le2b`$, $`b=D,2D,\ldots`$, the integral of $`|f_i(v)|`$ is at most $`48\mu^{1/3}b^{-1/3}`$ by splitting a band in two and using $`d\ge b/3`$. Consequently

```math
 |\ell_i(s)|\le |\ell_i(t)|+
       2^{21}\mu^{1/3}(A D^{-1/3}+u^{1/3}).
```

After division by $`A_i(s)`$ this is at most $`2^{54}H_*`$ by (BH6). Independently (BH4) bounds the same quotient by $`2^9 u^{-1/3}`$. The later angular integral is therefore at most

```math
 2^{120}\int_0^\infty \min(H_*^2,u^{-2/3})u^{-2/3}\,du
                     = 6\cdot 2^{120}H_* .
```

The simultaneous use of both bounds prevents a loss depending on $`t/(T-t)`$. This proves (BH8).

## Comparing the two radial speeds

The scalar difference $`z=A_i-A_j`$ satisfies

```math
 z''=a z+F_i-F_j,\qquad a=\frac{A_i+A_j}{A_i^2 A_j^2}>0 .
```

On $`[\epsilon,t]`$ let $`\varphi''=a\varphi`$, $`\varphi(\epsilon)=0,\ \varphi(t)=1`$. The solution is increasing and convex, by starting with positive slope and rescaling. Thus $`0\le\varphi(s)\le s/t`$, $`\varphi'(\epsilon)\le1/(t-\epsilon)`$. On $`[t-D/2,t]`$ the bound (BH5) gives $`a\le2^{34}D^{-2}`$. Taking $`\epsilon<t-D/2`$, the chord on this last interval and integration of $`\varphi''`$ give $`\varphi'(t)\le2^{35}/D`$. The Wronskian now gives

```math
       z'(t)=\varphi'(t)z(t)-\varphi'(\epsilon)z(\epsilon)
                       +\int_\epsilon^t\varphi(F_i-F_j).
```

Let $`\epsilon`$ tend to zero in the bound, using $`z(0)=0`$ and $`|z(t)|\le r(t)`$. This controls the difference of the two radial speeds by $`2^{35}r(t)/D+2^{126}H_*`$. The two unit directions differ by at most $`2r(t)/A_i(t)`$, and each angular contribution to velocity is bounded by (BH6) divided by the corresponding length. Combining these estimates with $`|\dot A_i|\le 2^{19}A_i/D`$ proves the proposed velocity bound.

For any $`\mu`$ this bound controls $`r`$ on a short interval before $`t`$. If $`r(t)<\eta\mu^{1/3}D^{2/3}`$ with $`\eta=2^{-72}`$, the length stays below $`2\eta\mu^{1/3}D^{2/3}`$ over a preceding interval of length $`\eta D/2^{134}`$. Indeed the derivative bound before first reaching twice the threshold is at most $`2^{132}\mu^{1/3}D^{-1/3}`$. The trace integral is then at least $`2^{-137}/(\eta^2 D)>8/D`$, a contradiction. This proves all the real estimates.

## Complex neighborhoods

At a real point take $`D`$ as unit of time and use the associated side length at that point as unit of each side vector. Use the same lengths divided by $`D`$ as units for their derivatives. Keep the three vector differences in their exact linear subspace, so that the sum around a triangle stays zero. At distance at most $`1/4`$ in each rescaled vector the functions $`F(v)=v/(v\cdot v)^{3/2}`$ are holomorphic, since their rescaled quadratic arguments stay in the disk of radius $`9/16`$ about 1. The dot products here are bilinear.

For two perturbed side vectors $`v,w`$ with real reference lengths $`a,b`$, respectively,

```math
         |F(v)-F(w)|\le C_0|v-w|(a^{-3}+b^{-3})
```

with an absolute constant. If $`|v-w|\ge\min(a,b)/16`$, use the size estimates for each term. Otherwise integrate the derivative on the segment, which stays within $`5/16`$ relative to the real reference vector for the shorter side. The branch on this segment agrees with the two prescribed values since the squared lengths have positive real parts.

For the acceleration of a pair the internal term is bounded by a constant times $`\mu/r^2`$. In the other term the preceding difference estimate supplies the factor $`|v-w|`$, which is at most $`5r/4`$ by the triangle constraint. Each coefficient $`m_k D^2/a^3`$ and $`\mu D^2/r^3`$ is absolutely bounded by (BH1). Thus in the rescaled vector and velocity variables the entire analytic field is bounded on a fixed ball around the initial point, by the real velocity estimate as well. Picard iteration on a smaller time disk gives the asserted extension, with a universal radius by Cauchy's derivative bound on a smaller state ball. In these same units $`DP`$ is bounded and analytic after a further universal reduction of the radius, by its Riccati equation and the uniform bound on $`D^2 L`$. $`\square`$
