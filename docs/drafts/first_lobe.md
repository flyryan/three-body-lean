# When three collapse velocities become one

[Subject index](README.md#collapse-at-different-energies) · [Reader’s guide](../CollisionCounts.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_first_lobe.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [A · Action, straight paths and the first lineup](collision_minimizers.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)
* [K · How the number of launches changes](collapse_count.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [T · Starting on a line](collinear_launches.md)
* [BZ · Sensitivity with zero angular momentum](zero_deadline.md)
* [CB · Which energies need separate treatment?](exceptional_energies.md)

</details>

Prescribe the ordinary triangle $`(0,0),(1,0),(1/2,H)`$, with three unit masses and $`G=1`$. Fix the center velocity and vary the centered energy $`E`$ through **all** nonnegative values. Count distinct velocities of the three bodies that produce total collision at some finite time. We allow earlier alignments and regularized binaries. At a merger count the coincident velocities once.

**Proposed theorem CF (computer assisted).** Write $`H_1`$ for the first turning height in Theorem K. Then

```math
     0.1331457802806102 < H_1<0.1331457802806103 .
```

For every $`0.13299\le H<H_1`$ there is one transition energy $`E_c(H)>0`$, strictly decreasing and analytic in $`H`$. The complete count is

```math
 \begin{array}{c|ccc}
   &0\le E < E_c&E=E_c&E>E_c\\ \hline
   \text{direct}&1&1&1\\ \text{exactly one earlier alignment}&2&1&0\\ \text{all other histories}&0&0&0
 \end{array}                                                     \tag{CF1}
```

The merger is a simple fold in the full planar problem. Spatial velocities give exactly the same list in the plane. For $`H=H_1`$ the middle column applies at zero energy, the last at every positive energy. For $`H_1<H\le\sqrt3/2`$ only the direct launch occurs.

At the rational placement $`H=133/1000`$ the transition lies within $`10^{-69}`$ of

```math
 \begin{split}
 E_c={}&0.051263949834182443859627839457915783\\[-2pt]
       &\hspace{0.8em}2049153145758459961296636899537415\ldots
 \end{split}
```

Here the two lines are consecutive digits of one number. For each fixed placement in the strict range of (CF1) there is an open neighborhood in the combined masses and placements, including fully unequal masses and scalene triangles, throughout which **one** transition with the same three counts describes the entire nonnegative energy axis. This last statement gives no numerical radius for that neighborhood.

## Coordinates at first alignment

We work from collision outwards. Theorem K forces symmetry and excludes binaries for every candidate below the equilateral height. At that height use (S2). There is exactly one direct launch by Theorem A. Reflect the other ejections to use the initial pole $`\theta=-\pi/4`$ in the notation of (K4). Write $`s=\sin\theta`$, $`c=\cos\theta`$, $`k=Er`$, where $`r=\sqrt I`$ is mass radius, and measure time in the variable $`\tau`$ of (K4). Then

```math
  \theta'=w,\quad v'=w^2/2+k,\quad w'=V_\theta-vw/2,\quad k'=kv,
  \qquad d=v^2/2-k=V-w^2/2,\qquad d'=v w^2/2 .                 \tag{CF2}
```

Here $`v>0`$. Up to the first alignment $`\theta=0`$ the potential increases, $`w>0`$, and there is no turn. A later visit to the specified triangle requires

```math
 |s|=s_H=\frac{2H}{\sqrt{3+4H^2}},\qquad
 k=K=E r_H,\qquad r_H=\sqrt{1/2+2H^2/3}.
```

Scaling lengths fixes the final radius exactly, also at $`E=0`$. Henceforth $`t`$ denotes **elapsed $`\tau`$ after the first alignment** and $`\ell`$ is the value of $`k`$ at that alignment. Every candidate of this type has a unique pair $`(t,\ell)`$. Conversely each such pair reaching the target gives a launch by scaling, alignment and time reversal. There is no duplicate, since from a common physical state one recovers the entire motion back to the first total collision.

Before and at the first alignment prescribe $`(\theta,k)`$ with $`-\pi/4<\theta\le0`$, $`0\le k<\infty`$. There is exactly one initial arc in these variables, and its $`d=D(\theta,k)`$ is analytic with $`D_k>0`$. Indeed use (T2) with angular displacement $`\theta+\pi/4`$ from the pole, and $`U=3`$. The argument there uses only a nondegenerate minimum, increasing potential and positive angular force until the terminal angle. At the endpoint $`0`$ the force vanishes, but the $`k=0`$ orbit crosses by Theorem K. In the shooting argument at any finite $`k`$, simultaneous arrival with $`w=0`$ is impossible by uniqueness at the equilibrium in shape. For small starting $`k`$ the parabolic crossing persists, and stopping at the specified finite positive $`k`$ is transverse. This gives the same existence, strict ordering and analytic inversion as in (T2). Analyticity at $`k=0`$ uses the regular initial graph and a finite continuation from a small fixed angular offset, where the derivative of final $`k`$ with respect to starting $`k`$ is positive. Dependence of the normalized physical duration $`T`$ on these data is analytic as well, by the early chart with its time integral.

## A bound for the two derivatives needed at the line

Use $`\theta`$ as variable and write

```math
 F=vw/2,\quad G=kv/w,\quad v=\sqrt{2(D+k)},\quad w=\sqrt{2(V-D)} .
```

The graph equation is $`D_\theta+G D_k=F`$. Take partial derivatives of $`F,G`$ in the independent arguments $`D,k`$ at fixed $`\theta`$. Put $`a=D_k`$, $`b=D_{kk}`$ and use a dot for differentiation along one characteristic in $`\theta`$. Then

```math
 \begin{split}
  \dot a&=F_k+(F_D-G_k)a-G_Da^2,\\ \dot b&=S+(F_D-2G_k-3G_Da)b,\\ S&=F_{kk}+2aF_{kD}+a^2F_{DD}
                   -a(G_{kk}+2aG_{kD}+a^2G_{DD}) .
 \end{split}
```

For $`k\le0.1`$ on this arc we have $`2.44<v<2.70`$, $`0<w<1.04`$, from $`3\le D\le V\le5/\sqrt2`$. Along every such arc

```math
                    0 < a\le0.21w^2,\qquad -w^2/5\le b\le0.     \tag{CF3}
```

Indeed both derivatives tend to zero at the pole by the analytic graph there. With $`C=0.21`$, at $`a=Cw^2`$ the derivative of $`a-Cw^2`$ is at most

```math
              w[1-C(v^2-w^2+2k)]/(2v)-2C V_\theta<0 .
```

The scalar field decreases in $`a\ge0`$, so the difference cannot be positive anywhere, including on an interval starting at the pole.

For the second derivative, $`-0.68w<S<0`$. To check signs,

```math
 \begin{array}{ll}
 F_{kk}=-w/(2v^3), & G_{kk}=2/(vw)-k/(v^3w),\\ F_{kD}=F_{kk}-1/(2vw), & G_{kD}=1/(vw)+v/w^3+k(1/(vw^3)-1/(v^3w)),\\ F_{DD}=F_{kk}-1/(vw)-v/(2w^3), &
 G_{DD}=k(-1/(v^3w)+2/(vw^3)+3v/w^5).
 \end{array}
```

For the magnitude, put $`r_-=2.44`$, $`u=2.70`$, $`W=1.04`$. Dividing by $`w`$ gives the upper bound on $`|S|/w`$

```math
 \begin{split}
 \frac{(1+CW^2)^2}{2r_-^3}+\frac C{r_-}
 +C^2\Big(\frac{W^2}{r_-}+\frac u2\Big)
 +C\left[\frac2{r_-}+2C\Big(\frac{W^2}{r_-}+u+\frac{0.1}{r_-}\Big)
      +0.1C^2\Big(\frac{2W^2}{r_-}+3u\Big)\right]<0.68 .
 \end{split}
```

The coefficient of $`b`$ is negative. At $`b=-w^2/5`$ the derivative of $`b+w^2/5`$ is at least
$`w[-0.68+(3r_-/2-W^2/(2r_-))/5]>0`$. This proves (CF3) by the same comparison.

Let $`D_L(\ell)=D(0,\ell)`$. To find its derivative at zero, keep final size one and angle zero and differentiate the abbreviated action along the ejections. The action is $`2(v-kT)`$ by the virial identity, where $`T`$ is physical duration in this scaling. Its derivative with respect to $`k`$ is $`T`$ by the first variation at fixed endpoint. These formulas hold at the ordinary line endpoint by the direct initial chart and ordinary continuation. In particular

```math
       D_L(0)=v_L^2/2,\qquad D_L'(0)=3v_L T_L/2-1 .
```

Here the subscript $`L`$ denotes the zero-energy line crossing with unit terminal size. At that crossing $`w^2<1/4`$, so $`-1/20\le D_L''(\ell)\le0`$ by (CF3) and monotonicity, up to $`\ell=0.1`$.

## A compact enclosure in two variables

We specify the entire finite test. The [program](../../checks/src/energy_lobe.py) starts the parabolic orbit with the residual proof of Theorem BZ, then isolates its first line and first turn as in Theorem K. It uses the reflected convention when calling that routine. From the line on take

```math
 y=(s,c,w,v,A,B,k),\quad A=1/c,\quad B=(1+2s^2)^{-1/2}.
```

The polynomial field in the elapsed variable $`t`$ consists of (CF2) and

```math
 \begin{gathered}
 s'=cw,\quad c'=-sw,\quad V_\theta=\sqrt2(sA^2/2-4scB^3),\\ A'=A^2sw,\qquad B'=-2scw B^3.
 \end{gathered}
```

Enclose $`D_L`$ by its Taylor polynomial through first order with the interval remainder $`[-1/20,0]\ell^2/2`$, $`D_L'`$ by $`D_L'(0)+[-1/20,0]\ell`$ and $`D_L''`$ by the same second-derivative interval. Propagate values and two derivatives, in a local parameter with $`d\ell/dz=1/64`$ and $`d^2\ell/dz^2=0`$, by the signed Taylor residual test. Ordinary product rules generate the two derivative equations. All enclosures use integer arithmetic and outward rounding.

Write $`s(t,\ell)`$ and $`K(t,\ell)=k(t,\ell)`$ for the readouts. On the window $`0.55\le t\le0.70`$ write $`S(t,K)`$ for $`s`$ after inverting the second readout in $`\ell`$. In taking the derivatives of this function, the operators at fixed $`K`$ and fixed $`t`$ respectively are

```math
            \partial_t-\frac{K_t}{K_\ell}\partial_\ell,
                  \qquad K_\ell^{-1}\partial_\ell .
```

The following strict bounds are checked on $`0\le\ell\le0.015`$, $`0\le t\le0.9`$. Set $`s_{\min}=s_{0.13299}`$ and $`s_*=\sin\theta_*`$ at the first parabolic turn after the line.

| Domain or quantity | Bound |
|:---|:---|
| Parabolic turn | $`0.618<t_*<0.619`$, $`0<s_*-s_{\min}<0.00018`$ |
| $`0\le t\le0.55`$ and $`0.70\le t\le0.9`$ | $`\vert s\vert <0.151<s_{\min}`$ |
| $`t\le0.55`$ and $`0.70\le t\le0.9`$ respectively | $`w>0.04`$ and $`w<-0.04`$ |
| $`t=0.9`$ | $`d>V(\arcsin s_{\min})+0.002`$ |
| Window | $`0.14<s<0.16`$, $`4.2<K_\ell<6.5`$ |
| Window | $`-0.005<S_K<-0.0036`$, $`-0.75<S_{tt}<-0.58`$ |
| Window | $`\vert S_{tK}\vert <0.009`$, $`0.0008<S_{KK}<0.0034`$ |
| Left and right ends of window | $`S_t>0.04`$ on the left, $`S_t<-0.04`$ on the right |

The [verifier](../../checks/research/verify_first_lobe.py) uses 288 fractional bits, two closed line-parameter bands with common boundary, 36 steps of width $`1/40`$ per band, degree 30 and four subintervals per step for readout. For the second cover it uses 336 bits, three bands, 54 steps of width $`1/60`$ per band, degree 34 and eight readout intervals per step. It also checks the symbolic derivative identities, the constants in (CF3) and the independent sector inequalities of Theorem K. In the table $`V`$ has angular argument. In code the function of $`s`$ is $`V(\arcsin s)`$.

The post-window $`d`$ bound excludes **all later times**, since $`d`$ increases and $`V`$ strictly decreases in $`|\theta|`$ between the poles. An ejection after the line cannot escape this angular interval, since $`d>3`$ there. On the window $`K(t,0)=0`$, $`K_\ell>4.2`$, so at every $`t`$ the inverse exists throughout $`0\le K\le0.05`$. It also exists up to the end of the measured range at that $`t`$. If $`K\ge0.05`$ in this range, then

```math
              S(t,K)\le S(t,0)-0.0036 K < s_{\min},
```

using the first parabolic maximum. This also excludes **every** possible target at $`\ell=0.015`$, with strict clearance in the entire finite calculation.

To exclude arbitrarily large $`\ell`$, take the $`\ell=0.015`$ reference arc. By the signs of $`w`$ it has its first turn in the window, strictly below $`s_{\min}`$. For a larger $`\ell`$, both $`D_L`$ and $`k`$ start strictly larger. Apply (T2) again up to a first turn, now with **decreasing** $`V`$. The off-diagonal signs are unchanged. If the larger-$`\ell`$ orbit could reach a larger angle on this leg, at the reference turn it would have $`d\ge V`$, which forbids a passage. Subsequent turns have strictly decreasing absolute angles. This argument also excludes an asymptotic approach to $`s_{\min}`$, since the reference turning angle is strictly smaller.

## Counting and resolving the merger

For each $`K\in[0,0.05]`$, the strictly concave profile in the window has a unique interior maximum $`M(K)`$. The bounds give

```math
  -0.005 < M'=S_K<-0.0036,\qquad
  0.0008 < M''=S_{KK}-S_{tK}^2/S_{tt}<0.0036 .                \tag{CF4}
```

At the ends, $`M(0)=s_*`$, $`M(0.05)<s_{\min}`$. Analytic inversion gives precisely (CF1), with
$`E_c(H)=M^{-1}(s_H)/r_H`$. Its derivative is negative because $`s_H`$ and $`r_H`$ increase. The same test gives the two endpoint alternatives of the theorem.

There is a simple rigorous approximation at every height in (CF1). If $`T_*`$ is the normalized physical duration at the first parabolic turn, then

```math
 M'(0)=\cos\theta_*\,\frac{3v_*T_*/2-1}{V_\theta(\theta_*)},
          \qquad 0.00445693700789<-M'(0)<0.00445693700790 .
```

Indeed normalize final size to one along the maximizing curve. The endpoint contribution to the first variation of the abbreviated action is $`w\,d\theta`$, zero there at $`K=0`$. Differentiate $`v^2/2=K+V-w^2/2`$ as at the line. With $`\lambda=-M'(0)`$, start $`K_c`$ in $`[0,0.05]`$ and iterate the interval inclusion

```math
         K_c\in (s_*-s_H+[0.0008,0.0036]K_c^2/2)/\lambda .
```

For example this gives $`9.8120419\,10^{-8}<E_c(0.13314578)<9.8120422\,10^{-8}`$.

For the finer enclosure at $`H=0.133`$ use the independent pole chart of the velocity construction, at the rational energy printed as `E_EXAMPLE` in the code. Set the second mode to zero. This gives exactly the meridian by reflection and uniqueness of the chart. Take the first amplitude at the rational `A_EXAMPLE` and at offsets $`\pm10^{-36}`$. The chart has degree 26 and 480 fractional bits. Propagate each over 26 log-radius units in 208 steps of degree 76, then repeat over 27 units with 243 steps of degree 84. This time propagate only the state. In each case the output has a single earlier line-up at a verified log radius $`x=\log(\ell/K)`$. The early chart stays at the pole side. The three endpoint sines exceed $`s_{\min}`$, so the window applies, and $`0.03<K<0.05`$. At fixed $`K`$,

```math
            |dx/dt|=vK/(\ell K_\ell)>0.75 .
```

The three $`x`$ intervals are strictly ordered. The middle sine exceeds both others, so the maximizer lies between the outside times. The whole time spread is below $`5\,10^{-37}`$. Bound the excess over the middle sine by $`3/8`$ times the squared spread using (CF4) and $`S_{tt}`$. Now divide the signed residual from $`s_H`$ by $`r_H[0.0036,0.005]`$ and add the trial energy. Both runs enclose $`E_c`$ in the displayed range, with width less than $`3\,10^{-71}`$ each. Offsetting the center amplitude by $`10^{-28}`$ fails the interior-maximum test as expected. This procedure makes no equality inference from a tiny residual.

## Persistence with changes of masses and shape

We give the details needed because compact energy intervals alone would give a weaker assertion. The transverse equation (K5) remains valid at positive energy, since the angular equation in $`\tau`$ is unchanged, and the same bound on $`w^2`$ holds. The solution from a positive small transverse mode has strictly positive transverse displacement up to the observation. One can take the variation on a sufficiently early fixed-radius section. There its derivative has the strictly positive leading slope of the pole graph, since $`k`$ and the shape displacement are small there. If a correction of the observation radius or the energy is needed to keep it fixed, the correction along the symmetric family has transverse displacement zero. In the meridian the variables $`(t,\ell)`$ are regular parameters by the transverse first line and its ordered graph, and replacing $`\ell`$ by $`K`$ is regular on the window. At zero energy one may use similarity to set the terminal radius before making this change. Hence transverse shape is a valid coordinate, leaving a scalar equation with $`S_{tt}<0`$ and $`S_K<0`$ at the merger. The other roots are regular. The direct solution is a regular graph by Theorems A and E. Analytic inversion and compactness in Theorem J prove persistence on every sufficiently large fixed compact energy interval, including the uniqueness of the perturbed transition. By compactness one covers the complement of a small neighborhood of that transition by finitely many regular neighborhoods. The single crossing is transverse and ordinary, so these histories also persist.

Suppose extra nondirect solutions appeared for arbitrarily close parameters at energies tending to infinity. Normalize outgoing energy to $`1/2`$. Theorem CB gives a limiting ejection with the prescribed hyperbolic velocity shape at infinity. Moreover the line-up has to occur in a fixed bounded radius range. On the high end this follows from the uniform shape-variation bound there and the noncollinear limiting target. On the small end it follows from the common early chart in Theorem CB. Thus the limiting orbit has an alignment, possibly a binary, before its observation at infinity.

The proof of the sector assertion of Theorem K applies at this infinite end as well. The increasing $`d`$ has limit at most the specified $`V`$, and the gaps are eventually above $`0.61`$. All the strict exclusions on finite prefixes follow unchanged. In a remaining asymmetric sector the longitude moves strictly away from the Euler edge, so cannot converge to the specified Euler meridian. Thus this limiting ejection is symmetric. It has a finite line parameter $`\ell`$. For $`\ell\le0.015`$, the finite test through $`t=0.9`$ gives a $`d`$ bound incompatible with the limit. For larger $`\ell`$ the comparison with the reference turn prevents approach to the target. This contradiction rules out extra launches on the whole high end and proves the open-neighborhood assertion. $`\square`$
