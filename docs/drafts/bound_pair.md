# When a pair stays bound

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AH · Final average velocities and pair energy](escape_observables.md)

</details>

The energy error in (AH1) has size $`O(1/R)`$. For an escaping third body one can remove the main part of that error using the outer two-body energy. We give a one-observation test and a direct finite-time formula with an error bound. They work at **either sign of the energy**. All masses are positive. In particular the influence of the escaping body on the pair is included.

## A certificate for the whole future

Use masses $`m_i,m_j`$ in the pair and $`m_k`$ outside it. Let $`x=q_j-q_i`$ and let $`y`$ go from their mass center to $`q_k`$. Put $`r=|x|`$, $`Y=|y|`$, let $`\mu,\nu`$ be the inner and outer reduced masses and write

```math
 p=G(m_i+m_j),\quad P=G\sum m_i,\quad c=\mu p,\quad
 C=Gm_k\mu,\quad a=\max(m_i,m_j)/(m_i+m_j).
```

Write $`E`$ for centered energy. Use the *signed* binding $`b=c/r-\mu|\dot x|^2/2`$. At an inner binary use $`b=\nu|\dot y|^2/2-E-U_{\rm out}`$ where $`U_{\rm out}`$ is the positive exterior potential. Choose a trial $`0<L<b(0)`$ and put

```math
 d=c/L,\qquad W=Y-ad,\qquad
 Q=U_{\rm out}-\nu P/Y,\qquad
 B_*=\nu|\dot y|^2/2-E-\nu P/Y=b+Q.                            \tag{AK1}
```

The origin in this section is the instant of the test. Initial observations carry subscript zero.

**Theorem AK.** Suppose $`W_0,\dot Y_0>0`$. Compute

```math
 \begin{split}
 v&=\sqrt{\dot Y_0^2-2P/W_0}>0,\qquad
 V=|\dot y_0|+P/(v W_0),\qquad q=C d^2/W_0^3,\\
 B_\pm&=B_{*0}\pm qV/v,\qquad B_- - q>L .
 \end{split}
\tag{AK2}
```

If the two strict tests hold, the motion continues forever, with analytic continuation at any inner binaries. For all $`t\ge0`$,

```math
 \begin{split}
    r&\le d,\qquad v\le\dot Y\le |\dot y|\le V,\qquad
    B_-\le B_*\le B_+,\qquad |b-B_*|\le C d^2/W^3,\\
    |H-H_0|&\le \tau=\frac{C d^2}{\nu v}
           \left(\frac{3}{2W_0^2}+\frac{ad}{W_0^3}\right),
                 \qquad H=y\times\dot y .
 \end{split}
\tag{AK3}
```

Both $`b`$ and $`B_*`$ approach the same positive limit in $`[B_-,B_+]`$. At any later observation the limiting binding differs from $`B_*`$ by at most $`C d^2 V/(vW^3)`$. If $`j_0=|J-\nu H_0|-\nu\tau>0`$ for total angular momentum $`J`$, then also

```math
                         r\ge j_0^2/(2\mu c) .                 \tag{AK4}
```

*Proof.* While $`b>L`$ one has $`r\le d`$. On the segment from either member of the pair to its mass center the exterior distance is at least $`W`$. Thus $`|\ddot y|\le P/W^2`$. Integration of $`\ddot Y\ge-P/W^2`$ against $`\dot Y`$ gives the lower speed bound, and integration in time gives the upper one. These arguments hold across the pair's binaries by regularity of the exterior variables.

Taylor expand the two exterior terms about the mass center. The first powers of the two offsets cancel. Their mass-weighted sum of squared lengths is $`\mu r^2`$. For $`F(z)=1/|z|`$, the second differential has norm $`2/|z|^3`$. For a unit vector $`u`$ the squared norm of $`D^3F(z)[u,u,\cdot]`$ is

```math
 |z|^{-8}(9-18s^2+45s^4)\le36|z|^{-8},\qquad s=u\cdot z/|z|.
```

Consequently

```math
 |Q|\le C d^2/W^3,\qquad |\nabla_y Q|\le3 C d^2/W^4 .
```

The advantage of (AK1) is the exact identity $`\dot B_*=\dot y\cdot\nabla_y Q`$. No derivative of the fast inner motion enters it. Integrating from any instant to the end of the provisional interval gives variation at most $`C d^2 V/(vW^3)`$. Hence $`b\ge B_- - q>L`$ and $`W`$ increases. There can be no first failure. Integrating $`\dot H=y\times\nabla_y Q/\nu`$ gives (AK3) by writing $`Y=W+ad`$. The inner angular momentum has norm at least $`j_0`$ and squared norm at most $`2\mu c r`$, giving (AK4). This proves the test and the limiting assertions. $`\square`$

This test will eventually succeed on any permanent negative-binding pair with positive exterior asymptotic speed, if applied at sufficiently late ordinary observations and with a fixed $`L`$ below the limiting binding. Indeed then $`Y\to\infty`$, $`\dot y`$ has its nonzero limit and $`\dot Y`$ tends to its norm. The positivity in (AK4) is an additional conclusion.

## Velocities, directions and positions of the exterior body

Set $`g_\pm=\sqrt{2(E+B_\pm)/\nu}`$ for the following refinements, requiring $`g_->0`$. Then

```math
 \dot Y^2=2(E+B_*)/\nu+2P/Y-|H|^2/Y^2,\qquad
 \lambda=\max\{v,\sqrt{(g_-^2-(|H_0|+\tau)^2/Y_0^2)_+}\}\le\dot Y.
```

In particular

```math
 Y_0+\lambda t\le Y(t)\le Y_0+g_+t+
                  \frac P{g_+\lambda}\log(1+\lambda t/Y_0).
```

The upper bound follows from $`\dot Y\le g_++P/(g_+Y)`$. For $`n=y/Y`$ use

```math
  \alpha(t)=\int_0^t\frac{ds}{Y(s)^2},\qquad
  \frac{t}{Y_0(Y_0+Vt)}\le\alpha(t)\le
  \frac{t}{Y_0(Y_0+\lambda t)} .
```

In this variable $`dn/d\alpha=H\times n`$. Thus

```math
 |n-n_0-\alpha H_0\times n_0|
     \le \tau\alpha+\tfrac12 |H_0|(|H_0|+\tau)\alpha^2 .        \tag{AK5}
```

The inequality follows by integration using $`|n-n_0|\le (|H_0|+\tau)\alpha`$. These bounds work also at $`t=\infty`$, taking limits on the two fractions. The limit of $`\dot y`$ exists by the acceleration bound. Its direction is $`n_\infty`$ and its speed is in $`[g_-,g_+]`$. The individual average velocities follow by the mass-center formulas, since $`x`$ remains bounded.

For a more precise finite-time result write $`h_\pm=|H_0|\pm\tau`$. Suppose $`h_->0`$ and $`g_-^2Y_0^2+2P Y_0>h_+^2`$. Use

```math
 F_{g,h}(z)=\sqrt{g^2z^2+2Pz-h^2},\qquad
 A_{g,h}(z)=\frac{F_{g,h}(z)-(P/g)\log(g F_{g,h}(z)+g^2z+P)}{g^2}.
```

The flight time from $`Y_0`$ to $`z\ge Y_0`$ lies between the increments of $`A`$ evaluated at $`(g_+,h_-)`$ and $`(g_-,h_+)`$, respectively. Indeed $`A'=z/F_{g,h}`$ bounds $`1/\dot Y`$ in these two cases. Invert the increasing bounds by interval bisection. On the same range $`\alpha`$ lies between the increments of

```math
       -\frac1h\arcsin\frac{h^2/z-P}{\sqrt{P^2+g^2 h^2}}
```

at the same two parameter choices. This follows by differentiation and comparison of the integrands $`1/(z F_{g,h}(z))`$. In bounding the first increment use the largest possible starting radius and smallest final radius, or zero if the ranges overlap. Reverse those choices for the second increment. Now

```math
 \left| n - n_0\cos(|H_0|\alpha)-
     \frac{H_0\times n_0}{|H_0|}\sin(|H_0|\alpha)\right|\le\tau\alpha .
                                                               \tag{AK6}
```

This is variation of constants about a rotation with the fixed axis $`H_0`$. The reference rotation preserves norms. Use $`y=Yn`$ and $`\dot y=\dot Y n+(H\times n)/Y`$ to finish the outer readout.

## An inner clock with a summable defect

Use (AK4). Write $`a_o=c/(2b)`$ and introduce the scalar components of eccentricity and the unwrapped mean anomaly

```math
 X=1-r/a_o=e\cos u,\quad Z=x\cdot\dot x/\sqrt{pa_o}=e\sin u,\qquad
               \ell=u-Z .
```

These are instantaneous two-body elements. In this subsection $`e`$ denotes eccentricity. Squaring gives $`e^2=X^2+Z^2=1-|J-\nu H|^2/(\mu^2 p a_o)`$. Assume a strict lower bound $`e_*>0`$ by (AK3), for example use the upper bound for $`|J-\nu H|`$ and

```math
                    a_o\ge a_*=\frac{c}{2(B_++q)} .
```

These hypotheses exclude circular and radial degeneracies. Put

```math
 \begin{split}
 F_0&=2Gm_k d,\qquad W_b=Gm_k c\sqrt{2\mu/L},\\
 N(b)&=\sqrt p\,(2b/c)^{3/2},\qquad N'_*=(3/c)\sqrt{2p(B_++q)/c},\\
 C_\ell&=\frac{2d W_b}{c e_*}+
        (1+1/e_*)\left(\frac{dF_0}{\sqrt{p a_*}}+\frac{W_b}{2L}\right).
 \end{split}
```

Then

```math
 \left|\dot\ell-N(b)\right|\le C_\ell/W^3,\qquad
 \ell(t)-\ell(0)\in t[N(B_-),N(B_+)]+[-\Delta,\Delta],\quad
 \Delta=\frac{C_\ell+N'_* C d^2}{2v W_0^2}.                   \tag{AK7}
```

To prove this, write $`f`$ for the difference in the two accelerations due to $`m_k`$. On the segment between the bodies, the derivative of the inverse-square vector field gives $`|f|\le2Gm_k r/W^3`$. Since $`r^2\mu^2|\dot x|^2=2\mu(cr-br^2)`$, maximizing $`cr-Lr^2`$ gives $`|\dot b|\le W_b/W^3`$. With $`f=0`$ at a given state one has $`\dot a_o=0`$, $`\dot X=-\dot r/a_o`$ and $`\dot Z=(|\dot x|^2-p/r)/\sqrt{p a_o}`$. These imply $`\dot u=N(b)a_o/r`$ and $`\dot\ell=N(b)`$ by direct substitution. The extra terms from $`f`$ in $`\dot X,\dot Z`$ are

```math
          -2r\dot b/c,\qquad x\cdot f/\sqrt{p a_o}+Z\dot b/(2b) .
```

The argument of $`X+\mathrm i Z`$ has differential norm $`1/e`$. Use $`|Z|\le1`$, and bound $`|N(b)-N(B_*)|\le N'_* C d^2/W^3`$. Integration using $`W\ge W_0+vt`$ proves (AK7). The error $`\Delta`$ outside the frequency interval is uniform in the requested time. The frequency interval itself incurs a linearly growing phase uncertainty. One may also use the limiting $`b_\infty`$ in place of $`B_*`$ in the proof, with $`C d^2`$ replaced by $`C d^2(1+V/v)`$ in the frequency error. It follows that $`\ell(t)-t N(b_\infty)`$ converges with a tail of order $`W(t)^{-2}`$.

If $`N(L)>C_\ell/W_0^3`$, mean anomaly is strictly increasing. The radial derivative has the sign of $`\sin u`$, and $`\ell=u-e\sin u`$ lies in the same interval between consecutive multiples of $`\pi`$ as $`u`$ does. Thus strict minima occur exactly at the multiples of $`2\pi`$ in $`\ell`$. Choose $`\ell(0)\in(0,2\pi)`$. Whenever the two bounds for $`\ell(t)/(2\pi)`$ are strictly between the same two consecutive integers, the lower integer counts **every** intervening minimum. This conclusion requires no test at any intervening period.

To recover the instantaneous state, introduce the eccentricity vector

```math
       A=\dot x\times(x\times\dot x)/p-x/r .
```

It has norm $`e`$. Its derivative is $`(f\times(x\times\dot x)+\dot x\times(x\times f))/p`$. Therefore

```math
                 |A-A_0|\le\frac{F_0\sqrt{2pd}}{pvW_0^2}.       \tag{AK8}
```

Indeed $`r|\dot x|\le\sqrt{2p d}`$. Use the box for $`A`$, the binding in (AK3) with the improved lower bound $`W_0+\lambda t`$ for $`W`$, and

```math
     e_1=A/e,\qquad e_2=\frac{J-\nu H}{|J-\nu H|}\times e_1 .
```

Invert $`u-e\sin u=\ell\bmod 2\pi`$ on $`[0,2\pi]`$ by interval bisection, since $`1-e\cos u>0`$. Then

```math
 \begin{split}
 x&=a_o\big((\cos u-e)e_1+\sqrt{1-e^2}\sin u\,e_2\big),\\
 \dot x&=\frac{\sqrt{p a_o}}{r}\big(-\sin u\,e_1+
                                \sqrt{1-e^2}\cos u\,e_2\big).
 \end{split}                                                     \tag{AK9}
```

These algebraic identities follow by taking components along $`A`$ and $`(x\times\dot x)\times A`$. They hold also for a varying orbital plane. Finally restore the two mass centers. A failed bound on an angle, root, speed or count is an inconclusive calculation.

## Exact-input examples

The escape and phase tests (`bound_pair.py`) and distant readout (`kepler_tail.py`) use interval arithmetic. The verifier (`verify_kepler_tail.py`) takes

```math
 \begin{gathered}
 m=(1,2,3),\quad G=1/3,\quad x_0=(1,0,0),\quad
 \dot x_0=(1/2,1,0),\\
 y_0=2^D(3,4,12)/13,\qquad
 \dot y_0=(1,2,2)/10 .
 \end{gathered}
```

The inner mass center starts at rest at the origin. These are spatial motions of negative total energy. Each row uses the initial state only. The errors reported are maximum **full widths** among the nine Cartesian coordinates or the nine velocity components at the specified time.

| $`D`$ | Time | Number of inner distance minima | Position width below | Velocity width below |
|---:|---:|---:|---:|---:|
| 24 | $`2^{44}`$ | $`1\,818\,577\,593\,735`$ | $`3.8\,10^{-7}`$ | $`4.2\,10^{-8}`$ |
| 30 | $`2^{44}`$ | $`1\,818\,577\,593\,735`$ | $`1.5\,10^{-12}`$ | $`1.6\,10^{-13}`$ |
| 141 | $`2^{300}`$ | $`\approx2.106\,10^{89}`$ | $`9.5\,10^{-36}`$ | $`1.1\,10^{-36}`$ |

In the last row the checked integer, split for readability, is

```math
 \begin{gathered}
 210576899018801989447816069343\\[-2pt]
 262918538162385847765217028530\\[-2pt]
 253421383743096185488912022806 .
 \end{gathered}
```

At $`D=24`$ the first coordinate of body 3 differs from its free linear motion by between $`-1\,039\,084`$ and $`-1\,039\,083`$. This is an effect of the mutual attraction on the outer motion. The example deliberately places the third body far enough away to keep the tidal perturbation of the inner phase small.

There is a separate short-time control. Integrate the Cartesian equations with three reciprocal gaps as extra variables, each satisfying $`(1/r)'=-x\cdot\dot x/r^3`$. Test that these independent position and velocity boxes lie inside the analytic ones. At $`D=8`$ and $`D=24`$ this succeeds at every half time unit through times 16 and 32 respectively. These checks use the same interval Taylor backend for a different differential equation. The very long times are justified by (AK1)–(AK9), without a trajectory of comparable length for comparison. In the close triple example of the forecast tests, the test is applied **after** a strongly interacting part, with its input enclosed by the regularized solver.
