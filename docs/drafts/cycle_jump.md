# Finding a distant encounter by its index

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_cycle_jump.py)

**Research draft.** The full argument has not been verified in Lean.

The included replay checks the long jumps, counts and brackets. The separate comparison with a second integrator is described here but its software is outside this repository.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)

</details>

Here is an implementation of the large-step idea using exact rational coefficients. It tests the sensitive clock at an actual binary and resolves changes caused by the third body. It covers a distant regime in a single expansion. The general complexity proof in Theorem AA also allows many such blocks and switches to ordinary and binary charts. That entire adaptive polynomial-time construction is a theoretical algorithm.

## An analytic expansion valid across every binary

Write $`x=q_2-q_1`$, $`y=q_3-(m_1q_1+m_2q_2)/(m_1+m_2)`$, $`\alpha=m_1/(m_1+m_2)`$, $`\beta=1-\alpha`$ and $`\mu=m_1m_2/(m_1+m_2)`$. Take $`G(m_1+m_2)=2`$, $`0<Gm_3\le3`$ and initial inner energy $`h=-2\mu`$. Let

```math
 y(0)=Y_0/d,\qquad |Y_0|=1,\quad |\dot y(0)|\le1,\qquad d>0.
```

Use (AA9) in these units with $`W=\sqrt{-2\mu/h}`$, $`d\theta/ds=1/W`$, $`z=Ww`$ and $`Y=dy,\ v=\dot y,\ \tau=dt`$, where the last expression means the product of $`d`$ with elapsed time. An ordinary horizontal initial lift has $`|u|^2+|z|^2=1`$. Use the rotating variables

```math
   u=A\cos\theta+B\sin\theta,\qquad z=B\cos\theta-A\sin\theta .
```

Then $`A(0),B(0)`$ are just $`u(0),z(0)`$. With $`\rho=u\cdot u`$, $`x=Q(u)`$ and $`\mathcal G(D)=D/(D\cdot D)^{3/2}`$ put

```math
 \begin{split}
 g_1&=\mathcal G(Y+d\beta x),\qquad g_2=\mathcal G(Y-d\alpha x),\\
 f&=Gm_3 d^2(g_2-g_1),\qquad
 f_y=-G(m_1+m_2+m_3)d^2(\alpha g_1+\beta g_2),\\
 b&=W^2 z\cdot L(u)^t f/2,\qquad
 P=W^2\rho L(u)^t f/2+z b .
 \end{split}
```

The exact equation in $`\theta`$ is

```math
 A'=-P\sin\theta,\quad B'=P\cos\theta,\quad W'=W b,\quad
 Y'=d vW\rho,\quad v'=f_y W\rho,\quad \tau'=d W\rho .          \tag{AB1}
```

In particular $`u'=z,\ z'=-u+P`$. The frequency correction $`W'`$ follows from $`h'=2\mu L(u)z\cdot f`$ in this clock. The initial $`W=1`$ stays positive on the real blocks used here.

For a requested phase horizon $`\Theta\ge1`$ set

```math
 D_*^{-1}=\min(256\Theta,\ 3\max(\Theta,256)),\qquad q=d/D_*.
```

If $`q<1`$, every coordinate in (AB1) has error at most

```math
                      2q^{m+1}/(1-q)                            \tag{AB2}
```

after retaining powers of $`d`$ through $`m`$, uniformly on $`0\le\theta\le\Theta`$.

To prove this, continue $`d`$ to the complex disk $`|d|\le D_*`$. Use the complex Euclidean norm but the bilinear extension of the equations. Allow changes of $`1/32`$ in the joint vector $`(A,B)`$, $`W`$ and $`v`$, and $`1/4`$ in $`Y`$ from their initial values. Since $`|d|\le1/256`$, $`\|L(u)\|\le\sqrt3 |u|`$, $`|x|<2`$ and $`\rho`$ has absolute value at most $`(33/32)^2`$, the two arguments of $`\mathcal G`$ differ from $`Y_0`$ by less than $`0.26`$. Their squared arguments differ from 1 by less than $`0.59`$, so both $`|g_i|<5`$. This bounds $`|f|`$ by $`30|d|^2`$ and $`|f_y|`$ by $`25|d|^2`$. Since $`|\rho|+|z|^2\le(33/32)^2`$, (AB1) bounds each of $`|P|,|W'|,|v'|`$ by $`40|d|^2`$. In either choice of $`D_*`$, $`40\Theta D_*^2<1/32`$.

For $`D_*=1/(256\Theta)`$, direct integration gives $`|Y-Y_0|,|\tau|<1/4`$. In the other case use $`u_0=A(0)\cos\theta+B(0)\sin\theta`$. The change of $`\rho`$ from $`|u_0|^2`$ is at most $`65/1024`$, and the latter integrates to at most $`\Theta/2+1`$ on every prefix. Both displacements are at most

```math
       D_* (33/32)^2(\Theta/2+1+65\Theta/1024)<1/4
```

for $`D_*=1/(3\max(\Theta,256))`$. All bounds improve the assumed margins. This proves continuation and analyticity in the parameter throughout the disk. Every coordinate has modulus below two, giving (AB2) by Cauchy's estimate.

## Computing and reading the coefficients

All positive-order right sides in (AB1) depend only on earlier coefficients, because the field vanishes at $`d=0`$ for arbitrary state. More explicitly each term contains $`d`$ or $`d^2`$. The exterior reciprocal cube of a squared argument $`R`$ is computed from $`2R C_d+3R_d C=0`$ with $`C(0)=1`$. The functions of phase used at each order are precisely polynomials in $`\theta,\cos\theta`$ plus $`\sin\theta`$ times such a polynomial. They form a ring by $`\sin^2\theta=1-\cos^2\theta`$ and have primitives in the same ring by integration by parts. The verifier differentiates each computed primitive and checks its initial value. For rational seeds all this arithmetic is exact. The code then collects like powers before evaluating with real balls and adds (AB2) to **each** component before projecting. Physical time and the exterior displacement require division by $`d`$. A Newton iterate proposes a phase. Only strict interval signs around the proposal give a clock bracket.

Take $`m_1=m_2`$, $`u(0)=(1,0,0,0)`$, $`z(0)=0`$, and exterior vectors $`Y_0,v(0)`$ in the first two coordinate directions. Symmetry or (AB1) keeps the pair on the third axis and the third body in its perpendicular plane relative to the binary center. Only the first KS coordinate is active. Throughout the block this coordinate and its derivative differ from $`\cos\theta,-\sin\theta`$ by at most $`1/32`$. Thus there is exactly one zero in every complete interval of radius $`1/4`$ around $`(j-1/2)\pi`$ for $`j=1,2,\ldots`$, with no others outside these intervals. For a requested $`j`$ with this interval contained in the block, the code certifies a narrower bracket by signs of the KS coordinate, bypassing the flat physical clock. The pair distance at this actual instant is exactly zero. If the two exterior initial vectors are independent the resulting motion is spatial.

## Two tests

For the spatial binary test set

```math
       m=(1,1,3),\quad G=1,\qquad Y_0=(1,0,0),\quad v(0)=(0,1,0)
```

and use the symmetric seed. For the unequal test set

```math
 \begin{gathered}
   m=(1,2,3),\quad G=2/3,\quad
   u(0)=(3/5,0,0,0),\quad z(0)=(0,0,4/5,0),\\
   Y_0=(2,1,2)/3,\qquad v(0)=(-1,2,2)/3 .
 \end{gathered}
```

Then $`x(0)=(0,0,9/25)`$ and $`\dot x(0)=(8/3,0,0)`$. Without the third body the second coordinate of $`x`$ would remain zero. Denote this coordinate at time $`N`$ by $`x_2(N)`$, and the time of collision number $`N`$ in the symmetric test by $`T_N`$. The isolated radial binary would collide at $`(N-1/2)\pi/2`$.

| $`1/d`$ | $`N`$ | $`T_N-(N-1/2)\pi/2`$ | $`x_2(N)`$ |
|---:|---:|---:|---:|
| $`2^{15}`$ | $`128`$ | $`-2.93494\,10^{-12}`$ | $`3.95100\,10^{-13}`$ |
| $`2^{30}`$ | $`1,048,576`$ | $`-6.86046\,10^{-22}`$ | $`1.15374\,10^{-22}`$ |
| $`2^{96}`$ | $`1,099,511,627,776`$ | $`-1.79067\,10^{-75}`$ | $`3.38495\,10^{-76}`$ |

Entries are rounded. At the largest index the time is approximately
$`1\,727\,108\,826\,178.0330285372723307491`$ and the unequal pair distance at the specified time is approximately $`0.54958715310727227116`$. For this row use $`\Theta=2^{43}`$, degree 12, 720-bit ball arithmetic and phase bracket half-width $`2^{-350}`$. All returned phase, time and Cartesian position widths are below $`10^{-102}`$. Degrees 10 and 23 give overlapping independent truncations. For the smaller rows use $`\Theta=4N`$ and degree 23. The examples illustrate dynamical corrections far smaller than the leading motion. The large count is achieved with a very distant third body.

There is a separate comparison with the single-pair canonical Hamiltonian in the clock $`dt/ds=\rho`$, with the energy computed from the Cartesian seed and two independent exterior reciprocal coordinates. At $`1/d=2^{22}`$ two validated grids of 40 and 70 steps in $`s`$ cover five ordinary observation times in each case and three exact binary times in the symmetric case. All 300 matching position, speed-component and time interval pairs intersect. The largest combined width is below $`4\,10^{-27}`$. The late readings rely on (AB2), the sign brackets and the indexing argument. The shorter direct integrations check the equations and code without having to assume the phase corrections are negligible.

[Expansion and readout](../../checks/src/cycle_jump.py) and [replay of the long jumps](../../checks/research/verify_cycle_jump.py).

## Counting minima from the same coefficients

For an initial radial turn $`u(0)\cdot z(0)=0`$ put $`e=|2|u(0)|^2-1|`$, the isolated eccentricity. Assume $`e\ge1/4`$. The unperturbed derivative $`\rho_0'`$ is a sine of frequency two and amplitude $`e`$. The true derivative is $`2u\cdot z`$, and $`\rho''=2(|z|^2-\rho+u\cdot P)`$. From the $`1/32`$ bound on the pair of rotating variables,

```math
        |\rho'-\rho_0'|\le 65/1024,\qquad
        |\rho''-\rho_0''|\le 130/1024+2(33/32)40d^2<0.13 .
```

The first inequality uses the symmetric quadratic form with off-diagonal identity blocks, of norm one. The same estimate for the diagonal difference gives the second inequality. Away from the intervals of radius $`\pi/12`$ about the isolated turns, $`|\rho_0'|\ge e/2`$. Inside each interval $`|\rho_0''|\ge\sqrt3 e`$. The initial zero is exact, and there is exactly one zero of the correct type in every later complete interval with none between them. This gives an ordered index for **all** inner minima, including binary minima. The code uses signs of $`u\cdot z`$ in a verified interval around the index, with the actual Newtonian perturbation in (AB1). To count through a physical time it finds two adjacent indices with arrival times on strict opposite sides. Failure to certify those inequalities returns no count.

At $`1/d=2^{96}`$ both examples have exactly **699,970,842,190** strict inner minima in $`0<t<2^{40}`$. In the unequal case the two neighboring times are about $`1\,099\,511\,627\,775.58225`$ and $`1\,099\,511\,627\,777.15305`$. The first of these minima has gap larger than $`9/25`$ by between $`4.95\,10^{-76}`$ and $`4.96\,10^{-76}`$. In the spatial binary case the neighboring times are about $`1\,099\,511\,627\,774.79685`$ and $`1\,099\,511\,627\,776.36765`$. Every minimum of the latter pair is an exact binary. The count only uses the single expansion and its uniform estimates. No array with one entry per event is built.
