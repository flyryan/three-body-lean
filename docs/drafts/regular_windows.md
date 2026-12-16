# How far can we compute before a lineup?

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [BH · Minimum separation during a direct fall](direct_scales.md)
* [BJ · How much work to find a direct collapse?](polynomial_collapse.md)

</details>

Here is an efficiency result with **no fixed mass ratio**. The end of the requested interval may itself be singular, with no specified lower bound on how small the triangle becomes.

**Proposed theorem BM.** Start from ordinary noncollinear data in a plane or in space. Assume zero centered angular momentum. Give a positive duration $`T`$ and assume that the bodies are noncollinear on $`0<t<T`$. Include $`T`$ itself in the requested position history. All energies are allowed. Given rational data of total length $`B_0`$, a continuous piecewise polynomial of the three Cartesian positions, uniformly accurate to $`2^{-n}`$, costs polynomial bit work in $`1+B_0+n`$. So do positions and minimum and maximum pair distances on rational closed subintervals, including singletons, charging also the bits of the times. The final positions are interpreted by continuity. This includes an ordinary line-up, a binary, or a triple collision at the right endpoint.

One may use approximation oracles in place of exact rationals. In that statement $`B_0\ge1`$ bounds logarithmic scales. Take all absolute input sizes, reciprocal positive masses, reciprocal $`G,T`$ and inverse initial least singular value of the two-edge matrix at most $`2^{B_0}`$. A bound on those scales is sufficient. Only $`O(1+B_0+n)`$ places after the point are needed from the inputs. A known upper bound on the time of a line-up does not supply the hypothesis. The absence of **earlier** line-ups is a promise, and need not be decided by the algorithm.

There is no division by an observed terminal distance. There is also no requirement of collapse. The radial size may grow, shrink or turn around. The price for including a possible singular end is that we promise positions there. Ordinary velocities on a closed interval strictly before $`T`$ can be computed as well, charging the bits needed to describe the positive relative time margin.

## Measuring many scales on an ordinary interval

Use normalized time $`t`$ in $`[0,1]`$, replacing gravity by $`T^2G`$. An input quantity bounded by $`2^{O(1+B_0)}`$ will be called controlled. We include the center motion exactly or approximate it separately. In unit mass coordinates let $`Y`$ be the two mass-orthonormal spatial columns and $`P`$ the symmetric rate with $`\dot Y=YP`$. Put

```math
  d(t)=\min(t,1-t),\quad
  g_{ij}=T^2G(m_i+m_j),\quad
  \mathcal L=\sum_{i < j}g_{ij}/r_{ij}^3 .
```

In this section $`\mathcal L`$ is a scalar. The Riccati inequalities (BH2) hold on the open interval. Their proof needs only zero spin and full rank there. In particular, on every band $`I`$ of length $`D`$ with $`d\ge D`$,

```math
                 D\int_I\mathcal L\,dt\le4 .                    \tag{BM1}
```

The following lemma is also useful for finding a path when neither endpoint velocity is given.

**Local lemma.** Use $`s\in[0,1]`$ on a band of length $`D`$, put $`\nu_i=D^2 g_i`$ for the three pairs, and write $`x_i`$ for the corresponding relative vectors, $`r_i=|x_i|`$, $`V_i=\max_s(r_i+|x'_i|)`$ with prime in $`s`$. Define $`l=\sum_i\nu_i/r_i^3`$. If $`\int_0^1 l\le4`$, then with absolute positive constants

```math
 \begin{split}
    r_i+|x'_i|&\ge c V_i,\qquad
       |\{s:r_i(s)\le a\}|\le C a/V_i,\\ \min r_i &\ge c\sqrt{\nu_i/V_i},\qquad
       \int_0^1\nu_i/r_i^2\,ds\le C\sqrt{\nu_i/V_i},\\ \int_0^1 |x'_i|/r_i\,ds&\le C(1+\log(V_i/\min r_i)).
 \end{split}                                                       \tag{BM2}
```

The measure is one-dimensional length. In particular the third bound is informative even for a very fast passage. It involves the speed, unlike the stronger estimate (BH1) for a motion having a total collision at one end.

To prove the lemma, use the internal acceleration of the pair and the difference of the two accelerations due to the third body. The inverse-square vector difference bound in the proof of (BH1) gives

```math
                         |x_i''|\le C_0 l r_i.
```

On the real domain one can use $`C_0=32`$. If two displacements differ by at least half the smaller length, use the triangle inequality on their inverse-square vectors. Otherwise integrate the derivative along their segment. The differential inequality for $`r_i+|x'_i|`$ in both directions gives $`c=\exp(-1-4C_0)`$ in the first estimate. To bound the measure, partition into intervals of length at most a fixed small $`\eta>0`$. In an interval meeting $`r_i\le\eta V_i`$ the radius is at most $`2\eta V_i`$ throughout. At the meeting point the speed is at least $`(c-\eta)V_i`$, and its vector varies by at most $`8 C_0\eta V_i`$ on this interval. Choose $`\eta`$ so that projection along the initial speed at the meeting point has derivative of position at least $`c V_i/2`$. The time spent in $`r_i\le a`$ is at most $`4a/(cV_i)`$ there. Sum over the fixed number of intervals, using the trivial bound for $`a>\eta V_i`$.

At a minimum $`m`$ of the gap, $`r_i\le2m`$ for a time of length at least $`m/V_i`$, with a one-sided or two-sided interval as available. The integral of $`l`$ yields $`m^2\ge\nu_i/(32 V_i)`$. On the levels $`2^j m\le r_i<2^{j+1}m`$, use the measure bound just proved. The integral of $`\nu_i/r_i^2`$ is at most a constant times $`\nu_i/(m V_i)`$ after summing a geometric series. The integral in the last line costs only a constant per level. This proves (BM2). All constants in the lemma are effective.

## Endpoint control without any terminal data

Let $`K_0\ge1`$ bound $`\|P(0)\|`$. It can be chosen controlled, since the initial position matrix has a controlled left inverse. The quadratic form comparison gives

```math
  P(t)\preceq\frac{K_0}{1+K_0 t}\mathrm{Id},\qquad
  -\mathrm{Id}/(1-t)\preceq P(t).
```

Consequently

```math
   (1-t)^2 Y(0)Y(0)^t\preceq Y(t)Y(t)^t
               \preceq(1+K_0t)^2 Y(0)Y(0)^t.                   \tag{BM3}
```

Indeed differentiate $`YY^t`$ and use its equation. The plane is fixed. Thus all sizes are controlled and every gap at $`t<1`$ is at least $`(1-t)`$ times a separated positive constant. With $`D_r=\langle Y,\dot Y\rangle`$, normalized energy $`E`$ and kinetic energy $`K`$, the virial identity gives

```math
      \int_0^t K\,dt=D_r(t)-D_r(0)-Et
          \le K_0\|Y(t)\|^2+|D_r(0)|+|E|.
```

Here we can even use $`K_0/(1+K_0t)`$ in the last expression. Thus a controlled constant times $`|b-a|^{1/2}`$ bounds each body's displacement on every interval $`[a,b]`$. This proves the continuous extension and supplies a cutoff $`1-\delta`$, with $`\delta=2^{-p}`$ and $`p=O(1+B_0+n)`$, after which the remaining error from holding positions constant is below $`2^{-n-2}`$. The runtime need never depend on data at the terminal point.

## An explicit choice of local time scale

On a middle band as in (BM1), with prime still meaning differentiation in $`s`$, put

```math
       H(s)=1+\sum_i |x'_i|/r_i+\sum_i \sqrt{\nu_i/r_i^3}.
```

The small-step rule uses a sufficiently small absolute constant times $`1/H(s)`$, rounded down to a comparable dyadic step, and shortened at the end of the band. This scale works for all mass ratios. At the point in question take time unit $`1/H`$ and divide each displacement by its own length. Its velocity in these units has norm at most one. While every relative displacement varies by at most $`1/4`$ in its units, the holomorphic relative accelerations are bounded in the same scaled variables. Indeed their real formula consists of an internal term and a difference as in the complex-neighborhood proof of Theorem BH. The weighted matrix bound is now $`l/H^2\le1`$. Compatibility of the three displacement vectors is preserved. The holomorphic existence disk in $`s`$ has radius at least $`c_1/H`$ with absolute $`c_1>0`$, and on a smaller disk positions and velocities vary by at most $`1/4`$ in their scales. This follows also by Picard iteration on a ball of the constrained vector space, using Cauchy's bound for the derivative on half the ball. Absolute constants can be used, for example the complex difference bound with $`C_0=256`$, field bound $`4096`$ on the quarter ball, derivative bound $`2^{16}`$ on its half, and time radius $`2^{-20}/H`$.

On a suitably shortened step $`H`$ stays comparable to its initial value. The upper estimate follows from the bounds just given. For the lower estimate, the constant and the frequency terms change by bounded factors. The sum of the speeds in the scaled units changes by an arbitrarily small constant upon shortening the time by a fixed factor. Thus apart from the last partial cell each step accounts for at least a fixed positive integral of $`H`$. By (BM1), (BM2) and Cauchy–Schwarz the number of cells on the band is

```math
               O\left(1+\sum_i\log(V_i/\min r_i)\right).
```

Use dyadic bands $`[D,2D]`$ and their right reflections between $`\delta`$ and $`1-\delta`$. The left cap $`[0,\delta]`$ is ordinary and can be made small enough to have an extension on a disk of quadruple its length by the initial bounds. On the middle interval all inverse gaps, accelerations and velocities are bounded by $`2^{O(B_0+p)}`$ by (BM3) and energy. Thus $`O((1+B_0+n)^2)`$ cells suffice.

## Accuracy, arithmetic and the promise

A cell count alone would not bound the number of initial digits. Measure perturbations in displacement and in **band** velocity. The derivative of the force in these variables has norm at most an absolute constant times $`l`$, in a tube where every displacement error is at most one quarter of its true gap. This follows directly from the inverse-square derivative bound and $`m_j\le m_i+m_j`$. The same estimates for errors in the coefficients have an additional factor at most $`2^{O(B_0+p)}`$, using the bounds already proved. On a band the integral of the state Lipschitz constant, including the velocity-to-position equation, is bounded by an absolute constant. Hence by Gronwall the amplification per band is bounded by an absolute constant, **independent of the number of cells**. Neighboring band velocities differ in scale by at most two. On the initial cap normalize likewise. Therefore the amplification over the entire calculation is $`2^{O(1+B_0+p)}`$.

More explicitly, take the usual Taylor polynomial of the local flow from the current approximate point. Use compatible displacements, for example two edges with the third their difference. Sum its local truncation and arithmetic errors in the band norm and propagate by the just stated bound. The argument is a bootstrap. Stop the comparison if any displacement error reaches one eighth its lower bound from (BM3), or a velocity error in band units reaches one eighth of that same bound. With a sufficiently large linear number of initial and local error bits, the propagated errors are smaller than half these thresholds and below the requested tolerance. The exact local flows from the approximate points also stay in the tube by the same estimate. This proves that the scale chosen at an approximate point is comparable to the true one, and that no stop is reached. Approximate speed norms near zero can be bounded by adding an absolute error smaller than the gap lower bound. The argument is valid even if the perturbations have nonzero spin.

The existence disks give geometric Taylor tails with prefactor at most $`2^{O(B_0+p)}`$. Divide the time radius by at least four to choose the cell length. Degree $`O(1+B_0+n)`$ then suffices. For clarity about bit cost, the series can be formed by adjoining variables $`w_i=(x_i\cdot x_i)^{-1/2}`$ with $`w_i'=-w_i^3 x_i\cdot x_i'`$. The resulting vector field is polynomial of fixed degree. At each restart approximate the three initial reciprocal roots to adequate dyadic precision by rational bisection. Through order $`k`$ the polynomial recurrence is a straight-line calculation of polynomial length. Its exact values have polynomial bit size. Indeed with a common input and field denominator $`b`$ a common denominator in degree $`j`$ can be taken as $`j!\,b^{1+Cj}`$ by convolution and the integration step, with $`C`$ larger than the field degree. For the fixed time scale of the band include the dyadic step in the field. A scalar majorant of form $`z'=M(1+z)^C`$ for sufficiently large $`M`$ with $`O(B_0+p)`$ bits bounds absolute coefficient sizes by $`2^{O((j+1)(1+B_0+p))}`$. Differentiating that finite polynomial calculation with respect to the three initial roots, or using the same majorant on complex unit perturbations, gives this latter bound also for the needed guard digits. Thus a polynomial number of **internal** bits suffices. Input positions, velocities and force parameters are first rounded with the linear number of bits above and used as the data of a nearby flow. Internal reciprocal roots can be recomputed from these rounded data without further oracle queries.

Store the band polynomials with the right value rounded and that rounding discrepancy interpolated linearly over the cell, giving matching positions at the joins. All dyadic step denominators have logarithm $`O(1+B_0+p)`$ by the scale bounds. Round the last endpoint before holding it constant. Interval extrema of distances follow by polynomial minimization of squared lengths to adequate precision on each rational cell, then square roots. Rational univariate sign isolation or bisection with a polynomial sign test suffices. This completes the proof. $`\square`$

The distinction between the two tasks is important. This theorem predicts from an initial velocity on its promised domain. Theorem BJ instead finds an initial velocity, with an endpoint condition at total collision. Neither requires charging a positive lower bound on the radius at the singular endpoint.
