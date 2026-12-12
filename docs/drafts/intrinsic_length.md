# Measuring work by the size of the system

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AE · A clock for the entire motion](entire_clock.md)
* [AF · How many input digits are needed?](linear_precision.md)
* [AG · Following the smallest size reached so far](closest_record.md)
* [AI · Escape, bounded motion and repeated returns](final_motions.md)
* [AK · When a pair stays bound](bound_pair.md)

</details>

A tight pair can orbit millions of times during one long excursion of the third body. Counting time in units of the total negative energy can greatly overcharge such an excursion. We give a bound in physical time that uses just the running size of the three-body system. The only integral in the bound is

```math
       \mathcal T(H)=\int_0^H \frac{\sqrt\kappa}{R(t)^{3/2}}\,dt .
```

Here $`R=\sqrt I`$ and $`\kappa`$ is the mass constant of (AG4). This is the elapsed time in the size rescaling of (AD3), up to a constant. The result includes repeated excursions and actual binary collisions. In particular there is no term for the number of binary periods.

## Statement

Retain the units and variables $`P,K,\eta`$ of (AE10). Use a second scale $`L`$ and define the following analytic parameter, with all clocks initially zero.

```math
 \begin{split}
 L &= \frac{\kappa}{R}+\frac{P+E}{2}+\frac{D^2+|J|^2}{R^2},\\
 d\Sigma&=\frac{\kappa}{RK}\sqrt{L/K}\,d\eta
       =\frac1{2\pi}\frac{\sqrt L}{R}(1+U/K)\,dt,\\
 \zeta&=\eta+\sinh\Sigma .
 \end{split}
\tag{AL1}
```

The notation $`J`$ is for the conserved angular momentum, $`D=\dot I/2`$, $`E`$ is centered energy and $`U`$ is the positive potential. Both $`K`$ and $`L`$ scale like energy in the fixed mass metric. In a hierarchy $`K`$ allows a rapid binary while $`L`$ measures the much slower outer motion.

**Theorem AL.** For all positive masses, both directions of time, all ordinary starting configurations and every energy, (AL1) has the global analyticity, common complex strip, joint initial-data dependence and binary continuation properties of Theorem AE. At any finite $`\zeta_*`$ the time and three positions are computable to absolute error $`2^{-n}`$ in polynomial bit work and with linear input precision in $`n+B_i+\log(2+|\zeta_*|)`$. On every strict physical prefix $`[0,H]`$,

```math
 \boxed{\displaystyle
 B_i+\log(2+\zeta(H))\ \asymp\
 B_i+\log(2+H)+\mathcal T(H).}                                 \tag{AL2}
```

As in AA the constants are uniform on a fixed compact positive mass and gravity range. The physical position and extremum queries, and the compressed description of AA, have polynomial work and linear input precision in

```math
                 n+B_i+\log(2+H)+\mathcal T(H) .                \tag{AL3}
```

Include the encoding lengths of queries in work. The algorithm does not require $`\mathcal T`$ as input. This is a bound depending on the motion. A preassigned upper bound on this parameter gives an advance guarantee. It is not generally known from a cheap initial-data calculation.

One always has $`\mathcal T(H)\lesssim (1+\Gamma)B`$ by (AE5)–(AE6), with the definitions in AA. On a fixed negative-energy solution escaping either with positive or with zero limiting speed, (AL3) is $`O(n+\log(2+H))`$ with a constant depending on the solution. On a bounded solution away from total compression $`\mathcal T`$ grows linearly. The linear dependence on $`\mathcal T`$ for input precision cannot be reduced to a sublinear worst-case bound, by the rotating relative equilibrium perturbations in AA and AF.

## The two scales

We give the proof for positive elapsed times. Write $`E_\pm=\max(\pm E,0)`$. The elementary comparisons

```math
 L\asymp E_++1/R+(D^2+|J|^2)/R^2,\qquad K\asymp L+E_-             \tag{AL4}
```

follow immediately from (AE10). At a comparable configuration, meaning all gaps exceed a small fixed multiple of $`R`$, we have $`L\asymp E_++1/R`$ by energy. In a hierarchy with $`x`$ the short pair vector and $`y`$ its exterior Jacobi vector,

```math
                        L\asymp E_++1/R+|\dot y|^2 .            \tag{AL5}
```

Indeed $`|y|\asymp R`$. In the four components consisting of dilation and spin, the outer contribution has norm $`\nu|y|\,|\dot y|`$. The inner contribution has norm $`\mu|x|\,|\dot x|\lesssim\sqrt{|x|}+|x|\sqrt{E_++1/R}`$ by the inner energy. The triangle inequality in both directions gives (AL5), including the limit at an inner binary.

Use the construction of AA with one modification. In (AA6) take $`V^2=E_++1/R_0+|\dot y_0|^2`$ in the hierarchy and $`V^2=E_++1/R_0`$ in a comparable step. Retain $`S=R_0/V`$, $`a=S^{2/3}`$ and the same inner energy and tests. In particular (AA7)–(AA8) still hold. The outer speed estimate follows from its initial value and $`S/R_0^2\le V`$. The inner product estimate uses only $`h\le E_++U_{\rm out}`$. Its integral against the force bound is $`O(\delta/R_0)`$ on a step of length at most $`\delta S`$. Thus the small-displacement argument in AA still applies. Throughout each step

```math
           R\asymp R_0,\qquad L\asymp V^2,\qquad K\asymp V^2+E_- .
                                                               \tag{AL6}
```

For the lower estimate when the outer speed dominates, its change is at most $`C\delta/(R_0V)`$, a small fraction of $`V`$. The comparable case follows directly by keeping the gaps comparable.

The ordinary and binary steps of AA work on these scales. In the moderate case $`b=(1/a+h(0)_+)^{-1}`$ and $`|bh|`$ is bounded by (AA8) and the case test. For the strongly bound case the important inequalities in (AA11) are

```math
         R_0V^2\ge1,\quad b\le a,\quad (b/R_0)^2\le b^{3/2}/S ,
                   \qquad b=1/|h(0)| .
```

All three hold. In particular the period map remains within $`O(b^{3/2}/S)`$ of the identity on the uniform complex domain even if $`V^2`$ is very much smaller than $`|h(0)|`$. This checks the long-block argument without assuming that the inner and outer speeds are comparable.

Integrate $`\dot D=2E+U`$, using $`|D|\lesssim R_0 V`$ at both ends. On each such step, even if cut short,

```math
            \int U\,dt\lesssim (V^2+E_-) S,\qquad
                   \int(1+U/K)\,dt\lesssim S .
```

By (AL6) the increments of both $`\Sigma`$ and $`\int\sqrt L/R\,dt`$ are bounded above by constants and bounded below by positive constants on full steps. A single cut step costs at most another constant. Consequently

```math
      1+\#\{\text{large steps}\}\ \asymp\ 1+\Sigma(H)
                  \ \asymp\ 1+\int_0^H\frac{\sqrt L}{R}\,dt .   \tag{AL7}
```

The count uses the construction with the overlapping thresholds and bounded final extension of AA. There is no loss from a very short final interval containing a binary.

## Fast entrance and exit

The integrand in (AL7) can exceed the size-rescaled rate by an arbitrarily large factor. We show that at nonpositive energy this excess is confined to a rapid entrance or departure. We also need a local version at either sign of energy to eliminate the minimum radius from the bound.

Fix a constant $`C_0>0`$. Suppose at some instant $`E_+ R_0\le C_0`$ and $`L_0 R_0`$ exceeds a sufficiently large constant depending on $`C_0`$. Then the configuration is hierarchical and $`u=|\dot y_0|`$ satisfies $`u^2 R_0\gg 1+C_0`$ by (AL5). In any time direction in which

```math
                   y_0\cdot\dot y_0\ge-|y_0|u/4
```

with the velocity taken in that direction, the entire subsequent ray satisfies

```math
 |y|\asymp R_0+us,\qquad |\dot y-\dot y_0|\le u/4,\qquad
   |x|\lesssim u^{-2},\qquad L\asymp u^2 .                     \tag{AL8}
```

Here $`s`$ denotes elapsed time on the ray. Indeed the free line has norm at least $`\sqrt{3/8}(|y_0|+us)`$. Assume the actual outer vector stays within a tenth of $`|y_0|+us`$ of that line, the velocity within $`u/4`$, and the inner gap below a small fixed fraction of $`|y|`$. Under those conditions $`U_{\rm out}\lesssim1/R_0`$ and $`h=E+U_{\rm out}-\nu|\dot y|^2/2\le-c u^2`$. Hence $`|x|\lesssim u^{-2}`$, improving the gap condition. This estimate holds at the initial instant by the same energy formula. The exterior acceleration has integral at most $`C/(uR_0)`$, which improves both other conditions by increasing the threshold. This proves (AL8) by continuation, including any intervening binaries.

For **all energies** this gives

```math
 \log\left(2+1/\min_{[0,H]}R\right)\lesssim B_i+\mathcal T(H).   \tag{AL9}
```

Choose $`R_*=2^{-C B_i}`$ with $`C`$ sufficiently large. It is below $`R(0)`$ and $`E_+R_*\le1`$ by the ordinary input bounds. At a point with $`R\le R_*`$ and $`D\le0`$, suppose $`LR`$ exceeds the threshold for $`C_0=1`$. Since $`|x|\lesssim u^{-2}`$, the inner contribution to $`D`$ has norm $`O(1/u)`$. Thus $`y\cdot\dot y\le C'/u`$ and the **backward** direction satisfies the hypothesis of (AL8). At the original starting time the corresponding outer speed must have been at least $`3u/4`$. But $`u\gtrsim1/\sqrt{R_*}`$ exceeds the initial speed bound by the choice of $`C`$. This is impossible. Therefore $`LR`$ is bounded wherever $`D\le0`$ below that radius. Integrating $`|\dot R|/R=|D|/R^2\le C' R^{-3/2}`$ on just the decreasing parts below $`R_*`$ proves (AL9).

For $`E\le0`$, every point of the high set $`LR>A`$, with a suitable fixed $`A`$, satisfies (AL8) in at least one direction. The points with $`y\cdot\dot y\ge0`$ are covered by departing rays. Their contribution to the integral in (AL7) is bounded by

```math
        C\log(1+H u/R_0)\lesssim B_i+\log(2+H)+\mathcal T(H).
```

To see this without an assumption on the number of components, use a sequence of such points approaching their infimum time. The ray estimate holds on the whole remaining interval from each point. The bound on $`u/R_0`$ is uniform on this prefix by (AA2) and (AL9). The other high points are covered by the same argument backwards from their supremum. On the rest of the interval $`\sqrt L/R\lesssim R^{-3/2}`$. For $`E>0`$ use (AL4) to compare $`\sqrt L/R`$ directly to $`\sqrt K/R`$. By the nonnegative-energy estimates (AE5)–(AE6) its integral is $`O(B)`$, which suffices by (AL9).

In the other direction $`2\pi\,d\Sigma/dt`$ dominates both $`\sqrt\kappa/R^{3/2}`$ and $`|\dot R|/R`$. Thus $`R(0)e^{-2\pi\Sigma}\le R\le R(0)e^{2\pi\Sigma}`$ and

```math
                 t\le \frac{2R(0)^{3/2}}{3\sqrt\kappa}
                                      (e^{3\pi\Sigma}-1) .
```

In particular $`\Sigma`$ tends to infinity at the end of the future, including a finite total collision. The quotient

```math
                  d\eta/d\Sigma=RK^{3/2}/(\kappa\sqrt L)
```

is bounded above by $`2^{O(B_i+\Sigma)}`$ by (AA2), (AL4) and these estimates. Integration proves $`B_i+\log(2+\zeta)\asymp B_i+\Sigma`$. This completes (AL2). The argument with decreasing radius also shows that a finite total collision has infinite $`\mathcal T`$.

## Analyticity and precision

In the proof of the strip in AE we may retain exactly the local length $`1/K_0`$ and the $`\eta`$ disk. To control $`L`$ in a possibly much smaller energy scale, differentiate the dilation on this disk:

```math
        \frac{dD}{d\eta}=\frac{2\pi\kappa(2E+U)}{\sqrt K(K+U)} .
```

At a binary multiply numerator and denominator by its gap. The neighborhood estimates of AE give a uniform bound $`C/\sqrt{K_0}`$ for this derivative there and at an ordinary point. As $`R_0\sqrt{K_0L_0}\ge\kappa`$, the change of $`D/(R_0\sqrt{L_0})`$ is uniformly small on a sufficiently small fixed disk. Spin is constant. The factor $`P+E`$ has small relative change, using $`P+E=\kappa^2/(R^2(P-E))`$ for negative energy. It follows that $`L/L_0`$ is near one. Now $`d\Sigma/d\eta`$ is positive, bounded above and has uniformly small relative change. The same inverse-disk argument for $`\eta+\sinh\Sigma`$ as in AE applies. All analytic statements including joint dependence and the cubic at a binary follow. The disk series using the hyperbolic tangent also applies, with the growth exponent from (AE10).

For evaluation, (AL6) replaces (AE9) in the analysis of the added integrals. On normalized ordinary pieces and on the bounded complex neighborhoods of the phase blocks, $`D/(R_0V)`$ is bounded with bounded derivatives. This follows from the scaled exterior variables and the inner product term $`2\mu\sqrt b\,u\cdot w/(R_0V)`$ in a lifted chart. In ordinary inner steps use $`r\lesssim R_0`$ and the scaled speed $`O(1/\sqrt b)`$, which is $`O(V)`$ if $`b^{-1}=1/a+h_+`$ by (AL5). Hold $`E,J`$ and the input constants fixed in these neighborhood arguments. Thus $`L/V^2`$ and $`K/(V^2+E_-)`$ stay separated from zero on fixed smaller neighborhoods. The calculation of the increments by (AA13) with summation works without change. For the analytic readout, a cap on $`B_i+\log(2+|\zeta_*|)`$ bounds the scale and block estimates by (AL2), (AL7) and (AL9). A last full step has bounded $`\Sigma`$ increment. At a binary the $`\eta`$ derivative is strictly positive in its regular chart. These give the same polynomial cost for inversion and physical readout as in AE.

For the linear input precision, the positive-energy scales here and in AA are comparable. For $`E\le0`$ there is no long series of moderate positive inner-energy pieces within a step, since $`h_+a\lesssim1`$. Consecutive $`V`$ scales are comparable by (AL6). The comparison of consecutive $`b`$ values in AF uses only (AA8) and the transition tests with $`a`$. In a change between the comparable and hierarchical cases all gaps are comparable to $`R`$, so $`E_-R`$ is bounded and $`V^2\asymp 1/R`$. Thus the normalized conversion argument in AF applies, including lift-to-lift transfers at very large $`|h|`$. The new clocks are accumulated outputs, with derivative losses of at most $`2^{O(B)}`$ per increment before the hyperbolic sine. Use the same bounded band for that operation as in AE. Hence (AF2) proves (AL3), with no charge for the number of periods inside a block. $`\square`$

## The cost of returns at negative energy

For clarity take fixed $`E<0`$ and $`J\ne0`$. On a given solution choose a large threshold in (AI1) for the outer distance $`\rho`$ of the unique distant body, with the pair selection unambiguous throughout the high region. Let $`L_j`$ be the durations of the maximal high intervals cut to $`[0,H]`$, and $`T_c`$ the total duration of the rest. Then, with constants now allowed to depend on the fixed starting data,

```math
 \log(2+H)+\mathcal T(H)\ \asymp\
          \log(2+H)+T_c+\sum_j\log(1+L_j).                    \tag{AL10}
```

The logarithmic charge concerns an entire excursion, however many revolutions the pair makes during it.

Indeed off the high region $`R`$ is bounded above and below, the lower bound following from the spin estimate in AA. In that region $`R\asymp\rho`$. On each dyadic height band $`d\le\rho\le2d`$, (AI1) gives at most two pieces, each of duration $`O(d^{3/2})`$ by the strict concavity estimate there. Thus each band costs $`O(1)`$ in $`\mathcal T`$. The outer speed at entry is bounded, and on a high excursion the acceleration and radial speed obey (AI1). In particular the height reached in duration $`L_j`$ is $`O(1+L_j)`$ for an excursion starting at the threshold, since the positive radial speed decreases. A partial interval at the initial endpoint can start at the given initial height. This gives the upper estimate for intervals of length at least one. Shorter intervals cost $`O(L_j)`$.

For the reverse inequality on a returning interval, $`\dot\rho`$ vanishes at the maximum and $`|\dot\rho|\le\sqrt{2C/\rho}`$ by (AI1) integrated on either side. The integral of $`\rho^{-3/2}`$ on the ascent is therefore at least a constant times the logarithm of the ratio of greatest to initial height. The sum of the band duration bounds is $`O(\rho_{\max}^{3/2})`$. Bounded-height intervals have a positive cost per unit time. These estimates give the lower bound by $`\log(1+L_j)`$ for every complete excursion from and back to the threshold. At most two cut intervals remain, absorbed in $`\log(2+H)`$. This proves (AL10), allowing arbitrarily many returns.

For any fixed $`E<0`$ solution with an escaping exterior, the same band argument applies on the final high leg, without a spin assumption. This gives the claimed logarithmic dependence on the horizon after a fixed prefix. In particular if an initial condition is known to belong to the open region (AK2), the large-step count grows at most logarithmically. Approaching its boundary can increase the constants. The estimate is consistent with strong sensitivity on solutions spending long times in the bounded part.

## Quantitative check from the initial state

Suppose (AK2) holds at time zero with $`E<0`$. Use the notation of AK for $`Y_0,\nu,\mu,c,d,V,\lambda`$, and put

```math
 \begin{split}
 r_0&=\sqrt\nu\,Y_0,\quad A=\sqrt{2\mu c d},\quad
 F=(\sqrt\nu V+A/r_0)^2,\\
 K_+&=|E|+\kappa/r_0+F,\qquad L_+=3\kappa/(2r_0)+F,\\
 a&=\max(0,\nu Y_0 V+A-D(0)),\qquad b=\nu V^2+2|E| .
 \end{split}
```

Then $`K\le K_+`$ and $`L\le L_+`$ by the same four-component product inequality as in (AL5). We have $`R\ge\sqrt\nu(Y_0+\lambda t)`$, $`K\ge |E|`$, and $`\int_0^t U\le a+bt`$ by the dilation identity. Thus

```math
 \begin{split}
 \frac{|E|^{3/2}H}{2\pi\kappa}\le\eta(H)
    &\le\frac{\sqrt{K_+}}{2\pi\kappa}[(K_++b)H+a],\\
 \Sigma(H)&\le\frac{\sqrt{L_+}}{2\pi\sqrt\nu}
  \left[\left(1+\frac b{|E|}\right)
        \frac{\log(1+\lambda H/Y_0)}{\lambda}
            +\frac a{|E|Y_0}\right].
 \end{split}                                                    \tag{AL11}
```

Use integration by parts against the decreasing weight $`1/(Y_0+\lambda t)`$ in the second inequality. In comparison (AE10) has $`\sigma(H)\ge(2|E|)^{3/2}H/(2\pi\kappa)`$.

For the spatial input $`D=24`$, $`H=2^{44}`$ of AK, the rational bounds (`intrinsic_cost.py`) place the integer part of $`\zeta`$ between 36 and 39 bits in length. The integer part of $`\xi`$ from (AE10) requires at least $`179\,416\,453\,155`$ bits if expanded. At $`D=141`$, $`H=2^{300}`$ the corresponding new bounds are 292 and 295 bits. These are length estimates from initial data alone. They do not require writing either clock in full. The verification (`verify_kepler_tail.py`) computes the positions by the independent comparison in AK. The clock lengths measure the parameters in two global analytic representations. They are distinct from operation counts for a specific implementation.
