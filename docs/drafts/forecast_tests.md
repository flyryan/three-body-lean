# Examples of the prediction methods

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

These are reported calculations from the research project. The full set of numerical solvers is outside this repository.

<details>
<summary>Definitions and results used below</summary>

* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AE · A clock for the entire motion](entire_clock.md)
* [AG · Following the smallest size reached so far](closest_record.md)
* [AH · Final average velocities and pair energy](escape_observables.md)
* [AK · When a pair stays bound](bound_pair.md)
* [AL · Measuring work by the size of the system](intrinsic_length.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)

</details>

A solution operator should distinguish three questions. What are the bodies doing at a given time? How close does the system as a whole get to total collision? What does the motion become at large times? The tests here use interval arithmetic for all three. They implement particular certificates in Theorems AE, AG, AH, AK and AL. The asymptotic algorithms in AA and AL have additional steps for compressing many revolutions. The general all-pairs Taylor integrator used for the finite prefixes here can still exhaust a step or precision budget. A failed inclusion or exhausted budget gives no decision about the orbit.

## Reading a common analytic time

The all-pairs flow uses the compact state and a polynomial clock. In **src/analytic_clock.py** a second integration on its verified Taylor cells supplies (AE2), (AE10) or (AL1). In the notation of the implementation the three pair lengths are $`a^2\rho_i`$ with $`\rho_i=|u_i|^2`$, and $`h`$ is the positive momentum normalization. Thus

```math
  R=a^2 r,\quad r^2=\sum_i (m_jm_k/M_{\rm tot})\rho_i^2,\quad
  D=\frac a h\sum_i\sqrt{2c_*/\alpha_i}\ u_i\cdot V_i ,
```

where $`\alpha_i`$ is the inverse reduced mass. The original clock rate is $`C a^3 h\prod_i\rho_i`$. Use $`a^2 K`$ and $`a^2 L`$ in the new rates. In particular the apparent potential poles in the first rate cancel since

```math
 \frac{d\eta}{ds}=\frac{C h\sqrt{a^2 K}}{2\pi\kappa}
 \left[a^2 K\prod_i\rho_i+\sum_i Gm_jm_k\rho_j\rho_k\right] .
```

This display uses the normalized units. The second rate is obtained by the regular multipliers in (AE10) or (AL1). When $`P`$ is close to $`|E|`$, the smaller of $`P\pm E`$ can be obtained from their product. No division by a vanishing pair length is required.

For a Taylor cell use $`p(x)`$ for its vector of polynomial approximations, $`x\in[0,1]`$, and $`e`$ for a vector in its verified uniform remainder box. On a subpanel $`x=x_0+d z`$ the code forms an enclosure of the Taylor polynomial of the rate as a function of $`z`$ at zero for $`p(x_0+d z)+e`$. It translates the **full polynomial before truncation**. Through degree $`n-1`$ use Taylor coefficients at the left end. For the last coefficient take the degree-$`n`$ coefficient translated at every possible center on the subpanel by interval evaluation. This is Taylor's remainder theorem for each fixed $`e`$. At any particular $`z`$ the resulting interval contains the physical rate, since one can choose the actual error there. The choice may vary with $`z`$. Integrate the interval coefficients using the nonnegative weights $`z^{j+1}/(j+1)`$ and the signed cell and panel sizes. The same argument with the full polynomial product applies to a second readout of the original physical clock. Intersect it with the certified state clock. This retains cancellation when many digits of a physical time are common to the whole tail.

The interval series use Arb balls with dyadic input and outward conversion to the working grid. The implementation restores the precision and series cap. Use a single thread per process when changing these shared settings. Panels are subdivided until the requested increment bounds hold or a budget test fails. For either clock, bracket both ends of the inverse image by monotone comparisons, retaining uncertain comparisons. Range all cells between the resulting ends. Strict monotonicity suffices even where a physical clock derivative vanishes.

**verify_analytic_clock.py** includes these controls.

* For $`m=(1,2,5)`$, $`G=1`$, start with a unit equilateral triangle and velocities $`-4q_i`$. The center travels freely. The centered shape shrinks with side $`(1-6t)^{2/3}`$ up to $`T=1/6`$. At $`t_k=(1-2^{-3k})/6`$, $`k=1,\ldots,13`$, the calculation encloses each length $`2^{-2k}`$ and the exact normalized expressions

```math
 \eta=\frac{\sqrt{24}}{\pi}\,k\log2,\qquad
 \sigma=\eta(1/3+1/\sqrt{27}),\qquad
 \Sigma=\eta\sqrt{7/6}/3 .
```

The last formula is checked at the last test time. Inverting the parameter intervals recovers physical time. The finite chain correctly refuses the triple endpoint in this parameter. A different calculation below includes the endpoint.
* A circular equilateral orbit at the same masses tests the negative-energy rates and both time directions. A three-dimensional binary at $`t=1/4096`$ tests the original, normalized and intrinsic clocks at the contact itself and on both sides. The inverse position widths at contact are below $`1.3\,10^{-13}`$. The finite exterior velocity and the binding inferred from it remain available there.
* For the strongly interacting seven-encounter initial state, use 144 cells of width $`1/2`$ in the polynomial flow at degree 86 and 288 fractional bits. The running minimum of $`R`$ through time 12 is in $`(3.629303795145,3.629303795146)`$ with width below $`4\,10^{-14}`$. The original parameter at 12 takes 6383 integer bits, the normalized one lies between $`138142.0169024`$ and $`138142.0169025`$, and the intrinsic one lies between $`25.83890293110`$ and $`25.83890293111`$. All three inverse computations include 12 and return position widths below $`10^{-16}`$. These are measurements on a computed arc. The separate seven-encounter work guarantees have their own stated inputs.

## Enclosing the closest approach and its positions

For a sample with observed radius $`R`$ and dilation $`D`$, let $`R_b`$ bound the radius on the prefix and put $`A=\kappa+2\min(0,E)R_b`$. When $`A>0`$, $`D'\ge A/R`$ through the prefix and onward to the first turn if the sample is still incoming. On a monotone leg $`d(D^2)/dR=2R D'\ge2A`$ with continuous limiting values at contact. Consequently

```math
       R-D^2/(2A)\le M\le R,\qquad
       |t_*-t|\le |D|R/A
```

when the sample and minimum delimit a monotone leg. These bounds also hold for an initial minimum with $`D(0)>0`$ by integration from the initial time. The code uses the forward and backward parts of the time enclosure separately and the second bound of (AG5) with $`\kappa`$ replaced by $`A`$ on the descent. With possibly negative energy the guarantee is for the **first descent** under the indicated margin. For $`E\ge0`$ it is global.

Between the last sample and the turn let $`\Delta`$ bound their time difference. The identity $`\|\dot X\|^2=2\dot D-2E`$ bounds the integrated squared speed by $`2|D|+2E_-\Delta`$. At total collision use the incoming sign of $`D`$ at the limit. Cauchy-Schwarz now bounds the displacement on this entire piece by
$`\sqrt{(2|D|+2E_-\Delta)\Delta}`$. For body $`i`$ divide by $`\sqrt{m_i}`$, restore center motion and intersect with the radius bound about the center. At earlier queries include all possible preimages of the time in the computed prefix. These steps justify the stopped position output of **src/closest_triple.py**, including a zero-speed-of-the-clock binary.

For the finite record (AG1), on a resolved prefix retain both endpoints and all subcells that can have $`D=0`$. Use the numerator of $`D`$ above to exclude cells. A sample ending before the query gives an upper bound. Subdivide possible stationary cells until their lower bound is within tolerance of that upper bound or larger. If a previous sample already gives $`R\le\delta`$ so small that the weighted remainder is negligible, the solver may instead return the small enclosure, as follows.

Write $`m`$ for the actual positive record through the requested time. In the zero-record case the weighted output is zero by convention. Take $`b=m/(7\sqrt{\sum m_i m_j/M_{\rm tot}})`$, the sum over unordered pairs, rounding the denominator up as in the code. Then the diameter is at least $`7b`$. In a close episode with pair gap below $`b`$ the exterior separation $`Y`$ is at least $`6b`$. Let

```math
  K=E_++\sum_{i < j}Gm_i m_j/b,\qquad
  V^2=\max(2K/\min\nu_i,\ 4G M_{\rm tot}/b,\ \max_i|\dot y_i(0)|^2),
```

where $`y_i,\nu_i`$ are the possible exterior vectors and reduced masses. The exterior speed enters the episode at most $`V`$. While it exceeds $`V`$, $`|\ddot y|\le(36/25)G M_{\rm tot}/Y^2`$ and $`(Y^2)''/2\ge0.9V^2`$. Integrating the acceleration on any such excursion costs at most
$`(36/25)\pi G M_{\rm tot}/(6 b\sqrt{0.9}V)<V/2`$,
by comparison about a point minimizing $`Y^2`$ as in AA. Hence the speed is bounded by $`3V/2`$. With $`\mu_+,\nu_+`$ the largest respective reduced masses and $`c_*=\max Gm_i m_j`$, one obtains

```math
 m |\dot R|\le
 \max\left\{m\sqrt{2K},\ \sqrt{2\mu_+(Kb^2+c_* b)}+\tfrac32 m\sqrt{\nu_+}V\right\}.
```

Use energy where all gaps exceed $`b`$. Otherwise use the inner contribution $`\mu|x||\dot x|/R`$ and the exterior contribution. The bound increases with $`m`$. Replace it by $`\delta`$ throughout and integrate from the sample, starting with $`mR\le\delta^2`$. This bounds every weighted centered component even if the prefix after the sample is never numerically advanced.

**verify_closest_triple.py** uses the following cases.

* Set $`m=(1,2,5)`$, $`G=1`$, $`q=((0,0,0),(1,1,0),(1,0,1))`$, and initial velocities $`-4q`$. The exact equilateral motion reaches total collision. The test checks $`M,t_*`$ and the centered positions against an independent scalar Kepler solution, and the record at $`1/8`$ and $`1/4`$ on opposite sides of collision. Adding $`2^{-50}((0,0,0),(1,-1,2),(-1,-2,1))`$ gives a Kepler near miss with $`8.62464\,10^{-31}<M<8.62465\,10^{-31}`$, resolved to width below $`3.5\,10^{-44}`$. Its time interval has width below $`2.1\,10^{-61}`$.
* A spatial binary seed has outer position $`(3,0,4)`$ and velocity $`(4,1,-3)`$ at contact. Their dot product vanishes. The inner dilation is zero there as well, so the exact binary at $`1/4096`$ is also the all-system minimum. All nine position widths at this minimum are below $`5\,10^{-23}`$. No finite velocity of either colliding body is used there.
* For a zero-spin change of shape at the equilateral start, add the three momenta $`2^{-p}(-3,-2,-1)`$, $`2^{-p}(2,1,1)`$ and $`2^{-p}(1,1,0)`$. Divide each vector by its body's mass to obtain the velocity change. At $`p=55,76,112`$ the respective intervals for $`2^{p/\gamma_2}M`$ are all in $`(0.6298548,0.629858)`$ and strictly decreasing. At $`p=112`$ the scaled value exceeds $`0.629854858207`$ and is below $`0.629854858208`$. The small sample is consistent with the directional law (AM5). These numbers alone would not prove a power law.

For this last example the fastest component really is excited. The equilateral reference moves homothetically, with zero shape speed, and the initial variation has a nonzero horizontal projection since the rates of change of squared lengths differ. In physical centered coordinates projection onto the horizontal shape plane is rational here, being orthogonal projection for the mass inner product away from dilation and rotation of a rational placement. The normalized spherical Hessian on that plane divided by $`\kappa`$ is rational in rational tangent coordinates. Indeed each ambient pair Hessian divided by the unit-size potential uses the common squared gap and the rational projections on the original edge lines, with the radial normalization adding the identity. The two eigenvalues divided by $`\kappa`$ are irrational by (AD1) with $`W=17`$, $`M_{\rm tot}=8`$. Thus the rational variation, up to a common factor, is on neither eigenline. Along the reference the fast variation in angle and its angular velocity in $`\tau`$ have separate scalar-mode dynamics from (AD3), $`\delta z_\tau=\delta w`$ and $`\delta w_\tau=\lambda_2\,\delta z-v\,\delta w/2`$. Starting with zero angle and nonzero speed, the two entries have the same strict sign thereafter. On a sufficiently late section the growing projection is therefore nonzero and comparable to the norm of this two-vector. The remaining perturbation of the constant limiting generator has arbitrarily small integral there. The argument for (AM4) now proves a strictly positive finite limit of $`2^{p/\gamma_2}M`$.

## A close triple approach with 902 pair minima

Let $`G=1`$, $`m=(3,4,5)`$ and

```math
        q=((1,3,0),\ (-2,-1,0),\ (1,-1,0)).
```

The unique direct launch $`V`$ for collapse at time one has positive energy. Use zero center velocity. To specify a different exact launch $`V'`$ let $`x=q_2-q_1`$, $`y=q_3-q_1`$ and write $`W(i,j,k)`$ for the velocity with second and third momenta $`i x+j y,\ j x+k y`$ and first momentum the negative of their sum. Set

```math
 n=W(16,0,-25)+a W(0,1,-2),\qquad
 V'=V-\frac{2\langle V,n\rangle_m}{\langle n,n\rangle_m}n .
```

The exact value of $`a`$ in the reflection is the following rational number.

```text
-2710596935134420109851827166215793738856964009927613020068492637441306615813917583489815012232116106871321287423178874804374047278397548131/879801249135214115780835059453955790032479884127395517745198624475239042232888231270532188594451956259527216024518690000000000000000000000
```

These two tangent vectors have zero spin and zero mass inner product with $`q`$, by direct substitution. Reflection therefore preserves centered energy, spin and dilation exactly. The norm $`\|V'-V\|_m`$ lies between $`7.3112798\,10^{-24}`$ and $`7.3112799\,10^{-24}`$. The example concerns this exact reflection of the solution of the boundary problem. Rounding its entries independently can destroy the constraints.

For $`V'`$ the finite computation and escape certificate give

```math
 \begin{split}
 6.1311978\,10^{-20}& < M<6.1311979\,10^{-20},\\ 9.198652544\,10^{-27}&<1-t_*<9.198652545\,10^{-27}.
 \end{split}
```

All three mutual distances exceed $`1.89\,10^{-21}`$ for all future times. Bodies 1 and 3, the masses 3 and 5, form a permanent bound pair. Their distance has **exactly 902 strict local minima in the open interval $`(0,1)`$**. The worldlines for this input are ordinary at time one, when the original direct solution has reached total collision.

Here are the verification details from **verify_bound_pair.py**. The duration-one variational certificate is recomputed with 540 fractional bits, and each reflected velocity component is enclosed to width below $`10^{-50}`$. Use two meshes in the regularized flow with signed transport of errors. The first mesh has widths $`1/2`$, the second $`2/5`$. The two minimum time widths are below $`2.5\,10^{-37}`$ and the radius widths are below $`2.3\,10^{-28}`$ and $`8.5\,10^{-29}`$ respectively. At the first cell end beyond the minimum, subtract the moving center, reset time and multiply lengths by $`2^{64}`$ and times by $`2^{96}`$. This multiplies the lift scale $`a`$ by $`2^{32}`$, preserves the compact coordinates and divides energy by $`2^{64}`$. In this paragraph the lift scale is independent of the reflection coefficient.

| Mesh | Cells before restart | Further cells | Total regularized parameter |
|---|---:|---:|---:|
| $`1/2`$ | 201 | 123 | 162 |
| $`2/5`$ | 252 | 153 | 162 |

Enclose every pair gap on these full cells by subdivision. The lower bounds are $`5.8\,10^{-21}`$ in original units on the first portion and $`0.035`$ in restarted units on the second. For the first to third body distance, enclose the sign of the radial numerator or its derivative and the endpoint signs. Intervals with a strictly decreasing numerator can contain only maxima. Require a strict sign change for a counted increasing root and subdivide unresolved intervals. This gives one minimum before restart and twelve on the next portion. The first lies before the system minimum by the final-cell bisection.

At parameter 162 both meshes pass the all-future estimates of (AK1)–(AK9), with the same escaping body. In restarted units the binding is between $`14.7123`$ and $`14.7128`$, the distance of the bound pair is always in $`(0.037,1.03)`$ thereafter, and the other two distances exceed 30. The remaining elapsed time to the original time one is between $`718.78945`$ and $`718.78946`$ in restarted units. The unwrapped mean anomaly in turns, initialized strictly between zero and one at the proof point, is strictly increasing and ends in $`(889.85,889.90)`$. This gives 889 further minima with no endpoint ambiguity. Thus the count is $`1+12+889`$. Agreement of the two runs is a consistency check. Each count is justified by its own enclosures.

## Velocities at infinity

**src/final_velocities.py** implements (AH1) on expanding arcs. Scale the error of $`X(s)/s`$ by $`1/\sqrt{m_i}`$ for each body and add back center velocity. For $`B_i`$ intersect the instantaneous positive part with its upper bound from the gap when available. At a collision of another pair use this latter bound alone if the exterior formula is singular. Three separated drift boxes force all binding limits to zero.

There is an additional check for full escape. Suppose every pair at an ordinary observation has gap at least $`r_{ij}>0`$ and outward radial speed at least $`v_{ij}>0`$. Choose $`0<\theta<1`$ and set

```math
 J_i=\sum_{j\ne i}\frac{G m_j}{r_{ij}\theta v_{ij}}.
```

If $`J_i+J_j<(1-\theta)v_{ij}`$ for each pair, each final velocity lies within $`J_i`$ of the observed physical velocity. Indeed while the radial speeds stay above $`\theta v_{ij}`$, the integral of the acceleration norm of body $`i`$ is at most $`J_i`$. For the radial speeds use the second derivative of each gap, bounded below by minus the norm of the relative acceleration. The strict inequalities exclude a first failure. Consequently every gap grows at least linearly.

The tests in **verify_final_velocities.py** include the following cases.

* With $`m=(1,2,5)`$, $`G=1`$ and the same scalene positions as in the preceding example, use $`v=((1,3,1),(-3,-2,1),(2,-2,-2))`$. The calculation has positive energy and each spin component is separated from zero. At an elapsed time in $`(4.41,4.42)\,10^{11}`$ the general velocity widths are below $`0.0852`$. The outward test gives widths below $`1.97\,10^{-12}`$ inside those boxes and inside the corresponding checks at three earlier observations. Momentum and kinetic energy at infinity include their initial conserved values.
* On the expanding parabolic equilateral example at times above $`2.11\,10^{27}`$ the general component widths are below $`3.25\,10^{-7}`$ and include the exact common center velocity. Binding widths are below $`3.14\,10^{-17}`$ and include zero. The parabolic energy equality is supplied by the exact formula when interval evaluation alone straddles zero.
* At a spatial binary the estimator works with the exact collision as observation and also as the beginning of the expanding clock, while the ordinary outward test rejects the singular state. In a separate unit-mass hierarchy with third-body height $`10^4`$, the general bound contains the tidal binding enclosure of width below $`10^{-11}`$ near $`0.34`$.
