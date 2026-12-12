# Final average velocities and pair energy

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AE · A clock for the entire motion](entire_clock.md)
* [AF · How many input digits are needed?](linear_precision.md)
* [AG · Following the smallest size reached so far](closest_record.md)

</details>

For nonnegative energy we give a uniform estimate at infinity. It permits a finite calculation of the eventual **average** velocity of each body. In a bound pair the individual instantaneous velocities can keep oscillating, even becoming singular at repeated binary collisions. Their averages have the same limit as that of the pair center.

The qualitative final motions are classical. See [Chazy](https://www.numdam.org/item/ASENS_1922_3_39__29_0/) and his [further analysis](https://www.numdam.org/item/JMPA_1929_9_8__353_0/). The order $`X(t)=tV_\infty+O(t^{2/3})`$ in the absence of superhyperbolic motion belongs to the Marchal–Saari theory, reviewed for instance in [On the existence of minimal expansive solutions](https://doi.org/10.1007/s00222-024-01289-7). Here the constants can be chosen **before following the orbit**, uniformly through close approaches, with no upper bound on velocities or final binding. We also estimate the binding energy error, prove a bit bound, and use a common representation on inputs that might collapse.

## A uniform estimate on every expanding arc

Take any instant with $`E\ge0`$ and $`D=\dot I/2\ge0`$ as origin, possibly a binary. The mass radius $`R=\sqrt I`$ at this origin is $`R_0>0`$. Use $`s`$ for elapsed physical time. Thus the future is complete. In centered mass coordinates write $`X`$ for the position and use the mass norm. For a pair $`i`$ (indexing by the opposite body) let $`h_i`$ denote its isolated inner energy as in (AA6), and

```math
                     b_i=(-h_i)_+ .
```

At that pair's own binary use the regular exterior formula. At a binary involving the exterior body put $`b_i=0`$, its continuous limit since the shared body's velocity diverges. A subscript $`i`$ on $`B_i`$ in this section denotes **binding**, distinct from the initial size parameter of Theorem AE, here denoted $`B_{\rm init}`$.

**Theorem AH.** There are constants $`C_V,C_B`$ depending only on the masses and $`G`$, given below, and limits $`V_\infty,B_i\ge0`$ (the nonnegativity refers to the scalars), with

```math
 \begin{split}
     \| X(s)-sV_\infty\|&\le3R_0+C_V s^{2/3},\\
     |b_i(s)-B_i|&\le C_B/R(s),\\
     \|V_\infty\|^2/2 &= E+\sum_i B_i.
 \end{split}
\tag{AH1}
```

At most one $`B_i`$ is positive. It is positive precisely for a permanently bound pair with strictly negative limiting inner energy and escaping exterior. The first two estimates hold at **every** $`s>0`$, including exact binary instants. In particular $`b_i(s)>C_B/R(s)`$ certifies the identity of the escaping body and a positive lower bound on the final binding.

On ordinary starting data with $`E\ge0`$ and complete future, put $`M=\min_{t\ge0}R(t)>0`$. The limits to absolute error $`2^{-n}`$ have bit cost polynomial in

```math
            n+B_{\rm init}+\log(2+1/M),                         \tag{AH2}
```

and require at most linearly many input places in this sum. No bound on $`1/M`$ need be given. For $`J\ne0`$ one may replace $`1/M`$ there by $`1/|J|`$. Thus even the **infinite-time** limits are polynomial time on rational input with $`E\ge0`$ and $`J\ne0`$.

For arbitrary $`E\ge0`$, the joint output

```math
             (M,t_*, M V_\infty, M^2 B_1,M^2 B_2,M^2 B_3)       \tag{AH3}
```

with the last four entries zero on a collapsing input has polynomial bit cost in $`n+B_{\rm init}`$ and linear input precision. These products encode the exact unscaled answers whenever $`M>0`$. The promise-free output includes every zero-spin case. The center velocity may be added to the relative velocity limits on noncollapsing inputs.

## An estimate on velocity differences that survives a singularity

Write $`\mu_i,\nu_i`$ for the inner and outer reduced masses, $`c_i=Gm_jm_k`$ for the corresponding potential coefficient and $`M_t=\sum m_i`$. A subscript $`+`$ on these positive coefficients will denote their maximum. Use

```math
 \begin{split}
   A&=\kappa^{1/3},\qquad d=(8\sqrt{\max(\mu_+,\nu_+)})^{-1},
             \qquad a=dA/2,\\
   C_0&=(2\sum c_i/a)^{1/2},\\
   C_1&=C_0+\frac{3\sqrt{\nu_+} G M_t}{2(6d A)^2},\qquad
   C_2=\max\{C_1,3C_0+(4/3)\sqrt{\mu_+}a\},\\
   C_V&=3C_2+2\sqrt{\mu_+}a .
 \end{split}
```

If a gap $`r=|x|`$ is at most $`dR`$, the corresponding outer vector has $`|y|\ge7d R`$ since $`R^2=\mu r^2+\nu |y|^2`$. The other two gaps are at least $`6dR`$. Such a pair is unique. From (AG4) and monotonicity,

```math
   R(s)^2\ge R_0^2+2D(0)s+2E s^2+\kappa s^2/R(s),
                \qquad R(s)\ge A s^{2/3}.                      \tag{AH4}
```

The identity behind the estimate is

```math
 \frac12\|s\dot X-X\|^2-s^2 U
           = I/2-s D+s^2 E
           = I(0)/2-\int_0^s z U(z)\,dz .                     \tag{AH5}
```

The middle expression is continuous at every binary, and differentiation gives the last equality using $`\dot D=2E+U`$. Thus whenever all gaps are at least $`a s^{2/3}`$,

```math
                    \|s\dot X-X\|\le R_0+C_0 s^{2/3}.          \tag{AH6}
```

No bound on the initial velocity enters here.

Suppose a particular gap is below $`2a s^{2/3}`$. By (AH4) the other two are at least $`6dA s^{2/3}`$. On this component

```math
       |\ddot y|\le \frac{G M_t}{(6d A)^2 s^{4/3}},
           \qquad \sqrt\nu\,|s\dot y-y|\le R_0+C_1s^{2/3}.    \tag{AH7}
```

Indeed at the left endpoint use (AH6), or the finite exterior limit at zero. Integrate $`(s\dot y-y)'=s\ddot y`$ from there. The step is valid through a binary of the close pair.

Modify $`X`$ only inside such components. In its Jacobi representation $`(\sqrt\mu\,x,\sqrt\nu\,y)`$ multiply $`x`$ by

```math
            \chi(z)=\max(0,\min(1,z-1)),\qquad
                           z=r/(a s^{2/3}).
```

Denote the resulting vector in the common mass space by $`\widetilde X`$. The modifications are disjoint. This vector is locally absolutely continuous for $`s>0`$, with the inner contribution zero near any binary. It differs from $`X`$ by at most $`2\sqrt{\mu_+}a s^{2/3}`$. In the transition band $`1\le z\le2`$,

```math
 s|\dot z|\le \frac{|s\dot x-x|}{a s^{2/3}}+\frac z3.
```

Here (AH6) applies. In $`s\dot{\widetilde X}-\widetilde X`$ the cutoff derivative therefore costs at most $`2(R_0+C_0s^{2/3})+(4/3)\sqrt{\mu_+}a s^{2/3}`$. The part with frozen cutoff costs at most (AH6). With (AH7) in the inner region we obtain, almost everywhere,

```math
     \left\|\frac{d}{ds}(\widetilde X/s)\right\|
                         \le 3 R_0/s^2+C_2 s^{-4/3}.
```

This integrable bound proves convergence at infinity. Integrating from the observation time to infinity and restoring the removed term gives exactly the first line of (AH1).

## Binding from one observation

Put

```math
 C_T=\frac{2G M_t\sqrt{2\mu_+ c_+ d}}{(6d)^3},\qquad
                    C_B=\frac{c_+}{d}+\frac{5 C_T}{2 A^{3/2}} .
```

At $`r\le dR`$ the differential force $`f`$ in (AA7) has $`|f|\le 2 G M_t r/(6d R)^3`$ by the derivative of the inverse-square vector field on the whole connecting segment. When $`h<0`$ one has $`\mu|\dot x|\le\sqrt{2\mu c_i/r}`$. Hence

```math
              |\dot b_i|\le C_T R^{-5/2}
                \quad (r\le dR,\ b_i>0).                       \tag{AH8}
```

The bound holds by integration across an inner binary. Outside this region $`b_i\le c_+/(dR)`$.

Fix any time $`s\ge0`$. On the remaining future the part above the **fixed** level $`L=c_+/(dR(s))`$ satisfies (AH8), by monotonicity of $`R`$. Thus $`(b_i-L)_+`$ has total variation at most

```math
 C_T\int_0^\infty\!\max\{R(s),A z^{2/3}\}^{-5/2}dz
                          =\frac{5 C_T}{2 A^{3/2}R(s)} .
```

Use (AH4) starting afresh at $`s`$. The positive part is absolutely continuous on compact intervals, since where it can be nonzero the pair has a regular exterior and $`h`$ is absolutely continuous. The part below the fixed level has oscillation at most $`L`$. This proves the Cauchy property and the second bound of (AH1). A positive limit forces this pair to stay bounded, with $`h\to-B_i`$, and all other gaps to grow. No second pair can have the property. The exterior velocity then converges by (AH7), and the energy equation gives $`\nu|\dot y(\infty)|^2/2=E+B_i>0`$. This also proves the energy formula in this case.

If all $`B_i=0`$, take any sequence tending to infinity on which (AH6) applies, if one exists. Then $`\dot X\to V_\infty`$ along that sequence and $`U\to0`$, giving the energy formula. Otherwise there is eventually a unique close pair with $`r<a s^{2/3}`$ throughout. It cannot change without passing a point with (AH6). The exterior velocity converges, the inner coordinate divided by $`s`$ tends to zero and $`h=E+U_{\rm out}-\nu|\dot y|^2/2`$ has a nonnegative limit. A strictly positive limit would give $`(r^2)''`$ bounded below by a positive constant by (AA10), contradicting $`r=O(s^{2/3})`$. Thus $`h\to0`$ and the same energy formula follows.

## Interpreting the limits

These tests separate the classical types at $`E\ge0`$.

* A positive $`B_i`$ gives a hyperbolically escaping body and a bound pair, possibly with further regularized collisions.
* For $`E>0`$ with every $`B_i=0`$, three distinct velocity limits give full hyperbolic escape. If two coincide, their gap is $`O(s^{2/3})`$ by (AH1), and the other gaps grow linearly. The coincident pair separates parabolically. Indeed the outer velocity approaches its limit with error $`O(1/s)`$, so $`h=O(1/s)`$. In $`(r^2)''=4h/\mu+2p/r+2x\cdot f`$ the inverse gap dominates, giving $`(r^2)''\gtrsim s^{-2/3}`$ and hence $`r\asymp s^{2/3}`$. The inner angular momentum has integrable derivative $`O(r^2/s^3)`$. Thus the inner radial speed is eventually positive and $`\sqrt r\,\dot r\to\sqrt{2p}`$ by the energy equation. The leading two-thirds power cannot be improved in general.
* For $`E=0`$ and zero binding, $`R\asymp s^{2/3}`$ by (AH1) and (AH4). The normalized configuration approaches a central shape. To verify this, take $`Y=X/R`$, $`v=D/\sqrt R`$, $`w=dY/d\tau`$, $`ds=R^{3/2}d\tau`$. The time $`\tau`$ tends to infinity. From (AD3), $`dv/d\tau=|w|^2/2`$, with the integral identity valid through binaries by the cubic chart. The function $`v`$ is bounded by its monotonicity and $`(R^{3/2})_s=3v/2`$ together with the size upper bound. Thus the oscillation of $`Y`$ on any late unit interval in $`\tau`$ tends to zero by Cauchy–Schwarz. No normalized gap can approach zero, since then $`|w|^2=2V-v^2`$ would be uniformly large on such an interval, contradicting the finite integral. Compactness and (AD3) now force every limit to have $`w=0`$ and central shape. The normalized Gram matrix converges because there are only finitely many central shapes up to isometry and its limit set is connected. In particular all three gaps grow on the two-thirds scale and all relative velocities tend to zero. An equilateral homothety gives the exact two-thirds power already at zero energy.

These are exact alternatives. In descriptions using real input names, strictly positive values can be detected by approximation. Equality of two asymptotic velocities or vanishing of a binding is an additional question.

## Calculating the limits

At $`E\ge0`$ start the estimate at the minimum time $`t_*`$ of AG, or at any certified later time. With $`R_0=M\le R(0)`$, a dyadic elapsed time greater than

```math
        \max\left\{6R(0)/\delta,\ (2 C_V/\delta)^3,\
                            (C_B/(A\delta))^{3/2}\right\}
```

makes each tail error less than $`\delta`$. One can use an **ordinary fixed query time** larger than this bound plus the upper bound in (AG5). Compute $`t_*`$ separately and divide the centered positions at the query by elapsed time from $`t_*`$. There is no need to start a new ordinary integration at the minimum itself. At this observation $`b_i`$ is computable with the same bit order. When a pair is very close use its exterior formula. For the other two pairs one may either allow the small bound $`c_i/r_i`$ as an error, choosing the horizon larger by a fixed factor, or use the ordinary expression when separated from every binary. Specifically, a hierarchy test at $`dR`$ with overlapping thresholds $`dR/2,dR`$ suffices. All pairs not selected have $`b_i\le 2c_+/(dR)`$. The exterior observation is regular and has the cubic clock modulus with the scale loss in AA. All divisions, products and the uncertainty in $`t_*`$ can be accommodated with $`O(n+B_{\rm init}+\log(2+1/M))`$ internal readout places by (AA2). Theorem AF now gives (AH2).

Finally a positive binding satisfies $`B_i\le C(2^{C B_{\rm init}}+1/M)`$. Indeed on the late bounded pair the uniform exterior speed estimate of (AG3) applies and the energy formula gives the bound. Hence $`\|V_\infty\|\le C(2^{C B_{\rm init}}+M^{-1/2})`$. Compute $`M`$ first to test with overlap against $`\delta_0=2^{-C'(n+B_{\rm init})}`$. When $`M\le\delta_0`$, zero is within tolerance for all the weighted terms of (AH3). When $`M\ge\delta_0/2`$, (AH2) gives the required precision and cost. This proves (AH3). $`\square`$
