# A clock for the entire motion

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)

</details>

The three positions and the physical time can be represented by one real analytic curve on the whole real line. Its parameter covers the entire Newtonian motion from arbitrary ordinary initial data, with binary collisions included. Every finite parameter value can be evaluated with polynomial bit work in the **length** of that value and the requested accuracy. In specifying this length, a long excursion at negative energy can cost a number of bits proportional to its physical duration. The conversion to physical time is part of the result.

[Sundman's construction](https://doi.org/10.1007/BF02422379) gives the classical precedent for global series and binary continuation with nonzero angular momentum. [Antoñana, Chartier, Makazaga and Murua](https://arxiv.org/pdf/2001.01221#page=3) give analytic time changes with uniform strip width for gravitational systems, taking the ends of the maximal ordinary interval to infinity. The requirements here include crossing binaries at **finite** parameter values, allowing zero angular momentum, and giving a bound on work that can be much smaller than the number of revolutions traversed. We use three positive masses and the Newtonian force throughout.

## The clocks

Use the units and input conventions of Theorem AA. Center the solution at the center of mass. Put $`R=\sqrt I`$, $`D=\dot I/2`$, take $`E`$ for energy, $`J`$ for angular momentum and $`U`$ for the positive potential. Form the following two scales, both with the scaling of squared speed,

```math
 P=(E^2+R^{-2})^{1/2},\qquad
 K=P+(D^2+|J|^2)/R^2.                                      \tag{AE1}
```

In this section $`K`$ is a scale, not the kinetic energy. From initial readings zero use

```math
 \begin{split}
 d\eta&=\sqrt K\,(K+U)\,dt,\\ d\sigma&=\left(\frac1{RK}+
             \left(\frac{P-E}{K}\right)^{3/2}\right)d\eta,\\ \xi&=\eta+\sinh\sigma .
 \end{split} \tag{AE2}
```

All three are dimensionless under Newtonian similarity. The term $`\eta`$ allows enough space to cross individual binaries analytically. The size of $`\sigma`$ pays for the number of large steps of Theorem AA. The choice $`\sinh`$ puts this latter contribution into the bit length of $`\xi`$. It will be important to bound that length in physical units.

**Theorem AE.** Let $`T_-,T_+`$ be the maximal past and future durations with analytic binary continuation. Either may be infinite. For every ordinary initial state the map

```math
        \xi\longmapsto\big(t(\xi),q_1(\xi),q_2(\xi),q_3(\xi)\big)  \tag{AE3}
```

has the following properties.

1. It is real analytic jointly in all initial data, including the masses and $`G`$, and in the real parameter. The physical clock is strictly increasing onto $`(-T_-,T_+)`$. Its only critical points are binaries, where its first nonconstant term is cubic. At a finite total-collision endpoint the limiting positions are the affine center there.
2. With masses and $`G`$ restricted to any fixed compact subinterval of $`(0,\infty)`$ there is a common effective $`a>0`$ for holomorphic continuation in $`\xi`$ to $`|\mathop{\mathrm{Im}}\nolimits\xi|<a`$. For instance one global series at zero uses $`z=\tanh(\pi\xi/(4a))`$ and converges throughout $`|z|<1`$. This says nothing about the efficiency of summing by consecutive terms at large real $`\xi`$.
3. Put

```math
 B_i=2+\left\lceil\log_2\left(2+\max_j(|q_j(0)|+|\dot q_j(0)|)
                            +1/\min_{j < k}r_{jk}(0)\right)\right\rceil .
```

For a requested parameter $`\xi_*`$, the bit work to return (AE3) to absolute error $`2^{-n}`$ is polynomial in

```math
                 n+B_i+\log(2+|\xi_*|).                      \tag{AE4}
```

This is unconditional on ordinary initial data. No lower bound on angular momentum, analysis of a collapse velocity, lower bound on distances during the motion or promise of survival in physical time is needed. One can also construct a compressed description for the whole parameter interval between zero and $`\xi_*`$.
4. Up to physical time $`H<T_+`$ the length satisfies

```math
 \begin{split}
   B_i+\log(2+\xi(H))&\asymp B_i+\sigma(H),\\ B+\Gamma&\lesssim B_i+\sigma(H)\lesssim (1+\Gamma) B ,
 \end{split} \tag{AE5}
```

where $`B,\Gamma`$ are from (AA1). Reverse time for the analogous past statement. Thus at nonnegative energy the length is controlled in both directions by just the logarithmic scale parameters. Even if there is a total collision at some finite time, every earlier time has this bound.

One may restore the affine center either before or after evaluating the curve. Ordinary initial state means no initial pair coincidence. At a total collision we supply the limiting position only. There is no prescribed outgoing path. Asking whether a particular finite physical time is in the range of the increasing component of (AE3) is a separate decision, as in Theorems N, O and Q.

## Real coverage

The scalar $`D`$ extends continuously across a binary. In mass Jacobi coordinates $`x,y`$ it equals $`\mu x\cdot\dot x+\nu y\cdot\dot y`$. In (AA9) the inner product in inner units is $`2u\cdot w`$. In particular (AE1) is positive analytic in that chart. The sole pole in $`d\eta/dt`$ is canceled by the factor $`|u|^2`$ in $`dt/ds`$. The resulting derivative in $`s`$ is strictly positive at the binary since $`U`$ contains a strictly positive coefficient divided by the vanishing gap. This proves the local assertion on the clock, including the cubic order by (AA9). Local sections between ordinary and binary charts can always be taken at positive gap. Analytic ODE dependence and the implicit function theorem then prove joint real analyticity on each compact regularized prefix, including when a nearby motion misses an exact hit.

On ordinary intervals the formulas imply

```math
 \frac{d\sigma}{dt}\ \ge\ \max\left\{\frac{\sqrt K}{R},\ (P-E)^{3/2}\right\},
 \qquad
 \left|\frac{d\log R}{dt}\right|\le \frac{\sqrt K}{R},
 \qquad \frac{\sqrt K}{R}\ge R^{-3/2}.
                                                               \tag{AE6}
```

Integrate through the isolated binary instants. In particular

```math
 |\log(R/R(0))|\le|\sigma|,\quad
 |t|\le \frac23 R(0)^{3/2}(e^{3|\sigma|/2}-1),\quad
 |t| E_-^{3/2}\le|\sigma| .
                                                               \tag{AE7}
```

Thus on the maximal real interval $`\sigma`$ diverges in absolute value at either end, whether time tends to infinity or the mass radius goes to zero. Here we use the finite-endpoint property of three bodies established in the continuation argument. Equivalently, a bounded $`\sigma`$ keeps $`R`$ bounded above and away from zero and time bounded, so the estimates (AA2) and the local steps give continued existence. The signs of $`\eta,\sigma,\xi`$ agree. This proves coverage, the first lower bound in (AE5) for $`\log(2+\xi)`$ relative to $`\sigma`$, and the lower bound on $`B_i+\sigma`$ relative to $`B+\Gamma`$.

## A common complex neighborhood

We give details since controlling the real rate of a clock is insufficient for this conclusion. At any real center put $`l=1/K_0`$, with subscript zero here denoting the local center. Use $`l,l^{3/2},l^{-1/2}`$ as length, physical time and speed units. In particular $`l\le R_0`$, $`l|E|\le1`$, $`|D_0|+|J|\le 2R_0/\sqrt l`$.

If all gaps are at least $`\epsilon l`$ with a small fixed $`\epsilon>0`$, then in these units all speeds in the center frame and all accelerations are bounded. Use the variations of position about the local positions, which suffices even if the latter are large in these units. On a fixed small complex polydisc, every squared gap stays near its real value in relative terms. All field components and their first derivatives are uniformly bounded. Also $`R/R_0`$ and $`lK`$ stay near 1. In fact the scaled dilation $`\sqrt l D/R_0`$ has bounded derivatives there by its position-velocity formula. Scalar products are continued bilinearly, using the constant $`|J|^2`$ from the real center.

Otherwise take the unique close pair $`x`$ and the outer Jacobi vector $`y`$. We have $`|y|\asymp R_0`$. To check the exterior speed, use the four-component expression consisting of the scalar product and the spatial cross product. Its norm on a pair of vectors is the product of their norms. Consequently

```math
 \nu |y|\,|\dot y|\le (D^2+|J|^2)^{1/2}+\mu |x|\,|\dot x| .        \tag{AE8}
```

The last product is $`O(\sqrt l)`$ by energy at $`|x|\le\epsilon l`$. Hence $`|\dot y|=O(1/\sqrt l)`$ and the inner energy satisfies $`|l h|=O(1)`$ by its exterior formula. At an exact binary the same estimates hold by continuity, with zero inner product contribution in (AE8). Use (AA9) in the chosen units with exterior position variations about the real center. The exterior squared gaps are separated, $`u,w,l h`$ are bounded, and the regular field again has a fixed complex neighborhood with uniform bounds. The formula for $`D`$ now uses $`2\mu\sqrt l\,u\cdot w`$ for the inner term. This gives the same control on $`R/R_0`$ and $`lK`$.

In both cases $`P/P_0`$ and $`(P-E)/(P_0-E)`$ remain near 1. For the second quotient with $`E\ge0`$ use $`P-E=R^{-2}/(P+E)`$ to see the relative estimate. In ordinary scaled time the derivative of $`\eta`$ is $`\sqrt{lK}(lK+lU)`$. In the binary chart its derivative in scaled regular time is

```math
       \sqrt{lK}\left((lK+lU_{\rm out})\,u\cdot u+Gm_i m_j\right) .
```

Both have positive lower bounds at their centers and bounded analytic extensions. Thus in either local parameter a fixed complex disk maps invertibly over a fixed disk in $`\eta`$. For example take the derivative within a quarter of its center value and use the contraction given by dividing the residual by that value. This argument and the neighborhood bounds use only effective compact-interval constants. A common local existence radius follows by bounding the field and its derivative on the indicated polydiscs.

On a sufficiently small such disk in $`\eta`$, the function $`b=d\sigma/d\eta`$ satisfies

```math
             0 < b_0\le 1+2^{3/2},\qquad |b/b_0-1|\le 1/20 .
```

For the relative claim, each summand in (AE2) has small relative change and their real center values are positive. Hence $`\sigma`$ stays within a small absolute distance of its real center. Since $`|\tanh\sigma_0|\le1`$, the addition formula gives small relative change also in $`\cosh\sigma`$. The derivative $`1+b\cosh\sigma`$ of $`\xi`$ therefore stays within a quarter of its center value on a uniform disk, and that value is at least one. The same inverse argument gives a common disk in $`\xi`$ around every real point. The analytic continuations agree on overlapping disks by their agreement on the real line. This proves the strip assertion.

The bounds also control the series coefficients. On these disks the change in physical time is $`O(l^{3/2})`$, and the changes of centered positions are $`O(l)`$. By (AE7) and $`|\sinh\sigma|\le|\xi|`$ on the real line, all components on a slightly smaller strip are bounded by

```math
                     2^{O(B_i)}(1+|\xi|)^{3/2}.
```

Use this smaller width for $`a`$. On $`|z|=1-1/(k+2)`$ the modulus of $`(4a/\pi)\mathop{\mathrm{arctanh}}\nolimits z`$ is $`O(1+\log(k+2))`$. Cauchy's estimate bounds each degree $`k`$ coefficient by $`2^{O(B_i)}(1+\log(k+2))^{3/2}`$. They are computable from local power series alone. For example expand Newton's equations and (AE2) at the ordinary initial state, inverting the nonzero initial derivative of $`\xi`$. One can adjoin a hyperbolic cosine and sine with the differentiated equations and use reciprocal and square-root series with positive leading arguments. The complex estimate is uniform even for solutions with many binaries.

## The length in physical units

For every step of Theorem AA with scales $`R_0,V,S`$ one has

```math
       K\asymp V^2,\qquad K\lesssim E_++U,\qquad
       \int_{\rm step}(1+U/K)\,dt\lesssim S .                  \tag{AE9}
```

To check the second inequality use the mass Cauchy bound $`D^2+|J|^2\le 2 R^2(E+U)`$, obtained by summing the scalar and cross products as in (AE8), and $`E_-\le U`$. In the ordinary comparable region this also gives the first estimate. In a hierarchy the upper estimate for $`K`$ follows from (AA8) and the angular momentum formula, since $`|x||\dot x|\lesssim R_0 V`$ and $`|E|\lesssim V^2`$. For the lower estimate it suffices to treat $`(-h(0))_+\gg E_++1/R_0`$. Either $`|E|`$ controls that term or $`|\dot y|`$ is at least a constant times $`V`$, by (AA8) and the exterior energy identity. In the latter case the small inner product of lengths $`|x||\dot x|=O(\sqrt{|x|}+|x| V)`$ can be absorbed in (AE8), by the small hierarchical threshold. This proves the first assertion. Finally $`\dot D=2E+U`$ and the endpoint bounds $`|D|\lesssim R_0V`$ give the third estimate, also on any partial step.

The first term in $`d\sigma/dt`$ contributes at most a constant per full or partial step by (AE9), and at least a positive constant per full step. The second term contributes at most

```math
           C(1+S E_-^{3/2})
```

on a full step since $`P-E\le 2E_-+1/R`$ and $`S\le R_0^{3/2}`$. For a final partial step one must check an apparent overshoot of $`S E_-^{3/2}`$. If $`R_0 E_-\lesssim1`$ there is no problem. Otherwise $`K\gtrsim E_-`$, $`U\ge E_-`$, and a very short subinterval can still contain a binary. Use (AE8) in the virial estimate only at the **inner** scale for this check, as follows. With $`R_0 E_-`$ large the system is necessarily hierarchical. The inner binding throughout satisfies $`-h\asymp V^2`$, because $`-h=E_-+\nu|\dot y|^2/2-U_{\rm out}`$ and (AA8) controls the change. Therefore $`|x|\lesssim V^{-2}`$ and $`|x||\dot x|\lesssim V^{-1}`$. On a subinterval of duration $`L`$,

```math
       \int \frac{\mu p}{|x|}\,dt
       = \left[\mu x\cdot\dot x\right]
                      -\int (2h+\mu x\cdot f)\,dt
       \ \lesssim V^{-1}+L V^2
```

by (AA7). Thus the second term costs at most $`C(1+L E_-^{3/2})`$ on this subinterval too. Summing over the $`O((1+\Gamma)B)`$ large steps proves the last bound in (AE5).

Finally $`d\eta/d\sigma\le RK`$. Throughout a prefix of length $`\sigma_*`$, (AE7) and (AA2) give $`RK\le 2^{O(B_i+\sigma_*)}`$, since $`|J|`$ is known initially. This proves the remaining upper bound for $`\log(2+\xi)`$.

## Computing the analytic parameter

Take $`\xi_*\ge0`$. On the desired prefix $`\sigma\le \mathop{\mathrm{arsinh}}\nolimits\xi_*`$, so (AE7) places the input to the work estimates of Theorem AA within

```math
                B+\Gamma\lesssim L,\qquad
                L=B_i+\log(2+\xi_*) .
```

Run the same scaled steps, accumulating $`\eta,\sigma`$ as two additional integrals. Stop by the increasing reading $`\xi`$ in place of the physical time. We check that the integrals do not reintroduce work proportional to the number of binary orbits.

In (AE9), the comparisons for $`K/V^2`$ and $`R/R_0`$ extend with slack to the fixed complex neighborhoods of the short analytic pieces. To see the requisite uniform bounds, use $`D/(R_0V)`$, $`J/(R_0V)`$ and $`E/V^2`$. In ordinary steps the scaled velocity components are bounded. In a binary step of length unit $`b`$ use the inner contribution $`2\mu\sqrt b\,u\cdot w/(R_0V)`$ and $`b\le R_0`$. As for (AE1), both $`P`$ and $`P-E`$ have bounded **relative** variation, even with small positive $`P-E`$. For partial phases of a jump use the bounded complex oscillator tube (AA12), shrinking its initial radius as needed. Every real point of the phase is covered by (AE9), and the uniform derivative estimates on the tube keep the inverses regular in a common neighborhood of each such real point. For this argument the scales and $`E,J`$ can be held fixed.

Ordinary short pieces have $`U=O(V^2)`$ because every active gap there is bounded below by a constant times $`1/V^2`$. In (AA9) or (AA11) the product $`U\,u\cdot u`$ is analytic and $`O(V^2)`$, using $`1/b\lesssim V^2`$ and canceling the active gap. Hence on each piece the two integrals have analytic bounds $`2^{O(L)}`$. In a jump, apply (AA13) to the **increment in one cycle** and to the partial increment, treated as analytic functions of the initial state. Sum a degree $`p`$ forward-difference polynomial through cycle $`j-1`$ by

```math
                     \sum_{i=0}^{j-1}{i\choose k}={j\choose k+1}.
```

The additional error factor $`N`$ costs $`O(L)`$ extra bits, since $`\log(2+N)=O(L)`$. The same holds for the magnitude of the increments. All scalar output operations here are algebraic in the normalized field and its positive roots, evaluable on the same short disks by Taylor series. For instance use $`P/P_0`$ and $`(P-E)/(P_0-E)`$ to keep the arguments of divided powers separated from zero. Small divisors used in forming these scales are bounded below by $`2^{-O(L)}`$. This proves polynomial work for the augmented descriptions, including all partial readings. Neither accumulator feeds back into the physical field.

For clarity about stopping, the cost bound applies through the first large step whose upper clock enclosure reaches the target. Every started step has true initial reading below the target, up to a possible immediate stop at the origin. Local bounds past the target follow from the scales at the step start, even when the last step takes very long physical time. Its $`\sigma`$ increment can be large. It suffices to evaluate $`\sinh\sigma`$ on $`|\sigma|\le C(1+\log(2+\xi_*))`$, using an overlapping comparison that certifies an overshoot outside this band. Taylor expansion of the exponential on the band takes polynomial work, with $`O(L)`$ additional precision. Thus extreme overshoots need never be written as expanded values of $`\xi`$.

Inversion at the requested reading uses bisection on integer cycles and local phases as for the physical clock. Each elementary normalized phase has $`\eta`$ derivative bounded below by $`2^{-O(L)}`$, using the cancellation at a binary and the lower step scales. This is also a lower bound for the $`\xi`$ derivative. All physical readouts have upper derivative bounds $`2^{O(L)}`$ in these phases. At the last possible deficit use the local extension margin as in Theorem AA. Hence $`O(n+L)`$ correct bits in the clock and readouts suffice, with an enlarged constant for the $`\sinh`$ calculation and for seams. This argument does not require testing equality at a binary or at a step boundary. The formulas with one integer and one real parameter per block give the compressed description, with $`\sinh`$ used only on its band. This completes the proof. $`\square`$

## Normalized readings

The numerical size of (AE3) depends on the units used. A useful convention is to apply (AE2) after changing time to $`\sqrt\kappa\,t`$ and replacing $`G`$ by $`G/\kappa`$, and to express both accumulated readings in turns by dividing each by $`2\pi`$ before applying the hyperbolic sine. The resulting clock is dimensionless also under changes in mass and time units. Explicitly, for the original physical variables take

```math
 \begin{split}
    P&=(E^2+\kappa^2/R^2)^{1/2},\qquad
    K=P+(D^2+|J|^2)/R^2,\\ d\eta&=\frac{\sqrt K(K+U)}{2\pi\kappa}\,dt,\qquad
    d\sigma=\left(\frac{\kappa}{RK}
           +\left(\frac{P-E}{K}\right)^{3/2}\right)d\eta,\qquad
    \xi=\eta+\sinh\sigma .
 \end{split} \tag{AE10}
```

The physical time reported to the user remains in the original units. The bounds in the theorem hold with altered constants because $`\kappa`$ and its inverse are bounded on the fixed parameter set and division by $`2\pi`$ only changes fixed positive factors in the derivative estimates. In particular the strip proof uses $`d\sigma/d\eta`$ unchanged in the new time units. The exponent $`3/2`$ in the auxiliary polynomial growth estimate for complex values can be replaced by $`3\pi`$ for this normalization. This is a rescaling of the parameter. It need not reduce the number of underlying integration steps.
