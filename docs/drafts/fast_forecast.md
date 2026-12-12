# Predicting positions through close encounters

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [O · Evaluating at a possible final instant](endpoint_evaluation.md)

</details>

A prediction may be much cheaper than a list of the intervening events. In particular the number of revolutions of a close pair can be exponentially larger than the cost of predicting where all three bodies will be. We give a bound in ordinary physical time. The input to the algorithm consists of positions, velocities, masses, the gravitational constant and the requested times and accuracy. It needs no future encounter data.

## Statement and consequences

Use Euclidean three-space or a fixed plane. Take masses and $`G`$ in any fixed compact subinterval of $`(0,\infty)`$. Constants throughout are effective and uniform on this interval. Write $`I`$ for the centered moment of inertia, $`R=\sqrt I`$, $`E`$ for the centered energy, $`J`$ for the angular momentum about the center of mass and $`E_\pm=\max(\pm E,0)`$. Initial data are ordinary. Use analytic binary continuation and restrict to a compact interval $`[0,H]`$ strictly before a total collision. The same statements apply in reverse time. Put

```math
 \begin{split}
 \Gamma&=H E_-^{3/2},\\
 B&=2+\left\lceil\log_2\left(2+H+\max_i(|q_i(0)|+|\dot q_i(0)|)
       +1/\min_{i<j}r_{ij}(0)+1/\min_{0\le t\le H}R(t)\right)\right\rceil .
 \end{split}                                                    \tag{AA1}
```

The last term measures proximity to a **simultaneous** collision. There is no inverse minimum pair distance along the motion. Arbitrarily many binary collisions, including an exact hit at the observation time, are allowed.

**Theorem AA.** With standard dyadic approximation oracles on the inputs, each of the following tasks takes polynomial bit work in

```math
                 n+B+\Gamma
```

and the encoding length of the rational time queries. At most $`O(n+(1+\Gamma) B^3)`$ places after the binary point need be queried in any initial real datum.

* Return all three positions at a specified time to absolute error $`2^{-n}`$.
* Find the minimum and maximum distance of any selected pair on a closed time window, including a singleton, to that error.
* Construct a finite description of the entire continuous run to that accuracy. The description uses polynomial pieces with one bounded integer index and one real parameter on each piece. It supports the first two queries without a fresh integration. The accuracy concerns the time and position values and evaluation at prescribed physical times. No velocity is assigned at a binary.

The parameters in (AA1) can be bounds for the analysis alone. On the promised domain the computation can be made self-terminating without supplying them. In the important case $`J\ne0`$, one may replace $`1/\min R(t)`$ by $`1/|J|`$ in (AA1) up to a constant multiplier on $`B`$. This gives a starting-data bound independent of any trajectory calculation.

For **nonnegative energy and nonzero angular momentum**, the dependence on the time horizon is therefore polynomial in its *bit length*. In particular, on rational input satisfying these two conditions the position and window-value problems are polynomial time in ordinary input length and $`n`$. Nonzero rational angular momentum has inverse of at most exponential size in that length. One need not decide the sign of the energy to run the algorithm.

For **negative energy** the extra parameter $`\Gamma`$ counts elapsed time in energy units. A linear number of input digits in this parameter can actually be necessary, even for fixed positive masses, fixed negative energy, fixed nonzero spin, fixed output tolerance and orbits uniformly separated from every collision. This last assertion concerns real names. It makes no hardness claim for a succinct formula for the starting data.

The estimates do not decide whether total collision will occur. At a finite triple endpoint the last term of (AA1) diverges. The discontinuity in Theorem O precludes a uniform ordinary evaluation rule there with only the promise that the endpoint has not been passed.

The time convention matters in comparing with [Vasiliev and Pavlov](https://arxiv.org/pdf/1704.08762#page=4), who use the length of the time input and a reduction through the restricted Sitnikov system with a massless body. We use an instability of the full positive-mass system for the lower bound. For the upper bound the relevant ideas include [regularization of Kepler motion](https://doi.org/10.1007/s10569-019-9887-3), [stroboscopic averaging and multirevolution methods](https://beta.sanzserna.org/wp-content/uploads/2011/01/285_APNUM2512.pdf) and [polynomial-time integration of bounded polynomial differential equations](https://arxiv.org/abs/1202.4407). We prove the required estimates, including the discrete interpolation error. No assumption of an exactly periodic binary is made.

## Size bounds and the number of large steps

In the proof, comparison constants in $`\lesssim,\asymp`$ depend only on the fixed parameter bounds. Write $`U`$ for the positive Newtonian potential. We use

```math
  I''=4E+2U,\qquad U\ge\kappa/R
```

with a uniform $`\kappa>0`$. At binary times $`I'`$ is continuous and locally absolutely continuous, and the singularity of $`U`$ is integrable. These statements follow at once from the analytic binary chart with a cubic physical clock.

First, throughout the interval,

```math
 |E|+R+1/R+|I'| \ \le\ 2^{O(B)}.                              \tag{AA2}
```

For a quick proof the diameter and $`R`$ are comparable. Use a fixed gap threshold $`\ell=c2^{-B}`$ so small that at most one pair can be closer than $`\ell`$ and, if so, the other distances exceed $`5\ell`$. Where all gaps exceed $`\ell`$, all speeds are at most $`2^{O(B)}`$ by energy. During each closer passage, use Jacobi variables $`x`$ for that pair and $`y`$ from its center to the third body. The initial or entrance speed $`|\dot y|`$ is bounded as above and $`|\ddot y|\lesssim\ell^{-2}`$. This bounds $`|\dot y|`$ even across collisions. The inner contribution to $`|I'|`$ is bounded by a constant times $`|x|\,|\dot x|\lesssim\sqrt{|x|}+|x|\sqrt{E_++1/\ell}`$. The corresponding bounds on the radial speed $`|R'|`$ follow using $`|y|\lesssim R`$ and $`R\gtrsim\ell`$. Integration gives (AA2). The bound on the outer speed also holds at the start of any step choosing a pair within a factor two of the shortest gap, by taking a smaller threshold in this argument.

Here is a direct justification of the spin version. Let $`B_0`$ be (AA1) with $`1/|J|`$ replacing $`1/\min R`$. Up to a first touch of diameter $`6b`$ with $`b`$ very small, any episode with inner gap below $`b`$ has $`|y|\ge5b`$ and $`|\ddot y|\le C/|y|^2`$. The exterior speed at entry is at most $`C(2^{C B_0}+b^{-1/2})`$ by energy or the initial data. It stays bounded by a constant times this quantity. Indeed take a larger bound $`V`$ of this form. On a speed excursion above $`V`$,

```math
 (|y|^2)''\ge V^2 .
```

On any closed portion of the excursion $`|y|^2\ge25b^2+V^2(t-t_m)^2/2`$ with $`t_m`$ a point of minimum. Integrating the acceleration costs at most $`C'/(bV)<V/2`$ by the choice of $`V`$. Thus the speed cannot reach $`2V`$. At a first touch, angular momentum is bounded by $`C(b2^{C B_0}+\sqrt b)`$, using the two Jacobi angular momenta in a close episode or the energy bound otherwise. Choosing $`b=2^{-C' B_0}`$ with sufficiently large $`C'`$ contradicts the lower bound on $`|J|`$ and puts the initial diameter above $`6b`$. This proves the claimed replacement and excludes any finite total collision. The argument is quantitative even when the original diameter and the shortest gap have vastly different orders.

We shall construct steps with a scale $`V>0`$ satisfying $`V^2\ge1/R_0`$ up to constants, where $`R_0`$ is the radius at the start of a step. The time scale is $`S=R_0/V`$. Each full step satisfies

```math
 \begin{gathered}
     cS\le\Delta t\le CS,\qquad R\asymp R_0,\qquad
     |I'|\lesssim R_0 V,\\
     I''+4E_- =4E_++2U\ \gtrsim V^2
                    \quad\text{almost everywhere}.
 \end{gathered}
\tag{AA3}
```

These conditions suffice for at most $`O((1+\Gamma)B)`$ full steps. We prove this before constructing the steps.

First,

```math
                \int_0^H |I'|/I\,dt=O((1+\Gamma)B).              \tag{AA4}
```

For $`E\ge0`$ convexity gives two monotone pieces. Otherwise use $`u=E_-^{3/2}t`$ and $`K=E_-^2 I`$. Then $`K''\ge -4+2\kappa/\sqrt K`$ in $`u`$. Work on any unit interval or part thereof. If $`K`$ is monotone the assertion follows from (AA2) applied to a ratio of values. If $`K'`$ vanishes at $`u_0`$, then $`K'\le4`$ to its left and $`K'\ge-4`$ to its right. The variation of $`\log\max(K,k)`$ for a fixed $`k>0`$ is at most twice the oscillation of this function plus $`16/k`$ by integrating the bounded sign of its derivative on each side. Take $`k`$ sufficiently small that $`K''\ge1`$ on $`K<2k`$. On each component of $`K<2k`$ the motion has at most two monotone pieces. A complete component reaching $`k`$ exits with derivative at least $`\sqrt{2k}`$ by integrating $`K''\ge1`$ on the ascending piece. Before another entrance this speed must be lost, taking at least $`\sqrt{2k}/4`$ time. Thus only boundedly many components, including any cut at the ends, contribute below $`k`$. Each contributes $`O(B)`$ by (AA2) since the scale cancels in the ratio. This proves (AA4).

Set $`D=I'`$, $`W=I^{1/4}+|D|`$ and

```math
      Z=\operatorname{sgn}(D)\log(1+|D|/I^{1/4}).
```

At zero use continuous value zero. Differentiation gives

```math
 Z'=I''/W-D^2/(4I W).
```

Consequently

```math
         \int_0^H (I''+4E_-)/W\,dt=O((1+\Gamma)B).               \tag{AA5}
```

Indeed $`|Z|=O(B)`$ and the second term costs at most a quarter of (AA4). Where $`4E_-\le\kappa/R`$, absorb $`4E_-/W`$ into half the left integrand. Else $`4E_-/W\lesssim E_-^{3/2}`$. This proves (AA5). Each step in (AA3) consumes at least a constant of this integral, since $`W\lesssim R_0 V`$. Only the last step may be incomplete.

## Choosing a step

Use a pair within a factor two of the closest. Let $`x=q_j-q_i`$, $`r=|x|`$, with exterior vector $`y`$ as above. Write $`\mu`$ and $`\nu`$ for the reduced masses and $`p=G(m_i+m_j)`$. Set

```math
 h=\mu|\dot x|^2/2-\mu p/r
   =E+U_{\rm out}-\nu|\dot y|^2/2,\qquad
 V^2=E_++1/R_0+(-h(0))_+,\qquad a=S^{2/3},\quad S=R_0/V .       \tag{AA6}
```

Here and below time zero in a step denotes its start. $`U_{\rm out}`$ is the sum of the two positive exterior potential terms. Use the second expression for $`h`$ near a collision. In particular $`h`$ is well defined at zero gap. One has $`a\le R_0`$ and $`1/a\le V^2`$. All positive length and speed scales used below and their reciprocals have at most $`O(B)`$ bits of dynamic range by (AA2), the exterior speed bound and the displayed formulas. Step choices allow fixed factors of slack. For example a threshold test against a positive scale can use two overlapping thresholds differing by a factor two, and integration scales can be powers of two within fixed factors. In formulas giving exact ratios we first use exact scales for clarity.

Fix a sufficiently small constant $`\epsilon>0`$. If $`r(0)\ge\epsilon R_0`$, all distances are comparable to $`R_0`$, $`V^2\asymp E_++1/R_0`$ and all centered speeds are $`O(V)`$. In position units $`R_0`$ and time units $`S`$, acceleration and its derivatives are bounded on a fixed complex neighborhood. A small fixed time in these units therefore preserves the estimates and proves (AA3).

In the other case take $`\epsilon`$ so small that the exterior distances are bounded below by a constant times $`R_0`$. As long as $`r`$ is small compared with $`R_0`$ and $`y`$ keeps within a small fixed fraction of its initial length, the equations for the pair have

```math
 \ddot x=-p x/r^3+f,\qquad |f|\lesssim r/R_0^3,\qquad
 |\ddot y|\lesssim R_0^{-2},\qquad \dot h=\mu\dot x\cdot f .   \tag{AA7}
```

The force $`f`$ is the difference of the two exterior accelerations. On a real time interval of length $`\delta S`$ with small fixed $`\delta`$,

```math
 |\dot y|\lesssim V,\quad r|\dot x|\lesssim \sqrt r+r V,
 \qquad |h(t)-h(0)|\lesssim\delta/R_0 .
                                                                    \tag{AA8}
```

In fact $`h\le E_++U_{\rm out}`$ gives the second estimate, and the first follows by integration. The third follows from (AA7). The exterior shift is $`O(\delta R_0)`$ and the change of $`r^2`$ is $`O(\delta R_0^2)`$. This closes the estimates by choosing $`\epsilon`$ first, then $`\delta`$ sufficiently small. The identities at a binary follow by continuity or integration from either side in the regular coordinates below. The separation of the third body and the regular equations ensure existence over this interval. Consequently $`R\asymp R_0`$ and $`|I'|\lesssim R_0 V`$ there. Also

```math
           4E_++2U\gtrsim E_++1/R_0+(-h(0))_+
```

since $`U\ge\mu p/r\ge -h(t)`$. Any step of duration comparable to $`S`$ staying in this interval therefore satisfies (AA3).

We use the spatial Kustaanheimo–Stiefel equations in the following form. In any Newtonian length unit $`b`$ use time unit $`b^{3/2}`$, so the scaled inner energy is $`b h`$. For this display write all variables in the scaled units. With $`Q(u)=L(u)u`$ the Hopf quadratic, $`L=DQ/2`$, put $`x=Q(u)`$, $`r=u\cdot u`$, $`dt/ds=r`$ and $`w=du/ds`$. Then

```math
 \begin{split}
 u_s&=w,\qquad w_s=h u/(2\mu)+r L(u)^t f/2,\qquad
 h_s=2\mu L(u)w\cdot f,\\
 y_s&=r\dot y,\qquad (\dot y)_s=r\ddot y,\qquad t_s=r,\\
       2|w|^2&=p+h r/\mu .
 \end{split}                                                     \tag{AA9}
```

Off a binary $`w=L(u)^t\dot x/2`$ on the horizontal lift. These equations follow from the binary Hamiltonian or by differentiating this lift and using the inner energy identity. They extend analytically through $`u=0`$. In particular $`|w|^2=p/2`$ there.

We use a uniform clock estimate repeatedly. In scaled units with bounded $`u,w,h`$ and bounded $`w_s`$, every sufficiently short interval of parameter length $`l`$ advances $`t`$ by at least $`c l^3`$. At its midpoint either $`|u|`$ exceeds a fixed small threshold and stays above half of it or $`|w|\ge c_1>0`$ by (AA9). In the second case the projection of $`u`$ on the midpoint direction of $`w`$ has derivative at least $`c_1/2`$ throughout. Its squared integral is at least $`c_1^2 l^3/48`$ by the double-integral formula for variance. The estimate is unchanged up to constants under any further parameter change with speed bounded above and below.

### A pair with moderate or positive inner energy

First suppose $`h(0)\ge-A/a`$ for a large fixed $`A`$. Put $`P=h(0)_+`$ and $`b=(1/a+P)^{-1}`$. Then $`|b h|\lesssim1`$ throughout (AA8). Use a succession of short steps until their physical time first reaches a small multiple of $`S`$, with a fixed tolerance band in this stopping rule. Cap each length well inside the allowance in (AA8).

* At $`r\le 2b`$ use (AA9) in length unit $`b`$ for a sufficiently small constant parameter interval. Its physical length is between constant multiples of $`b^{3/2}`$ by the clock estimate. The scaled inner positions and regular velocities are bounded.
* Otherwise take an ordinary step of a small constant times $`\min(S,r\sqrt b)`$, with $`r`$ at the start of that short step. The inner speed is $`O(1/\sqrt b)`$ and the gap stays comparable to $`r`$. Normalize the inner position by this starting gap and its velocity by $`1/\sqrt b`$.

For both steps use $`R_0,V`$ for the exterior variables. The analytic fields in the indicated units have uniform bounds on a fixed complex neighborhood. For instance in the ordinary step of physical length $`l`$, the coefficients of the scaled inner velocity and acceleration have sizes $`O(l/(r\sqrt b))`$ and $`O(l\sqrt b/r^2)`$, both bounded. For (AA9), $`b^2 f`$ in inner units is bounded, and the outer rates have coefficients $`b^{3/2} V/R_0`$ and $`b^{3/2}/(V R_0^2)`$, both bounded. The same bounds hold for complex analytic extensions with slightly enlarged constants. An exterior inverse distance uses the square root of a sum of squares whose normalized value stays near a positive real separated from zero. Existence of fixed short steps with these bounds follows from Picard iteration. In particular the constants can be found by interval bounds on the scaled formulas. This applies to a real binary with no choice of nearly singular section required.

If $`P\le 1/a`$ all these steps have length bounded below by a constant times $`S`$. Otherwise $`h(t)\ge P/2`$ by (AA8). In physical time

```math
        (r^2)''=4h/\mu+2p/r+2 x\cdot f\ \ge cP .                \tag{AA10}
```

The last inequality follows by taking the hierarchical threshold small. The derivative is continuous at collisions. Thus the time with $`r\le d`$ lies in one interval of length $`O(d/\sqrt P)`$, by applying strong convexity to its endpoints and midpoint. This bounds the number of short steps at $`r\le2b`$ by a constant since their initial times are separated by at least a constant times $`b^{3/2}`$ and $`bP\asymp1`$. In each dyadic range $`d\le r\le2d`$ above $`b`$ the number of uncapped ordinary steps is also bounded, since each takes at least a constant times $`d\sqrt b`$. There are boundedly many capped steps and only $`O(B)`$ ranges. This proves the short-step count even for a very fast positive-energy inner flyby.

### Many revolutions in one step

Suppose $`h(0)<-A/a`$. Use $`b=1/|h(0)|`$, so $`b/a<1/A`$. Here the pair remains strongly bound throughout (AA8), $`r\lesssim b`$ and $`b h`$ stays near $`-1`$. Write

```math
       d=b^{3/2}/S,\qquad Y=y/R_0,\qquad v=\dot y/V,\qquad
       \tau=(t-t_0)/S .
```

Use inner units $`b`$ in (AA9), write $`\eta=b h`$ for the scaled inner energy and put $`d\theta/ds=\omega=\sqrt{-\eta/(2\mu)}`$. For a normalized exterior gap $`D`$ write $`\mathcal G(D)=D/(D\cdot D)^{3/2}`$. Then $`F=R_0^2 f`$ and $`A_y=R_0^2\ddot y`$ are finite linear combinations of $`\mathcal G(Y+c(b/R_0)Q(u))`$ with bounded coefficients. With $`\rho=u\cdot u`$ the scaled pair gap, the exact equations are

```math
 \begin{split}
 u_\theta&=w/\omega,\qquad
 w_\theta=-\omega u+(b/R_0)^2\rho L(u)^tF/(2\omega),\\
 \eta_\theta&=2\mu (b/R_0)^2 L(u)w\cdot F/\omega,\\
 Y_\theta&=d v\rho/\omega,\qquad
 v_\theta=d A_y\rho/(\omega R_0 V^2),\qquad
 \tau_\theta=d\rho/\omega .
 \end{split}                                                      \tag{AA11}
```

In particular $`(b/R_0)^2\le d`$, $`R_0V^2\ge1`$. On deleting the small terms the two inner vectors follow a linear oscillator of period exactly $`2\pi`$, for **every** nearby complex initial state, and the remaining coordinates are constant. This precise phase normalization removes a possible large error in extrapolating with a fixed physical period.

Let $`F_1`$ be the map through $`2\pi`$ of (AA11). On a complex polydisc of fixed radius $`\sigma`$ about any starting state under consideration,

```math
                   \|F_1-\mathrm{id}\|\le C d .                 \tag{AA12}
```

For a proof, at zero perturbation use the explicit oscillator solution
$`(u\cos\theta+w\sin\theta/\omega,w\cos\theta-\omega u\sin\theta)`$.
On a sufficiently small fixed initial enlargement, $`\eta`$ stays away from zero and the exterior squared gaps stay in a compact neighborhood of a positive real interval. The oscillator and the offset $`\tau`$ are uniformly bounded. Choose a slightly larger tube of this type, bound the derivatives by the analytic formulas there and apply the integral Lipschitz estimate over $`2\pi`$. The displacement from the unperturbed solution is $`O(d)`$, strictly inside the tube for sufficiently large $`A`$. This proof also bounds the maps $`F_\varphi`$ for every partial phase $`0\le\varphi\le2\pi`$ on the same polydisc. A fixed number of sufficiently short complex-time disks covers that phase interval. Coefficients representing masses, $`d`$ and the scales may be held fixed when taking this polydisc. In particular no assertion that the true force repeats periodically is needed.

Here is the interpolation estimate used to take a large integer number of cycles at once. For any coordinate $`g`$ of $`F_\varphi`$ on the polydisc with absolute bound $`M`$, write $`\Delta g=g\circ F_1-g`$. On a concentric polydisc shortened in radius by $`\sigma/(2k)`$, Cauchy's estimate and (AA12) bound one such difference in sup norm by $`4Ckd/\sigma`$ times the old norm, provided $`Ckd\le\sigma/4`$. Use the directional Cauchy estimate on a complex line in the direction of the displacement. Repeating $`k`$ times leaves radius $`\sigma/2`$ and gives

```math
     \|\Delta^k g\|\le M(4C k d/\sigma)^k .
```

Take $`N`$ of order $`\delta_1/d`$ with a sufficiently small fixed $`\delta_1`$ and $`A`$ large enough that $`N\ge1`$. For every integer $`0\le j\le N`$ the exact finite binomial identity gives

```math
 g(F_1^j z)=\sum_{k=0}^j {j\choose k}\Delta^k g(z),\qquad
       {j\choose k}\|\Delta^k g\|\le M(4eC N d/\sigma)^k
                         \quad(k\ge1).                          \tag{AA13}
```

Choose the last base at most $`1/2`$. Truncating at $`p`$ then costs at most $`M 2^{-p}`$ uniformly. With $`j=N`$ use $`\varphi=0`$ at the end of the block. The full $`N`$ cycles take a time comparable to $`S`$ since each consumes between $`c d`$ and $`C'd`$ in $`\tau`$ by (AA9) and the uniform clock estimate. Choose $`\delta_1`$ small enough that this fits inside (AA8). This completes the construction of (AA3).

To form the polynomial for **all** the integer indices only the first $`\min(p,N)`$ cycles and the associated partial phases need be computed, since

```math
              \Delta^k g(z)=\sum_{i=0}^k (-1)^{k-i}{k\choose i}g(F_1^i z).
```

Use a common finite partition in $`\varphi`$ and approximate each short piece by a polynomial in its local phase. The resulting expressions involve binomial polynomials in $`j`$ and ordinary powers of the local phase. Large cancellations can occur. The sum of absolute numerical weights is at most $`(p+1)(2N+2)^p`$ and $`\log(2+N)=O(B)`$. Hence $`O(p(B+1))`$ bits of internal precision suffice after allowing for short-step propagation. This extra precision is for an internal computation at a dyadic center. By the bound on the half polydisc, the **true** map at each integer $`j`$ has uniformly bounded derivative on a smaller polydisc. Error in the incoming state need not be multiplied by the sum of absolute weights. This distinction also permits interval implementations with a separate error bound for the starting point.

## Error, work and physical readout

Here are details ensuring a bit bound for the entire construction.

**Finite precision.** Use scale estimates within fixed factors with overlaps in every branch test. There is a choice of an almost-shortest pair without a tie decision, also at a binary. Compare against fixed multiples of $`R`$ in the hierarchy test. When the shortest gap is below a small multiple of $`R`$ its identity is unambiguous. Else several admissible choices are harmless. When the smallest gap is zero this procedure still selects the unique close pair. The comparisons with $`1/a`$ and $`b`$ use absolute slack at these scales. One may for example put the transition between the two energy cases in the band between $`-2A/a`$ and $`-A/a`$ and allow $`2A`$ in the moderate estimates. In (AA13) select $`N`$ in a band with $`Nd`$ between two small positive constants, using a smaller constant to define the band than to prove the bound. Thus no floor of an unknown exact real is needed. Steps can use fixed rational parameter lengths, or rational fractions of $`2\pi`$ in (AA11). The constant $`\pi`$ is computable in polynomial bit time, for instance by the arctangent formula with arguments $`1/5`$ and $`1/239`$.

There are $`O((1+\Gamma)B^2)`$ local maps, counting an entire (AA13) block as one. All conversions use a fixed number of algebraic operations on numbers of magnitude $`2^{O(B)}`$ with divisors, and arguments of positive square roots, bounded below by $`2^{-O(B)}`$. The qualification on roots concerns actual divisions or differentiations. A tiny pair length in a binary chart is simply a sum of squares. Between two such charts for the same pair keep the lift, changing only scale. For example $`u`$ is multiplied by the square root of the ratio of old to new length unit, $`w`$ is unchanged, and the inner energy can be taken from the exterior formula. Never project to a singular velocity in order to switch charts. In an ordinary overlap use the formula $`w=L(u)^t\dot x/2`$ in the chosen units and invert the Hopf map by choosing the larger, up to a fixed factor, of $`r\pm x_3`$ in its two sections. On change of pair all gaps are comparable to $`R`$, except that a unique short pair may already be represented in ordinary coordinates with $`r\gtrsim b`$. Consequently every required conversion is Lipschitz with constant $`2^{O(B)}`$ on a neighborhood of radius $`2^{-O(B)}`$. At a small binary use the quadratic map for positions directly.

The normalized short flows have bounded derivatives by the same enlarged-domain estimates. The exact long map in (AA13) has bounded derivative in its state, as proved above. A perturbation in coefficients can be inserted one cycle at a time, at cost $`O(1+N)`$ in sensitivity. Indeed each cycle has bounded parameter derivatives by (AA11) on its domain. From any intermediate point the remaining composition at fixed parameters has bounded derivative by (AA12) and Cauchy on the remaining margin. Shrink $`\delta_1`$ if necessary to keep every such iterate in the smaller polydisc. This estimate is at most $`2^{O(B)}`$. All comparisons and choices can use the same discrete decisions for a small neighborhood of the true inputs by the overlap margins. It follows by induction that

```math
           p_0=n_0+C(1+\Gamma)B^3                              \tag{AA14}
```

bits after the point, for a sufficiently large effective $`C`$, suffice in the initial and coefficient data and for the fresh absolute error introduced at each local map to keep all state and physical readout errors below $`2^{-n_0}`$. Here $`n_0`$ will be a sufficiently large constant multiple of $`n+B`$. The inductive estimate is the product of at most $`O((1+\Gamma)B^2)`$ factors $`2^{O(B)}`$, including conversions, times the sum of the fresh errors. It applies also to every partial step and provides the margin needed for the next comparison. One can evaluate each map at the dyadic center and propagate a separate radius using the true Lipschitz estimate.

For each short analytic integration one may adjoin the needed inverse square roots by the rule $`z_s=-z^3 f_s/2`$ when $`z=f^{-1/2}`$. The differentiated arguments for the gap reciprocals use position derivatives, and for $`1/\omega`$ the energy derivative. This gives a fixed polynomial system in scaled coordinates with bounded coefficients and variables. Uniform short complex radii follow by applying Picard iteration on a fixed enlargement. On a sufficiently small fixed fraction of the radius the series tail is $`O(2^{-m})`$ in degree $`m`$. The coefficients through degree $`m`$ cost polynomial work in $`m`$ and the desired precision. To see this directly take dyadic initial polynomial coordinates and coefficients. For a field of fixed degree $`D_0\ge1`$ the $`k`$th time derivative is an integer polynomial in them of degree at most $`1+D_0 k`$ counting the field coefficients also. Its coefficient sum is bounded by $`C^k k!`$ after increasing $`C`$, by applying the polynomial Lie derivative successively. Thus Taylor coefficients have polynomial bit length with common denominators dividing $`k!`$ times a dyadic factor of bit length $`O((k+1)p')`$ for $`p'`$-bit dyadic data. Truncated convolutions with reduction or fixed common denominators have polynomial costs as well. Round at each new center. In (AA13) take $`p=O(p_0+B)`$ and internal precision $`O((p_0+B)(B+1))`$, increasing the constant to cover the $`O(p)`$ ordinary short cycle integrations and binomial weights. All output polynomials have polynomial degree, coefficient length and number of variables at most two. Center-of-mass drift uses the affine formula.

**Inverting the clock.** A clock error $`\eta_0`$ means at most $`2^{O(B)}\eta_0^{1/3}`$ position error for sufficiently small $`\eta_0`$. For each physical chart this follows from the cubic estimate and bounded scaled position derivatives. To see uniformity across boundaries, partition the exact run into the actual short analytic pieces including *all* cycles in a long block, only for this estimate. Choose their phase lengths bounded above and below by fixed positive constants in normalized units, subdividing uniformly if needed. Their physical lengths are at least $`2^{-O(B)}`$ by the clock estimate and (AA2). For a small enough time difference at most one interior boundary then intervenes. The last cut at a requested time does not affect the bound. This gives the asserted modulus, including at exact binary times.

Stop when the endpoint clock estimate plus its error bound first reaches $`H`$. Each step therefore begins before $`H`$. If there is an overshoot, only the last local interval beyond $`H`$ is used and the scale estimates there follow from its starting bounds. If the actual endpoint falls short, it is within twice the time error of $`H`$. Use a clock tolerance several times the readout error when selecting possible values. A requested instant has a representative to that tolerance and every such representative has position error $`O(2^{-n_0}+2^{O(B)}2^{-n_0/3})`$. Increase $`n_0=O(n+B)`$ so this is below any required fixed fraction of $`2^{-n}`$. Bisection first on an integer index and then on a phase suffices for a single time. Stop at an indeterminate comparison if already inside the tolerance. Otherwise compare by the exact order of the true clock, which is strictly increasing even across its isolated stationary points. Bisection to the target width suffices by the uniform upper bounds on the clock speed.

For a time window, allow the polynomial clock to belong to the window enlarged at both ends by the tolerance. This includes all times of interest up to the possible final deficit just estimated. Conversely each admitted point is close enough in true time to the window. Optimize the *squared* polynomial gap over these sets, using bisection with rational thresholds and taking enough bits for the final square root (absolute error $`\delta^2`$ in the nonnegative square suffices for error $`\delta`$). Crucially the integer $`j`$ must stay integer. For a trial inequality eliminate the real phase with $`j`$ treated initially as real by [fixed-dimensional real quantifier elimination](https://www.sciencedirect.com/science/article/pii/S0747717110800057). See also the [fixed-variable complexity statement](https://shaull.github.io/pub/AOW17.pdf#page=5). The resulting one-variable sign conditions have polynomial total bit size and degree. Isolate their real roots, split at the roots and test whether an admissible interval or singleton contains a permitted integer. These operations have polynomial bit cost. For example after square-free reduction the discriminant and a root bound give separation by $`2^{-\mathrm{poly}}`$. Use rational univariate root isolation with signed remainders, then test any nearby integers by substitution and exact order. No independence between time and phase is assumed. The result concerns window values. Exact counting with a tangent threshold or assignment of an extremum to one of two touching windows is a different problem.

**Unknown bounds.** All constant-neighborhood estimates can be chosen effectively by rational inequalities. In particular (AA12) can use any larger integer bound for the integral Lipschitz factor, and the ratios for (AA13) can then be chosen by halving. For an implementation without supplied bounds start with a proposed integer bound $`L`$ for $`B+\lceil\Gamma\rceil`$ and double on failure. Use the resulting fixed caps on the number of maps, on dynamic range and on precision. Require the local start boxes and step choices to satisfy the enlarged-domain hypotheses, the conversion margins, and the clock and error tests. Such tests involve only the estimates on the **current** boxes, not (AA1) along an unknown exact path. In the last possible deficit one may also require the ordinary or regularized continuation bound at the end of the last computed step for one further short piece covering that deficit. Equivalently use a fixed positive extension margin on the last piece in all local estimates. In (AA13) reserve one more cycle and the corresponding slack in $`\delta_1`$. Thus no premature acceptance can use the global promise as a numerical error bound. When $`L`$ exceeds a sufficiently large fixed multiple of the true bound all requirements pass with slack. To retain (AA14) if $`B`$ and $`\Gamma`$ have different orders, first estimate $`1+\Gamma`$ within a constant factor by computing $`E`$ with absolute accuracy below $`c(1+H)^{-2/3}`$ and directed bounds. The input scale needed for that calculation can itself be found by doubling, including a positive initial gap bound. Then double only the remaining scale allowance. This completes the upper bound. $`\square`$

## An input precision obstruction

Consider the rotating collinear Euler solution with one fixed ordering in the plane. Normalize the centered shape to unit mass norm. In orthonormal Jacobi coordinates choose the first coefficient direction along that configuration. The force matrix on this two-dimensional coefficient space has eigenvalues $`U_*`$ in the occupied direction and $`\lambda>U_*`$ in the other. To see the strict inequality directly, normalize the consecutive gaps to $`1,x`$ and the left, middle and right masses to $`m_1,m_2,m_3`$. The two relative acceleration equations give the occupied eigenvalue in these unnormalized coordinates as

```math
 \mu_0/G=m_1+m_2-m_3(x^{-2}-(1+x)^{-2})
        <m_1+m_2,\qquad
 \mu_0/G<(m_2+m_3)/x^3.
```

The trace divided by $`G`$ is $`m_1+m_2+(m_2+m_3)/x^3+(m_1+m_3)/(1+x)^3>2\mu_0/G`$. Scaling preserves the ratio. For background on the instability see [Moeckel on the collinear relative equilibria](https://www-users.cse.umn.edu/~rmoeckel/research/Block5.pdf).

Set $`\omega^2=U_*`$. In the rotating frame the shape variation $`z`$ in the other coefficient direction satisfies

```math
       z''+2\omega \mathcal J z'-\omega^2 z
                  =\lambda(3e_1e_1^t-\mathrm{Id})z ,
```

where $`\mathcal J`$ is the quarter-turn. This follows by differentiating the inverse-square vector force along a line. The characteristic determinant is

```math
    (s^2-\omega^2-2\lambda)(s^2-\omega^2+\lambda)+4\omega^2s^2 .
```

It is negative at zero, so has a positive real root. Its other root in $`s^2`$ is negative. The occupied block is the Kepler block with $`\lambda`$ replaced by $`U_*`$ and has no positive root. A local strong unstable orbit therefore tends to the rotating equilibrium exponentially in backward time. Choose a small fixed endpoint on it at time zero with a different pair gap. Such an endpoint exists since the growing eigenvector has nonzero longitudinal component, so at least one labeled distance changes to first order. All earlier points can be kept uniformly away from collisions. The orbit has the very same energy and angular momentum by their conservation and the backward limit.

Start the perturbed motion at rotating time $`-H`$, choosing the initial rotation to agree with the axes of the reference input. Its initial positions and inertial velocities differ from the circular reference by at most $`C e^{-cH}`$. The gap difference at time $`H`$ is a fixed positive number. The two inputs can answer all oracle queries through $`c'H`$ binary places identically, for sufficiently small $`c'>0`$ and large $`H`$, by rounding inside the overlapping error allowances. A fixed sufficiently small tolerance forces a deeper query. Here $`E`$ is fixed negative, $`J`$ is fixed nonzero, and the logarithmic state and clearance scales are bounded. The last statement concerns just those scales, excluding the time length term $`\log(2+H)`$ in (AA1). This proves the linear precision obstruction. $`\square`$
