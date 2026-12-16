# Work bounds for uncertain starting data

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_flux_budget.py)

**Research draft.** The full argument has not been verified in Lean.

The replay checks arithmetic for the specified distributions. The dynamical probability argument needs independent review.

<details>
<summary>Definitions and results used below</summary>

* [AL · Measuring work by the size of the system](intrinsic_length.md)
* [AP · Counting all launches by a deadline](prompt_collapse.md)

</details>

A law for the initial errors can give an advance guarantee even when the measured angular momentum vanishes identically. We give bounds valid for arbitrary correlations under a density cap. No randomness is assumed in Newton's equations. A single draw supplies every encounter and every forecast in a run.

For context, see [Fleischer and Knauf](https://arxiv.org/abs/1802.08564) for collision sets of Liouville measure zero on energy surfaces and the use of transverse sections. Our purpose is quantitative. We include a planar distribution restricted to zero angular momentum and a maximal estimate for the time change of Theorem AL.

## Measures and constants

Fix positive masses and gravity. In this section measure time in $`\sqrt\kappa\,t`$ and energy in $`e=E/\kappa`$, where $`\kappa=\min RU`$. In centered mass-orthonormal Jacobi coordinates the position is $`X\in\mathbb R^{2d}`$, $`R=|X|`$, $`Y=X/R`$, $`P`$ is the velocity in these units and

```math
 \mathcal H=|P|^2/2-V(Y)/R,\quad
 V(Y)=\sum_{i=1}^3 c_i/|Y b_i|\ \ge 1 .
```

Here $`d=2`$ or $`3`$, $`Y`$ is viewed as a $`d`$ by 2 matrix for gap evaluation, $`b_i`$ gives gap $`jk`$ and $`c_i=Gm_jm_k/\kappa`$. Write $`J`$ for planar angular momentum in the new units when $`d=2`$. The reference measure is

```math
 \begin{array}{ll}
  d\mu=\delta(\mathcal H-e)\,dX\,dP, & k=2d,\\ d\mu=\delta(\mathcal H-e)\delta(J)\,dX\,dP,& d=2,\ k=3 .
 \end{array}
```

Put $`p=(k-1)/2`$, $`q=(k-2)/2`$, $`\sigma_l=|S^l|`$ and let $`\omega_l`$ be the volume of the unit $`l`$-ball. In particular $`p=1,3/2,5/2`$ in order of increasing $`k`$. Sample the initial state with a probability density at most $`f`$ relative to $`\mu`$. There is no assumption of a normalized invariant probability. For estimates on work take the initial support in a fixed compact set of ordinary data.

Define the constants

```math
 \begin{split}
  C_m&=\sum c_i/|b_i|=\sum_{i=1}^3\frac{m_jm_k}{W}
        \sqrt{\frac{m_jm_k}{(m_j+m_k)P_m}}\ \le 1 ,
       \quad W=\sum_{i < j}m_i m_j,\quad P_m=W/\sum m_i,\\ V_p&=C_m\left(\frac{\mathrm B((d-p)/2,d/2)}
                           {\mathrm B(d/2,d/2)}\right)^{1/p},\\ F(a)&=\sigma_{2d-1}\omega_{k-1}\,2^p(V_p+e_+ a)^p,\\ L(a)&=\sigma_{2d-1}\sigma_{k-1}\,2^q(V_p+e_+ a)^q/(p+3/2).
 \end{split}                                                     \tag{AT1}
```

Here $`\mathrm B`$ is the beta integral, $`e_+=\max(e,0)`$ and $`\mu_{jk}=|b_i|^{-2}`$ is the reduced pair mass. Each $`\mu_{jk}\le P_m`$ by multiplication. On the uniform sphere of $`Y`$, $`|Yb_i|^2/|b_i|^2`$ has beta parameters $`(d/2,d/2)`$ by orthogonal projection. Thus $`\|V\|_{L^p}\le V_p`$ by the triangle inequality, finite since $`p<d`$. This calculation allows arbitrarily close binaries.

## A clearance estimate for the whole run

**Theorem AT.** Almost surely the motion is complete in both directions. For $`H>0`$ and $`0<r\le a`$,

```math
 \Pr\{\min_{[0,H]} R < r\}
  \ \le\ \Pr\{R(0) < r\}+ f H F(a)\,r^p,\qquad
 \Pr\{R(0) < r\}\le f L(a)\,r^{p+3/2}.                          \tag{AT2}
```

If $`e\ge0`$ and the starting radii are at most $`A`$, the same bound holds on the **entire future** with $`0<r<A`$ and $`H`$ replaced by

```math
             H_r=\tfrac{\sqrt2}3(A+2r)\sqrt{A-r}.               \tag{AT3}
```

The following work estimates hold with probability at least $`1-\delta`$ for any $`0<\delta<1`$. They concern $`\mathcal T=\int R^{-3/2}\,dt`$ in these time units, the same quantity as in (AL2).

* At nonnegative energy choose any $`r`$ for which the all-future bound in (AT2) is at most $`\delta`$. Simultaneously for every $`H>0`$,

```math
      \mathcal T(H)\le 4+2\log4+2\log^+\big((H/4)^{2/3}/r\big).
                                                                    \tag{AT4}
```

* At any energy choose $`a>0`$ with $`4e_- a\le1`$ and put

```math
   \Delta=4a^{3/2},\qquad C=f a^p\big(\Delta F(a)+a^{3/2}L(a)\big).
```

Simultaneously for every $`H>0`$,

```math
   \mathcal T(H)\le \left\lceil H/\Delta\right\rceil
       \left(4+2\log4+\frac{2}{p}\left(1+\log^+(C/\delta)\right)\right).
                                                                    \tag{AT5}
```

Here $`\log^+ x=\max(0,\log x)`$. In particular take $`a=1/(4e_-)`$ for fixed negative energy. For a single short horizon one may decrease $`a`$ to $`(H/4)^{2/3}`$.

By (AL3), for fixed energy, fixed compact ordinary inputs and density cap, the sufficient input precision at error $`2^{-n}`$ has bounds of order

```math
      n+\log(2+H)+\log(1/\delta) \quad(e\ge0),\qquad
      n+(1+H)(1+\log(1/\delta)) \quad(e<0).                    \tag{AT6}
```

The bit work admits polynomial bounds in the same quantities and the query lengths. Integrating the exponential tails gives polynomial bounds on **every fixed positive moment** of the work, with $`\log(1/\delta)`$ removed. This concerns a guaranteed-accuracy algorithm run to completion, with the randomness solely in its input. Work includes arithmetic and the cost of requesting digits in the oracle model. No clock estimate here is a wall-time guarantee or an explicit operation count for a chosen implementation.

## Proof of the clearance estimate

Away from collisions, Hamiltonian volume preservation and conservation of the defining integrals give invariance on the levels for every smooth segment of the flow. In the zero-spin case the two level gradients are independent. The $`P`$-gradients are $`P`$ and the right-angle rotation of $`X`$, orthogonal on the level. If $`P=0`$ the radial position derivative of the Hamiltonian is nonzero. Change variables locally using the defining functions themselves and the remaining coordinates to obtain the delta-measure statement. For a stopped flow the surviving density is bounded by the initial cap, by injectivity.

A first isolated binary has measure zero. In the analytic binary chart it is specified, at fixed energy, by the nonzero outer Jacobi position and its velocity, the limiting pair direction, and a time to the binary. Indeed the inner position in the lift vanishes, its speed there is fixed by the gravitational parameter, its direction modulo the lift symmetry gives the limiting pair direction, and the inner energy is determined by the exterior data. The lift has smooth local sections. On the planar zero-spin level the outer angular momentum also vanishes, removing one parameter. Thus the dimensions of these families including time are $`3d`$ in the unrestricted case and 5 in the restricted one, strictly below $`4d-1`$ and 6, respectively. Short regularized transport followed by ordinary backward transport gives countably many smooth images locally, of zero level measure. For physical time one can solve for the backward parameter at the ordinary initial endpoint. The usual three-body continuation up to a first total collision follows from the [bounded polynomial flow](global_flow.md).

At a fixed $`X`$ the planar spin delta divides by $`R`$ and restricts momentum to a $`k`$-space containing the radial unit direction. In all cases the radial position factor is then $`R^{k-1}`$. Integration over the energy shell in $`P`$ produces the factor $`\sigma_{k-1}(2(e+V/R)_+)^q`$. With weight $`(-\dot R)_+`$ it produces $`\omega_{k-1}(2(e+V/R)_+)^p`$, by projecting a hemisphere onto a disk. The velocity-zero stratum has zero measure. Consequently the level volume inside $`r`$ is at most $`L(a)r^{p+3/2}`$ by radial integration, and the inward flux through $`R=r`$ at most $`F(a)r^p`$.

For any first entrance from $`R(0)\ge r`$ to below $`r-\eta`$ the integral of $`(-\dot R)_+`$ in the intervening annulus is at least $`\eta`$. Stop at the first collision if necessary. Integrate in initial conditions and time using the flux bound, divide by $`\eta`$ and let $`\eta\downarrow0`$. This proves (AT2) even for entrances followed by a collision. Letting $`r\downarrow0`$ and taking countably many horizons in both directions proves completeness almost surely. The same null-set proof applies directly to the possibly infinite invariant measure by exhaustion, hence the time maps preserve $`\mu`$ up to null sets.

For (AT3) use $`D=R\dot R`$, $`\dot D=2e+V/R`$. Before an entrance from above at nonnegative energy $`D<0`$ and $`D^2\ge 2(R-r)`$ by integration. The travel time to first touch is at most $`\int_r^A u/\sqrt{2(u-r)}\,du=H_r`$. Use (AT2) with an arbitrarily small extra time for strict entrance. This proves the all-future estimate.

## A deterministic estimate on one block

Take an interval of length at most $`\Delta`$. The part where $`R<a`$ is connected if nonempty. For $`e\ge0`$ this follows from strict convexity of $`R^2`$. For $`e<0`$ consider two visits separated by a maximum. In the units $`x=e_- R`$, $`\xi=e_-^{3/2}t`$ of (AP4) the maximum is $`b\ge1/2`$ because $`\dot D\le0`$ there. It is ordinary since $`\dot D>0`$ near a binary. The endpoint levels obey $`x_a=e_-a\le1/4`$. The speed comparison in (AP4) uses only the maximum and the radial equation on this interval. Indeed $`x+x(dx/d\xi)^2/2`$ is nondecreasing on rising pieces and nonincreasing on falling pieces. Use the next stationary radius on ascent before the maximum, and the preceding one on descent afterwards. Thus the time in $`\xi`$ units from the first crossing of $`x_a`$ up to $`b`$ and back is at least

```math
  2(F_b(b)-F_b(x_a))
   \ \ge\ 2(F_{1/2}(1/2)-F_{1/2}(1/4))
   = (\pi/4+1/2)/\sqrt2 > 1/2 .
```

The inequality follows by substitution of $`x/b`$ in the integral. The block has length at most $`1/2`$ in those units, which is impossible.

On the low part $`\dot D\ge 1/(2R)`$, so there is at most one minimum. If the minimum $`m`$ is at an endpoint, use just the one available leg. On either leg $`D^2\ge R-m`$ and

```math
  \int\frac{dt}{R^{3/2}}
     \le\int_m^a \frac{du}{\sqrt{u(u-m)}}
     = 2\mathop{\mathrm{arcosh}}\nolimits\sqrt{a/m}\le\log(4a/m).
```

On the high part the cost is at most 4. Writing $`Z=\log^+(a/\min R)`$ on the block gives the deterministic bound $`4+2\log4+2Z`$. This proves (AT4) by using $`a=(H/4)^{2/3}`$ separately at every horizon on the **same** event of all-future clearance.

## Controlling all prefixes with one probability

On a full block the **measure** of $`\{Z>z\}`$ is at most $`(C/f)e^{-pz}`$ for $`z\ge0`$, by the same flux and volume calculation. Write $`S`$ for the time-$`\Delta`$ map. For $`K\ge0`$ the nonnegative function $`g=(Z-K)_+`$ has integral at most $`Ce^{-pK}/(pf)`$. We record a short maximal estimate, since a union bound over arbitrarily many forecasts would degrade the result.

For any $`\lambda>0`$ and $`n\ge1`$ define

```math
  h_n=\max\left(0,\max_{1\le j\le n}
          \sum_{i=0}^{j-1}(g-\lambda)\circ S^i\right),
  \qquad h_0=0 .
```

It is integrable, $`h_n\ge h_{n-1}`$ and on $`A_n=\{h_n>0\}`$ one has $`g-\lambda=h_n-h_{n-1}\circ S`$. These sets have finite measure by integrability of the finite sums of $`g`$. On their complements the latter difference is nonpositive. Hence $`\lambda\mu(A_n)\le\int g`$ by invariance. Increase $`n`$ without bound. Since $`Z\le K+g`$, the probability that **any** prefix average of $`Z`$ exceeds $`K+1/p`$ is at most $`Ce^{-pK}`$. Take $`K=\log^+(C/\delta)/p`$. The last partial block can be charged as a full one by positivity. This gives (AT5) and proves the theorem. $`\square`$

The estimate has no independence or mixing hypothesis. It concerns prefixes starting at the given time. It makes no claim that every individual block far in the future has bounded cost. Even with zero spin one may take a distribution localized near an incoming collapsing launch, at a price logarithmic in the density cap. Fixing an exact triangle as well would generally give a singular measure. For that experiment the nonnegative-energy laws AD and AN have different, sharper exponents.

## Worked uncertainty model

Choose a uniform initial radius in $`[1,2]`$. Independently choose $`Y`$ uniformly on the position sphere subject to

```math
                     |Yb_i|\ge |b_i|/3 \quad (i=1,2,3).
```

Given the position, take a uniform direction on the velocity sphere at energy $`e\ge-3/8`$ in the selected model. This includes freely moving spatial triples and arbitrary positive mass ratios. The probability of passing the shape test is at least $`2/3`$ by a union bound. In two dimensions each excluded probability is $`1/9`$. In three it is bounded by $`16/(81\pi)`$ by the beta density. Therefore a density cap is

```math
          f=\frac{3/2}{\sigma_{2d-1}\sigma_{k-1}[2(1+e)]^q}.
```

Indeed the radial factor $`R^{k-1}(e+1/R)^q=R^{k/2}(1+eR)^q`$ is log concave on this interval. At $`R=2`$ the ratio to its value at 1 is at least $`2^{k/2}(2/5)^q\ge1`$.

For computing (AT1) one may bound the beta factor multiplying $`C_m`$ by $`2,63/25,241/100`$ for $`k=3,4,6`$. The first two exact factors are $`2`$ and $`4^{2/3}`$. For the last, integrate the upper Taylor polynomial $`1-x/2-x^2/8-x^3/16`$ for $`\sqrt{1-x}`$ against $`x^{-3/4}`$ to bound the beta ratio by 9. The [code](../../checks/src/flux_budget.py) uses rational upper bounds and a [separate check](../../checks/research/verify_flux_budget.py) with an independent evaluation of the constants.

Here are bounds for masses $`(3,4,5)`$ at failure probability $`2^{-53}`$. Each clearance entry $`b`$ bounds the probability of **ever** entering $`R<2^{-b}`$ during the indicated interval. Each clock column has its own probability guarantee of the same size.

| Model | $`e=0`$, all future $`b`$ | $`\mathcal T(2^{300})`$ upper, $`e=0`$ | $`e=-1/4`$, through $`2^{40}`$, $`b`$ | $`\mathcal T(H)/\lceil H/4\rceil`$ upper, $`e=-1/4`$ |
|---|---:|---:|---:|---:|
| Zero spin in a plane | 54 | 358 | 93 | 86 |
| Free in a plane | 36 | 333 | 63 | 60 |
| Free in space | 22 | 313 | 38 | 39 |

The last column is simultaneous for every $`H>0`$. To require clearance and clock guarantees together at the original risk, use (AT4) directly with its stated clearance for nonnegative energy, and divide the allowed failure probability between the two tests at negative energy. The table takes no trajectory as input. It bounds total compression and the parameter in a complexity theorem. A specific encounter count, event precision, or number of arithmetic operations requires further information.
