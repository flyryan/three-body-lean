# The cost of repeated close passes

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [N · Deciding collapse by a deadline](finite_clock.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AL · Measuring work by the size of the system](intrinsic_length.md)
* [AU · Limits of close passes with small angular momentum](spin_matching.md)
* [AW · Prescribed lineups from one fixed triangle](exact_words_check.md)

</details>

How many digits of a velocity can matter after several close approaches? The period of a nearly colliding *pair* can be a misleading measure. For example, a long journey of a distant third body may have very low cost in Theorem AL. We analyze instead the time spent with *all three* bodies close together. The worst accumulated time in this rescaling admits a sharp estimate with a leading constant. We also give a lower bound for actual prediction to show that precision losses can multiply through many returns. The examples use rational velocities differing only in distant digits.

## The largest possible rescaled time

Use time $`t=\sqrt\kappa\,t_{\rm phys}`$, duration $`S=\sqrt\kappa H`$, centered energy $`e=E/\kappa`$ and spin magnitude $`j=|J|/\sqrt\kappa>0`$. Thus $`R=\sqrt I`$ and the minimum of the normalized potential $`RU/\kappa`$ at fixed shape scale is one. Let

```math
  P=\frac{\pi}{\sqrt{2} |e|^{3/2}}\quad(e<0),\qquad
  k=\lfloor S/P\rfloor,\qquad h=S-kP .
```

At $`e\ge0`$ take $`k=0`$ and $`h=S`$. Put

```math
 a(u)=\min\{u^{2/3},1/|e|\},\qquad
 L(u)=\sqrt{2}\log^+\!\left(\frac{a(u)}{j^2}\right),\qquad L(0)=0 ,
```

omitting the infinite cutoff if $`e=0`$. The logarithm is natural. Terms with $`P`$ are omitted if $`e\ge0`$.

**Proposed theorem BD.** Uniformly for all ordinary starts, all positive masses and gravity in fixed compact positive ranges, in space or in a plane, and all $`S\ge0`$,

```math
 \boxed{\displaystyle \mathcal T(H)=\int_0^S R^{-3/2}\,dt
        \ \le\ kL(P)+L(h)+C(k+1).}                              \tag{BD1}
```

The right side uses only starting invariants and the requested horizon. The bound includes the analytic continuation through binary collisions. With the **same** masses, energy and spin there is a rotating equilateral motion with

```math
              \mathcal T(H)\ \ge\ kL(P)+L(h)-C(k+1)              \tag{BD2}
```

whenever $`e\ge0`$ or $`|e|j^2\le 1/2`$. This covers the whole range where the logarithms can be large. At larger negative-energy spins there need not be any equilateral motion. The error is bounded per period regardless of the depth of the encounters. In particular counting *one extra full encounter* whenever the horizon is exactly a whole number of periods would give the wrong leading coefficient.

By (AL3) the absolute position, distance-extremum and compressed history queries have polynomial bit work and linear input precision in

```math
       n+B_i+\log(2+H)+k+ kL(P)+L(h).                          \tag{BD3}
```

Here $`B_i`$ charges initial size, speed and inverse smallest initial gap logarithmically, as in AA with the horizon and future minimum omitted. Include query encoding lengths in work. The running algorithm needs no floor or equality decision about a period. For an advance upper estimate one may also replace a partial period by a full period. The constants in (BD1) concern the *integral*, not the exact number of bits or arithmetic operations of a particular implementation.

## Why very small radius need not be costly

Here is an explicit dichotomy. In mass-orthonormal Jacobi coordinates each mass-scaled pair vector is a unit combination of the two columns. Let $`\eta>0`$ be the minimum absolute two by two determinant of the three coefficient rows taken in pairs. Write the potential in time units $`t`$ as $`\sum a_i/|x_i|`$ for these three vectors $`x_i`$. Then $`\sum a_i\le1`$ by evaluation at the equilateral shape of radius one. Set

```math
 A=10^6/\eta^2,\quad
 b=\min\left\{\frac{j^2}{2A},\frac{j}{\sqrt{2A e_+}}\right\},      \tag{BD4}
```

with the usual infinite second entry at $`e_+=0`$.

On any compact interval either $`R\ge b`$ throughout or its integral of $`R^{-3/2}`$ is at most one. To prove this take a minimum $`r\le b`$ and move the clock origin to it. There is no total collision since $`j>0`$. Now $`j^2\ge A r(1+e_+ r)`$. By Cauchy on angular momentum, the potential is at least $`j^2/(2r^2)-e_+\ge j^2/(4r^2)`$. Choose the shortest $`x=x_i`$ and the orthogonal exterior Jacobi column $`y`$. Then

```math
 |x|\le4r^2/j^2\le4r/A,\qquad
 |y|\ge .99r,\qquad |x_l|\ge\eta r/2\quad(l\ne i).
```

The inner energy estimate gives

```math
  |x|^2|\dot x|^2\le 2|x|+2(e_++2/(\eta r))|x|^2 < 10^{-4} j^2 .
```

These conclusions include an actual binary by limits, with zero inner angular momentum and dilation there. Hence $`u=|\dot y(0)|\ge .99j/r`$, $`r u^2\ge .98A`$ and $`e_+\le 2u^2/A`$. On either time ray present in the interval, the one-sided derivative of $`R^2`$ away from the minimum is nonnegative there, so $`y(0)\cdot\dot y(0)\ge-.01 j`$ in that direction.

On such a ray impose provisionally

```math
 |y(t)|\ge (r+ut)/2,\quad |\dot y(t)-\dot y(0)|\le u/8,\quad
                    |x(t)|\le\eta |y(t)|/4 .
```

Then the potential other than the inner term is at most $`4/(\eta r)`$. Subtracting the exterior kinetic energy from the energy identity gives $`|x|\le3/u^2`$, improving the last inequality. Also $`|\ddot y|\le16/(\eta^2(r+ut)^2)`$, with integral at most $`16/(\eta^2ru)<u/8`$. The free line has norm at least $`.69(r+ut)`$ by the initial scalar product, improving the first bound as well. This continues through any inner binary since the force on $`y`$ is regular. Integration gives at most $`2^{5/2}/(u\sqrt r)`$ on each ray. The sum is less than one. This proves the dichotomy. It avoids a false pointwise centrifugal barrier for $`R`$ when a tight binary supplies the binding energy.

## One period including its ends

Write $`D=R\dot R`$. At negative energy first rescale to $`e=-1`$ by $`R\mapsto |e|R`$, $`t\mapsto |e|^{3/2}t`$, $`j\mapsto\sqrt{|e|}j`$. This preserves the integral and scales (BD4) accordingly. Consider a block of length $`0<u\le P=\pi/\sqrt2`$ in these units. Let $`a=a(u)/4`$. The part with $`R\ge a`$ costs at most $`8\max(1,u)`$. We can assume $`R\ge b`$ by the dichotomy. On $`R\le a`$ one has $`\dot D\ge1/R-2>0`$. Thus every connected component has at most one turn. With $`m`$ the minimum on the component, possibly at a cut endpoint, integration on a monotone leg gives

```math
 D^2\ge 2(R-m)(1-R-m).
```

This holds by the virial identity, also across isolated binaries. From $`m`$ up to any $`z\le a`$ on such a leg the cost is bounded by

```math
 \int_m^z\frac{dR}{\sqrt{2R(R-m)(1-R-m)}}
 \ \le\ \frac1{\sqrt2}\big(\log(z/m)+4\big).                    \tag{BD5}
```

Indeed $`(1-R-m)^{-1/2}\le1+4R`$ and the first integral without this factor equals $`\sqrt2\,\mathop{\mathrm{arcosh}}\nolimits\sqrt{z/m}`$. The correction before the factor $`1/\sqrt2`$ is at most $`8z`$.

Two points of radii $`m_1,m_2\le a`$ in different low components are separated by at least

```math
                   P-2m_1^{3/2}-2m_2^{3/2}.                   \tag{BD6}
```

To see this, let $`p`$ be the intervening maximum. On each ascending piece towards it, integrate to the next stationary point, and on the descending side from the preceding one. As in (N1), at radius $`R`$ the upper bound is $`D^2\le 2(p-R)(p+R-1)`$ on these pieces. Indeed any intermediate peak gives a nonnegative bound with that peak in place of $`p`$, and the quadratic then increases with the peak. There must be ascent and descent through all levels on the respective sides, so $`p\ge1-m_i`$ for each $`i`$. This last statement also follows by taking radii tending to the corresponding endpoint on the required pieces. The time on each side is bounded below by the integral from $`m_i`$ to $`p`$ in (N1). For $`p\ge1`$ that integral is at least $`P/2-2m_i^{3/2}`$ by (N1). For $`p<1`$ put $`q=1-p`$. Then

```math
 \int_q^p\frac{R\,dR}{\sqrt{2(p-R)(R-q)}}=\frac{\pi}{2\sqrt2}.
```

The missing portion up to $`m_i`$ costs at most $`2m_i^{3/2}`$ since $`p-R\ge1/2`$ there. This proves (BD6).

There are at most two low components in one block by (BD6). One component costs at most $`\sqrt2\log(a/b)+O(1)`$ by (BD5). In the two-component case take their actual minima $`m_1,m_2`$ on the clipped block, and put $`M=\max(m_1,m_2)`$. The two legs between the minima cost at most

```math
       \frac1{\sqrt2}\left(\log(a/m_1)+\log(a/m_2)\right)+O(1)
```

below $`a`$. The two end pieces *outside* these minima have total duration at most $`4M^{3/2}`$ by (BD6). Their portion above $`M`$ costs at most 4. Below $`M`$ there is at most one leg apiece, costing together at most

```math
       \frac1{\sqrt2}\left(\log(M/m_1)+\log(M/m_2)\right)+O(1).
```

Adding and cancelling gives $`\sqrt2\log(a/\min(m_1,m_2))+O(1)`$. This is why cutting a block across two different minima cannot double the coefficient. Using $`b=j^2/(2A)`$ and adding the $`k`$ full blocks and the remainder proves (BD1) at negative energy.

At nonnegative energy $`R^2`$ is strictly convex. Use $`a=a(S)/4`$ and the same low estimate with $`1-R-m`$ replaced by one. If $`a=S^{2/3}/4`$ the high portion has cost at most 8. Otherwise $`(R^2)''\ge4e>0`$ gives duration at most $`2z/\sqrt{2e}`$ below any radius $`z`$, by integrating on either side of a minimum. Sum over $`2^i a\le R<2^{i+1}a`$ for $`i\ge0`$ to get a constant since $`ea=1/4`$. If the second entry of (BD4) is smaller, $`ej^2>2A`$ and $`b\ge1/e`$. The logarithm contributes nothing in that case.

For (BD2), take the rotating equilateral solution at the given energy. It obeys $`D^2=2eR^2+2R-j^2`$, with minimum $`m`$ and period $`P`$ in the elliptic case. Put the minimum at the center of the remainder block if $`h>0`$. Consider either this remainder or a whole period of duration $`u`$, shifting the start of an integral over a whole period freely. It suffices to treat $`j^2<a(u)/32`$. Then $`m\le j^2`$. Up to $`z=a(u)/16`$ we have $`D^2=2(R-m)(1+e(R+m))\ge R-m`$, so the time to reach $`z`$ from $`m`$ is at most $`2z^{3/2}<u/2`$. On each side the cost is at least

```math
  \int_m^z\frac{dR}{\sqrt2 R\sqrt{1+e_+R}}
      \ge \frac1{\sqrt2}\log(z/m)-1 .
```

This proves (BD2), including the freedom to prescribe either direction of rotation. $`\square`$

## Necessary velocity precision through many periods

The integral comparison does not by itself establish a lower bound on information. An exact homographic orbit is easy to describe. The next construction uses a second velocity and gives a lower bound even for just one pair-gap query.

Use physical units again. Fix any positive masses and gravity, and use

```math
  \beta=\frac{27\sum_{i < j}m_i m_j}{(\sum m_i)^2},\qquad
  \alpha_s=\sqrt{13+4\sqrt{9-\beta}},\quad
  \alpha_w=\sqrt{13-4\sqrt{9-\beta}},\quad
  \bar\alpha=(\alpha_s+\alpha_w)/2.
```

Thus $`\alpha_s,\alpha_w`$ are $`4\gamma_i-1`$ in decreasing order in (AD1). Write $`\alpha=\alpha_s`$ except that at $`\beta=6`$ take $`\alpha=\bar\alpha=2\sqrt3`$. Put

```math
 q_i=e_i-\frac{\sum m_l e_l}{\sum m_l},\qquad N=(1,1,1),\qquad
 I_0=\sum m_i |q_i|^2,\qquad E=\frac{c^2 I_0}{2}-\frac{\kappa}{\sqrt{I_0}} .
```

Here the $`e_i`$ are the three coordinate vectors, and $`c>0`$ is any fixed rational making $`E<0`$. The common Kepler period is $`T=2\pi\kappa/(2|E|)^{3/2}`$. For $`s=2^{-\ell}`$ put

```math
 u=-\frac{1-3s^2}{1+3s^2},\qquad \omega=\frac{2s}{1+3s^2}.
```

Let $`W`$ vary in the two-dimensional plane of centered velocity triples in $`N^\perp`$ that are mass-orthogonal to both $`q`$ and $`N\times q`$. Set $`d^2=\sum m_i|W_i|^2/I_0`$. Use the initial velocities

```math
 V_i(W)=c\left(u\frac{1-d^2}{1+d^2}q_i
     +\omega\, N\times q_i+\frac{2u}{1+d^2}W_i\right).          \tag{BD7}
```

All have energy $`E`$ and exactly the same angular momentum vector $`c\omega I_0 N`$. Its norm $`J`$ satisfies $`J\asymp 2^{-\ell}`$.

**Proposed theorem BD, precision assertion.** For every sufficiently large $`\ell`$, every integer $`K\ge1`$ and all sufficiently large target precisions $`n`$, there is a choice of $`W`$ for which the following hold. All constants and thresholds are independent of $`\ell,K,n`$.

* Compared with $`V(0)`$, the largest coordinate change is at most

```math
                      2^{-n-\alpha K\ell+O(K)} .              \tag{BD8}
```

* At a common dyadic time $`H_K`$ within a fixed small constant of $`KT`$, at least one labeled pair gap differs by more than $`8\cdot 2^{-n}`$. The time can be chosen with $`O(1+\log(1+K))`$ bits, independently of $`\ell,n`$.
* Both solutions make exactly $`K`$ size minima up to that time. At each, $`R\asymp J^2`$. Throughout, all three gaps are between fixed positive multiples of $`R`$. Thus there are no collisions.
* If the masses are rational, both sets of positions and velocities can be rational with $`O(n+K\ell)`$ bits. For equal masses one can take $`W_i=\delta\, S_{12}q_i`$, where $`S_{12}`$ swaps the first two Cartesian components, with a positive dyadic $`\delta`$ satisfying $`-\log_2\delta=n+\sqrt{13}\,K\ell+O(K)`$.

Thus a velocity oracle giving dyadic approximations of requested absolute accuracy can force a query to at least $`n+\alpha K\ell-O(K)`$ binary places. Indeed replies at coarser accuracies can be chosen identical by rounding midpoints, even with the positions, energy and angular momentum supplied separately. All three positions to error $`2^{-n}`$ would determine each gap to error $`2^{1-n}`$. This proves the joint order $`\Theta(n+K\ell)`$ in the worst case by (BD3) at these bounded initial scales. It gives no lower bound for algorithms exploiting exact rational strings, and it does not identify the best linear constant for an arbitrary orbit.

### One return with two prescribed ends

Use the inward section $`R=\sqrt{I_0}`$ in the planar problem, at fixed energy and signed angular momentum, modulo rotations. Take coordinates consisting of shape and shape velocity, with the radial speed determined by the energy. Near the homography this is a smooth four-dimensional chart, also at zero spin. On the zero-spin section the sheet of collapses into the equilateral shape and the sheet of ejections from it meet transversely on the homothetic orbit. The outgoing sheet is followed over the maximum to the inward section. Projection to shape on either sheet has invertible derivative. Indeed a common tangent gives a shape variation on the radial solution satisfying

```math
 (R^2\dot z)^{\displaystyle\cdot}=\mathcal H z/R,\qquad
                       \mathcal H>0 ,
```

where $`\mathcal H`$ is the spherical Hessian at the equilateral point. Integrating against $`z`$ gives zero variation. The boundary terms vanish since at the collision end the shape and rescaled variation speed decay on the corresponding rest-point manifold. For a tangent in the kernel of shape projection, use this argument just up to the ordinary endpoint where $`z=0`$. A time shift has zero shape variation. This proves both claims, by the dimensions in (AU5).

Straighten the sheets simultaneously to $`y=0`$ and $`x=0`$, respectively, $`x,y\in\mathbb R^2`$. Continue these coordinates smoothly to small positive $`J`$, with origin at the rotating homography on the section. Fixed placement is now a graph $`x=P_0(y)`$ through zero with bounded slope, with $`W\mapsto y`$ a smooth uniformly nonsingular coordinate change near zero.

One return, from an inward section to the next by way of the small periapsis and the ordinary maximum, admits the following description on fixed small product balls:

```math
          y=F_J(x,\tilde y),\qquad
          \tilde x=G_J(x,\tilde y),\qquad
          \text{duration}=T_J(x,\tilde y).                     \tag{BD9}
```

Tildes refer to the next section. Both maps $`F_J,G_J`$ tend to zero in $`C^1`$, vanish at the origin and $`T_J(0,0)=T`$. The clocks have uniformly bounded first derivatives. The following estimates are also uniform:

```math
\begin{split}
 |\det D_2F_J| &\asymp J^{\alpha_s+\alpha_w},\\ \|(D_2F_J)^{-1}\|&\le C J^{-\alpha_s},\qquad
 \|D_2F_J\|\le C J^{\alpha_w}.
\end{split} \tag{BD10}
```

Here are details to check the use of the two-ended construction in AU. First transport the disks of fixed $`x`$ inwards, and those of fixed $`\tilde y`$ in *reversed* time over the maximum. Both families are transverse to the corresponding limiting sheet. At the small fixed radii of (AU4) they are graphs as in (AU9) with uniformly bounded derivatives. For the reference tangent this follows by decomposing into the two independent Hessian eigenmodes and taking late sections. The growing coefficients form an invertible matrix by transversality. Use ordinary smooth dependence on a smaller patch for the other disks. Prescribe the two transverse coordinates independently at each central cut. The integral contractions in AU apply on the two long halves, now with the disk labels as additional smooth parameters. In particular the right-end limits are independent of the disk labels, and the left-end limits on the chosen disks are the given sheet intersections. The four central equations have uniformly invertible derivative at the limiting match by (AD13). Taking the matched parameters gives (BD9) with the asserted $`C^1`$ limits. The clock bound follows by integrating the derivatives of $`R^{3/2}/|v|`$ in the log coordinate on the long halves, adding the $`O(J^3)`$ central clock and the smooth compact transports. The middle periapsis is nondegenerate and of order $`J^2`$, and the single ordinary maximum persists by transversality. The monotone parts and ordinary transports stay in a fixed neighborhood of the equilateral shape. These facts exclude any additional return or collision.

For the first line of (BD10) apply the determinant argument of (AU11) with the two disks just used. The forward derivative on the disk $`x`$ fixed, projected to $`\tilde y`$, is $`(D_2F_J)^{-1}`$. The final projection kills the transverse disk used in the reversed matching and is nonsingular on the limiting outgoing sheet. Hence its determinant has absolute value comparable to $`J^{-(\alpha_s+\alpha_w)}`$. The original four-dimensional forward variational matrices have norms at most $`C e^{\gamma_s l_-}`$ and $`C e^{(\gamma_s-1/2)l_+}`$, where $`\gamma_s=(1+\alpha_s)/4`$ and $`l_\pm=-2\log J+O(1)`$. This follows by subtracting the top growth rate and integrating the two exponentially localized errors of (AU11). Their product gives the first norm bound. In two dimensions the determinant gives the other one.

### The strongest transmission and its exception

For unequal masses with $`\beta\ne6`$, the limit of $`J^{\alpha_s}(D_2F_J)^{-1}`$ on the reference passage is a nonzero rank-one map with nonzero trace. Moreover the scaled matrices tend uniformly to continuous limits on a small product patch. To see the existence of a limit, apply the end-factor argument of (AU11) to the original four-space with the simple top growth rate on each half. At the reference motion choose the two coordinate axes of $`y`$ along the two Hessian modes in the outgoing sheet, with the first corresponding to the strong mode. The zero-spin ordinary transports respect that decomposition. The input projection to the strong coefficient and the final strong column give a map with only the first diagonal entry, provided the central strong-to-strong pairing is nonzero.

For this last check use [Hu and Wu, Proposition 3.1 and §8.1](https://arxiv.org/pdf/2612.03814#page=12). Their linear asymptotics identify the exceptional parameter. We include the algebra needed here. In (AU6) now put

```math
        a=(3+\sqrt{9-\beta})/2,\quad b_0=3-a,\quad
        \Delta=a-b_0,\qquad 4ab_0=\beta .
```

The same scalar construction (AU7) gives the strongest incoming column $`Y`$ with nonzero leading coefficient. Its reflected column at the opposite end pairs by

```math
 \mathscr W(Y,\bar Y)=-2\beta(\beta-6)u(\pi)u'(\pi).             \tag{BD11}
```

This follows by substitution at $`\pi`$, using $`u''=au/(1-\cos t)`$. Both scalar factors are positive. Pairing with the reflected column annihilates all but the strongest outgoing quotient. Indeed the complementary rates are strictly smaller than the strong rate, and the reflected column decays to order $`t_*^{2\gamma_s}`$ in the remaining anomaly $`t_*`$. Even after the derivative loss of one power their product tends to zero, by the strict gap. The complementary space can equivalently be defined by the weighted half-line argument in AU with an intermediate exponential weight. This proves the stated rank and trace. At equal masses the semisimple argument of (AU11) instead gives an invertible scaled limit. The next volume estimate works even at the cancellation in (BD11).

### Iteration and selection of the velocity

Given a graph $`x=P_i(y)`$ through zero with a common slope bound, solve

```math
       y=F_J(P_i(y),\tilde y)=:\Phi(y,\tilde y),\qquad
       y=\phi_i(\tilde y),\quad
       P_{i+1}(\tilde y)=G_J(P_i(\phi_i(\tilde y)),\tilde y).
```

On a sufficiently small common ball this is a contraction in $`y`$ since $`\|D_1F_J\|=o(1)`$. The graph slopes after the first step are uniformly $`o(1)`$. Take the $`y`$ ball small enough to fit also the possibly larger initial slope. Then

```math
  D\phi_i=(1-D_1F_J\,DP_i)^{-1}D_2F_J,\qquad
  \|D\phi_i\|\le C J^{\alpha_w},\qquad
  \|(D\phi_i)^{-1}\|\le C J^{-\alpha_s}.                        \tag{BD12}
```

The maps are injective by uniqueness of the return on the specified branch, since the initial graph fixes $`x`$ too. Their composition from $`y_K`$ back to $`W`$ is a diffeomorphism onto its image. On every centered ball of radius $`r`$ in this patch its image has area between

```math
    c_1^K r^2 J^{2\bar\alpha K}
       \quad\text{and}\quad C_1^K r^2 J^{2\bar\alpha K}          \tag{BD13}
```

by (BD10) and change of variables. Constants absorb the initial chart. Area is measured in any fixed linear coordinates of the velocity plane.

For each such ball at least one boundary point has distance at most $`C_2^K r J^{\bar\alpha K}`$ from the origin in the velocity plane, since the image contains the open ball up to its nearest boundary. This suffices at $`\beta=6`$ and at equal masses. At equal masses (BD12) also gives that upper bound at *every* boundary point, and we may follow any prescribed ray out to its first boundary.

For unequal masses with $`\beta\ne6`$ one can use the stronger exponent $`\alpha_s`$. The matrices $`J^{\alpha_s}(D\phi_i)^{-1}`$ are uniformly close to the same nonzero first diagonal entry with all other entries zero, by (BD11)–(BD12), on shrinking the fixed patch and then taking $`J`$ small. Thus the cone $`|v_2|\le |v_1|/2`$ maps into itself, with first component in absolute value multiplied by at least $`c_2 J^{-\alpha_s}`$ under the unscaled forward derivative. Take a fixed straight ray in $`W`$ whose derivative in the $`y_0`$ coordinates lies strictly in the cone at the origin and $`J=0`$. This remains true on the short portion used here. Follow the ray to its first image boundary. The first component of the final $`y_K`$ has derivative of constant sign along the ray, of magnitude at least $`c_3^K J^{-\alpha_s K}`$. Integrating proves an upper bound $`C_3^K r J^{\alpha_s K}`$ for the distance to the boundary. One may take a rational ray in a rational plane.

Take the selected boundary point first with radius $`3r/4`$. There is room to perturb it in $`W`$ by $`c_4^K r J^{\alpha_s K}`$ while keeping $`r/2\le |y_K|\le r`$. Indeed integrate the forward derivative bound in (BD12) along a segment up to its first possible contact with either boundary. This also proves the matching lower bound on the distance to zero. When the masses are rational the linear equations defining the $`W`$ plane have a rational basis. Rounding its two coefficients to dyadics within this margin uses $`O(n+K\ell)`$ bits for $`r`$ a fixed multiple of $`2^{-n}`$. The equal-mass ray in the assertion belongs to the plane since the indicated reflection is trace free on $`N^\perp`$ and orthogonal to the skew rotation in the isotropic mass metric of the triangle. There the same rounding uses a single positive dyadic.

On the final section the shape differs from the reference by at least $`c_5 r`$, by invertibility on the outgoing sheet and $`\|DP_K\|=o(1)`$. At all earlier sections $`|y_i|\le (C J^{\alpha_w})^{K-i}r`$, and $`|x_i|\le C|y_i|`$. Summing the clock bound in (BD9) therefore gives total duration $`KT+O(r)`$ with **no factor $`K`$** on the error. During a fixed short time on either side of the final section the perturbed shape speed is $`O(r)`$, by ordinary smooth dependence and constancy of homographic shape. Choose the common dyadic $`H_K`$ sufficiently close to $`KT`$ and then $`r`$ sufficiently small. It still sees a shape difference at least $`c_5r/2`$ and the same count of minima. Normalized squared gap ratios determine the shape smoothly near the equilateral point in this hemisphere, and size stays bounded above and away from zero here. Thus some labeled gap differs by at least $`c_6r`$. Taking $`r`$ a sufficiently large constant times $`2^{-n}`$ proves (BD8) and the remaining assertions. $`\square`$

## Two finite tests at a common physical time

The following tests are direct enclosures, independent of any unknown large-$`\ell`$ threshold in (BD8). Take $`m_i=G=c=1`$ in (BD7), so $`E=1-3/\sqrt2`$, $`I_0=2`$, $`\kappa=3`$, and $`J^2=48s^2/(1+3s^2)^2`$. Use the indicated reflection shear $`W_i=\delta S_{12}q_i`$ and compare with $`\delta=0`$.

| Passes | $`s`$ | $`\delta`$ | $`2^{24}H_K`$ | Range for every $`10^7 R_{\min}`$ |
|:--|:--|:--|:--|:--|
| 7 | $`2^{-8}`$ | $`2^{-206}`$ | $`659142801`$ | $`(1215,1225)`$ |
| 10 | $`2^{-10}`$ | $`2^{-363}`$ | $`941632573`$ | $`(76.0,76.6)`$ |

The zero-shear motion always has equal sides. At $`H_K`$ the sheared motions have the following side lengths. Each entry is a **lower endpoint**, with $`10^{-12}`$ to be added for an upper endpoint.

| Size minima | $`r_{12}`$ | $`r_{13}`$ | $`r_{23}`$ | Largest initial speed-component change, approximate |
|:--|--:|--:|--:|--:|
| 7 | 1.427593557506 | 1.407515112873 | 1.407510653230 | $`1.2964\cdot 10^{-62}`$ |
| 10 | 1.434996124593 | 1.403798187620 | 1.403795297198 | $`7.0966\cdot 10^{-110}`$ |

The ten-pass example separates two sides by over $`0.031`$ despite over a hundred decimal places of initial agreement on a unit scale. These minima of the size of the whole system are a different test from the seven individual pair minima of the $`(3,4,5)`$ encounter problem.

### How to verify the two predictions

The check (`verify_repeated_turns.py`) computes the two exact rational Cartesian states, their kinetic energies, spins and velocity differences. The Kepler eccentricity is $`\sqrt{1+2EJ^2/9}`$. Each observation is less than $`10^{-7}`$ before the indicated whole number of periods. The radial reference comes in from above $`2`$ to $`\sqrt2`$ at the end of each period, taking over $`1/10`$ by the energy speed bound on that interval. Thus the reference has exactly the stated count.

In the first calculation (`repeated_turns.py`), use length $`\sqrt2`$ and time $`t_0=\sqrt{\sqrt2/3}`$ as units. Gravity is then $`1/6`$ and energy $`-1/2+\sqrt2/6`$. Use (AW2) adding $`a^2\sqrt2/6`$ to $`v'`$. Put $`u_d=u(1-\delta^2)/(1+\delta^2)`$ and $`u_s=2u\delta/(1+\delta^2)`$. The initial shape is the north pole, $`w=(-2u_s t_0,0,0)`$, $`v=u_d t_0`$, $`a=d_i=1`$ and $`b=\sqrt3\omega t_0`$. These relations follow from the action of the reflection on the two Jacobi columns, negating the first and fixing the second. The check independently differentiates all three squared gaps twice from the Cartesian forces. Integrate from zero to rescaled time $`179`$ or $`311`$ with the signed remainder method of AY. Use 314 and 471 fractional bits and degrees 72 and 110, respectively, step at most $`1/10`$. Use a separate short final panel for physical-time bisection. The higher-resolution tests use 362 and 519 bits, degrees 86 and 124 and step at most $`1/13`$.

Every cell must have $`a>0`$ and $`0<d_i<1.03`$. Cover each possible zero of $`v`$ by consecutive cells with uniform strict derivative of the required sign, bracketed by opposite signs. Both end states have strictly negative $`v`$, and the last possible turn precedes the observation. The interval calculation for each small-radius minimum uses $`\sqrt2\,a^2`$. For the physical time cut, an uncertain clock comparison is permitted only with a lower bound on $`t_0a^3`$ giving a rigorously enlarged final bracket. Read out $`\sqrt2\,a^2/d_i`$ on that bracket. All six resulting intervals have width below $`10^{-13}`$. A linearized propagation may be used to propose the shear exponents, but enters none of these checks.

The **--spatial** option launches a second calculation directly from the Cartesian inputs. It uses the simultaneous spatial regularization with its own time variable and polynomial graph. It receives no normalized solution or event times. For seven passages this uses degree 120, 556 fractional bits and 756 steps in blocks of 42. For ten passages it uses degree 166, 768 fractional bits and 1,288 steps in blocks of 46. The three final gap intervals in each test lie strictly inside the first calculation's enclosures with maximum widths below $`2.1\cdot10^{-31}`$ and $`4.4\cdot10^{-31}`$, respectively. The symbolic calculation (`verify_spin_matching.py`) separately verifies (BD11) for arbitrary masses, with a reversed-sign control.
