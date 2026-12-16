# Probabilities when collapse velocities merge

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [K · How the number of launches changes](collapse_count.md)
* [O · Evaluating at a possible final instant](endpoint_evaluation.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AG · Following the smallest size reached so far](closest_record.md)
* [AH · Final average velocities and pair energy](escape_observables.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)

</details>

This section concerns nonnegative centered energy, fixed positive masses and gravity, and a fixed labelled noncollinear starting triangle. Continue through isolated binaries. Use the three sampling spheres of Theorem AD and a continuous density strictly positive in a neighborhood of the entire set of collapsing velocities. The input velocities can have correlations. Put $`M=\min\sqrt I`$ and let $`B_i`$ be the final binding of pair $`i`$ as in (AH1). Put $`B=\sum B_i`$. The values of binding on exact collapses are immaterial.

## A general law

**Theorem AN.** There exist $`C>0`$, $`\alpha>0`$, $`\beta\in\mathbb Q`$ and an integer $`l\ge0`$ such that, writing $`S=\log(1/\epsilon)`$,

```math
       \Pr(M\le\epsilon)\ \sim\ C\,\epsilon^\alpha S^\beta(\log S)^l .           \tag{AN1}
```

The exponent $`\alpha`$ belongs to the rational span of the growth rates $`(\gamma_1,\gamma_2,1/2,\ldots,1/2)`$ in (AD4). There are $`j`$ copies of $`1/2`$. It satisfies $`\alpha\le\Lambda`$ from (AD1). The exponents are independent of the density. If no growth rate is the sum of two growth rates, $`\beta`$ is a nonnegative integer and $`l=0`$.

Conditionally on $`M\le\epsilon`$, the joint distribution of

```math
                       M/\epsilon,\quad (M B_i)_{i=1}^3
```

converges to the product of the law with distribution function $`x^\alpha`$ on $`[0,1]`$ and a compactly supported law $`\mathcal L`$. Also,

```math
 \lim_{\epsilon\downarrow0}
       \frac{\Pr(B_i\ge1/\epsilon)}{\Pr(M\le\epsilon)}
        =\int z_i^\alpha\,d\mathcal L(z),                      \tag{AN2}
```

and the same formula holds for $`B`$ using the sum of the $`z_i`$. The right sides are allowed to vanish. At singular placements we allow $`\mathcal L`$ to depend on the starting density. This result needs neither a finite fiber nor a nonsingular velocity differential.

**Theorem AN.1.** With equal masses and spin fixed at zero, each ordinary fold contributes the power

```math
                \alpha_{\rm fold}=\frac{3(1+\sqrt{13})}{8}
                         \simeq 1.7271                           \tag{AN3}
```

with no logarithm, for both $`M\le\epsilon`$ and $`B\ge1/\epsilon`$. This is a local statement for a positive density at the fold. At every merging height $`H_j`$ of Theorem K these are also the full-sphere powers. Off these heights in that family both powers are $`(1+\sqrt{13})/2\simeq2.3028`$. In particular the final binding has **finite mean and infinite variance** at the merging heights, and finite variance between them. The initial triangle and energy can be known exactly in this statement. The sampling is over the two-dimensional sphere of zero-spin velocities.

For the general theorem we will replace the nonlinear near-collision passage by analytic functions on the fixed **starting** sphere and an explicit family of rescalings. We then study volumes under these rescalings. The nonlinear continuation after the passage is retained in the limiting distribution.

## A finite change of variables

Use a late ordinary incoming section of fixed radius $`r_0`$ through a neighborhood of any collapsing launch, as in Theorem J. The variables $`(x,h,k)`$ of (AD4) depend analytically on the starting velocity $`p`$, without assuming transversality. Denote the stable variables $`(x,k)`$ by $`y`$. Group the unstable variables by distinct weights $`w_i`$ equal to their growth rates. Below, components indexed by $`i`$ may be blocks. All weights satisfy

```math
                 1/2\le w_i<3/2 .
```

There is a real analytic change of the unstable coordinates, invertible near the origin and preserving their common zero, in which the equations have the form

```math
 \begin{split}
 y'&=-A_0 y+O((|y|+|u|)^2),\\ u_i'&=w_i u_i+N_i(u)+R_i(y,u),\\ N_i(u)&=\sum_{w_j+w_k=w_i}N_{ijk}[u_j,u_k],\\ |R_i(y,u)|&\le C\,n(u)^{w_i+\delta},
              \qquad n(u)=\max_i |u_i|^{1/w_i}.
 \end{split} \tag{AN4}
```

Here $`A_0>0`$, the $`N_{ijk}`$ are constant bilinear forms, $`\delta>0`$ is fixed and the estimate is uniform in small $`y`$. The prime is $`d/ds`$ with $`s=\log(r_0/r)`$. The change is tangent to identity at the equilibrium. It is important that coefficients depending on the stable variables have been treated even when the initial stable coordinates are nonzero.

To prove (AN4), first write the linear equation normal to the stable graph over $`y' = f_0(y)`$, the equation at $`h=0`$. It is $`h'=(L+C(y))h`$, $`L=\mathop{\mathrm{diag}}\nolimits(w_i)`$, $`C(0)=0`$. For each split at a strict gap between weights there is an invariant analytic graph from the slower to the faster coordinates. Here are elementary details. A matrix $`P`$ for the graph satisfies

```math
  D P\, f_0=L_f P-P L_s+
           C_{fs}+C_{ff}P-P C_{ss}-P C_{sf}P .
```

The subscripts $`f,s`$ mean fast and slow. If the last four terms are $`G(y,P)`$, solve by iteration

```math
 P(y)=-\int_0^\infty e^{-L_f t}
                  G(y(t),P(y(t)))e^{L_s t}\,dt .
```

On a small complex ball the stable orbit stays inside and decays exponentially, by the diagonal stable linear part and the quadratic remainder. On bounded analytic matrix functions the displayed formula contracts on a small closed ball, by the positive gap and smallness of $`C`$. Translation in $`t`$ gives the differential equation. These graphs are nested. In each split the solutions in the graph grow at most at the largest slow rate times a constant, by the integrable perturbation on the stable orbit. The defect off the graph grows at least at the smallest fast rate times a positive constant, by its homogeneous equation. This characterizes membership by any intermediate growth cutoff.

Choose analytic bases respecting the resulting flag, equal to the coordinate bases at zero. For example project each successive coordinate block into its graph over all blocks up through that one, setting earlier coordinates to zero. The linear equation is now block upper triangular in increasing order. On a diagonal block $`w_i I+C_i(y)`$ absorb $`C_i`$ by multiplying that coordinate by $`\lim_{t\to\infty}e^{-w_i t}U_i(t,y)`$, where $`U_i`$ is its fundamental matrix starting at identity along the stable orbit. The limit and inverse exist analytically by exponential decay and uniform convergence on a small complex ball. The cocycle identity removes the perturbation. These linear coordinate changes depend on $`y`$. Their use in the full equation leaves additional analytic terms of at least second order in the unstable variables.

Write $`L+D(y)`$ for the resulting linear part with $`D`$ strictly block upper triangular, $`D(0)=0`$, and $`B(y)`$ for the quadratic part. Make the change $`u=h+Q(y)[h,h]`$ in these new coordinates. On each quadratic component of input weight $`w_j+w_k\le w_i`$, the coefficient after the change is

```math
 B_{ijk}+D_y Q_{ijk}\, f_0
         -(w_i-w_j-w_k)Q_{ijk}+\mathcal D_{ijk}(y)Q .
```

The last term is linear in $`Q`$ with coefficients $`O(|y|)`$, from the off-diagonal blocks. Set the other $`Q`$ entries to zero. Prescribe the displayed coefficient to be zero for a strict inequality and $`B_{ijk}(0)`$ for equality. For gap $`d=w_i-w_j-w_k`$ solve by integrating

```math
 Q_{ijk}(y)=\int_0^\infty e^{-dt}
    \big[B_{ijk}(y(t))-{\bf1}_{d=0} B_{ijk}(0)
                                +\mathcal D_{ijk}(y(t))Q(y(t))\big]dt .
```

This too is a contraction on bounded analytic functions on a small ball. At $`d=0`$ the constant term cancels, and every coupling decays along $`y(t)`$. This proves the claim for all terms of degree at most two. Higher degrees have weight at least $`3/2`$, strictly above every $`w_i`$. The finite strict gaps and absolute analytic convergence imply (AN4), also for the bounds obtained by differentiating with respect to $`y`$ or by removing one weight for an unstable derivative. Equivalently, on bounded $`A`$ and $`t\le0`$ one can substitute $`u_i=e^{w_i t} A_i`$ in the residuals and use the same bounds with their derivatives in $`A`$.

## A rescaling that includes quadratic resonances

No variable with nonzero $`N_i`$ can enter any $`N_j`$. Its weight would be at least one and the next sum at least $`3/2`$. Thus the truncated unstable equations in (AN4) have the exact group

```math
       (\Psi_t A)_i=e^{w_i t}\,[A_i+t N_i(A)] .                \tag{AN5}
```

Let $`u(p)`$ denote the analytic unstable coordinates **at entry**, and define $`A_S(p)=\Psi_S u(p)`$.

We record three consequences of (AN4). On a small closed patch of velocities as above,

1. $`A_S(p)`$ stays in a fixed bounded set whenever $`M(p)\le C_0 e^{-S}`$, for each fixed $`C_0`$.
2. If $`A_S(p)`$ tends to a finite $`A`$ as $`S\to\infty`$, then

```math
 e^S M(p)\longrightarrow r_0\,m(A),\qquad
 e^{-S} B_i(p)\longrightarrow r_0^{-1} b_i(A)
                                      \quad(A\ne0).             \tag{AN6}
```

The first limit also holds at $`A=0`$ with $`m(0)=0`$. These limits are uniform on compact sets of the rescaled arguments, excluding zero for the second limit.
3. The function $`m`$ is continuous and proper, positive off zero. On that punctured space $`b_i`$ are continuous and nonnegative, $`m b_i`$ are bounded, and

```math
                m(\Psi_t A)=e^t m(A),\qquad
                b_i(\Psi_t A)=e^{-t} b_i(A).                    \tag{AN7}
```

To prove these facts, put $`s=S+t`$ and $`a(t)=\Psi_{-t}u(S+t)`$. Then $`a(-S)=A_S`$ and, exactly,

```math
                  a'(t)=D\Psi_{-t}(u)\,R(y,u).
```

For $`t\le0`$ and $`n(a)\le H\le1`$ the right-hand side in component $`i`$ has bound

```math
         C H^{w_i+\delta}(1+|t|)^C e^{\delta t}.               \tag{AN8}
```

Indeed $`u=\Psi_t a`$, so each component is bounded by $`C H^{w_i}(1+|t|)e^{w_i t}`$. The second term of $`D\Psi_{-t}`$ multiplies a residual by one component of complementary weight and by $`t`$. This gives the same estimate after a polynomial factor. On any larger bounded set of $`a`$ with $`t`$ sufficiently negative, the integrable bound without $`H`$ applies, also to derivatives in $`(a,y)`$ by (AN4).

First set $`S`$ temporarily equal to the exit time $`L`$ in $`s`$, using a sufficiently small fixed sphere in the original $`h`$ coordinates. Then $`u(L)=a(0)`$ is small and separated from zero uniformly. Integrate (AN8) backwards, with $`H=2n(a(0))`$. The correction in each component is at most $`C H^{w_i+\delta}`$, strictly within the bootstrap margin for sufficiently small exit sphere. Thus $`A_L`$ lies in a fixed compact set away from zero. By (AD9), $`M\asymp e^{-L}`$ with constants uniform over this initial patch. If $`M\le C_0 e^{-S}`$ then $`S-L`$ is bounded above. The identity $`A_S=\Psi_{S-L}A_L`$ proves the first assertion. The exact collapsing inputs have $`A_S=0`$.

For $`A_S`$ in a bounded set, use (AN8) forward from $`-S`$ to a fixed sufficiently negative $`b`$. There is ample slack to keep $`a(t)`$ bounded and $`u`$ small, by integrability on this tail. The stable equation keeps $`y`$ small by contraction. As $`S\to\infty`$ and $`A_S\to A`$, the translated solution converges on compact subintervals of $`(-\infty,b]`$ to the unique small solution there with $`a(-\infty)=A`$ and bounded $`y`$. For detail, integrate the $`a`$ equation from $`-\infty`$ and the stable equation with its contracting kernel from $`-\infty`$. The first integral has arbitrarily small Lipschitz constant by (AN8) on the chosen tail. In the second one the nonlinear Lipschitz constant can be made small by the chart radius, and $`D_a\Psi_t`$ is bounded and tends to zero. These equations contract on a ball around $`(A,0)`$, uniformly for $`A`$ in the fixed bounded set. Compactness on translated intervals gives the claimed convergence, since all limits solve these integral equations. In particular the limiting $`k`$ is zero. This argument gives continuous dependence on $`A`$.

When $`A\ne0`$ the limiting solution is off the stable graph at every finite time. Normalize at $`b`$ and take its future minimum and binding, multiplied respectively by $`e^{-b}`$ and $`e^b`$, as $`m(A)`$ and $`b_i(A)`$. The minimum is positive by (S3) and the nonzero mismatch. The continuity proof in Theorem AD and similarity give (AN6). If $`A=0`$, the limit is the equilibrium. Continuous dependence extends the convergence to any fixed later $`t`$, so the scaled minimum is at most $`r_0 e^{-t}`$ in the limit for every such $`t`$. This proves the first limit at zero. Shifting the argument of the limiting trajectory by $`t`$ changes the incoming amplitude to $`\Psi_t A`$, proving (AN7). For each $`A\ne0`$ one can move it to a fixed Euclidean unit sphere by (AN5), using the limits at both infinite ends of the parameter. On that compact sphere $`m`$ has a positive lower and finite upper bound and every $`b_i`$ is bounded. The images of the sphere under $`\Psi_t`$ tend uniformly to zero as $`t\to-\infty`$ and escape compact sets uniformly as $`t\to+\infty`$, the latter by applying the inverse map. This proves properness, continuity at zero and the product bound.

## The distribution of the incoming amplitudes

We use [Cluckers and Miller, Theorems 1.3 and 2.4](https://arxiv.org/pdf/0911.4373). The first gives stability of constructible functions under integration. The second is subanalytic preparation, with its definition of strong units immediately preceding it. We spell out how the dependence on the real growth rates enters the argument.

**Volume observation.** Let $`p`$ range over a fixed compact box in a Euclidean chart, and $`u`$ be analytic on a neighborhood of the box. The integral of any polynomial in $`(p,A_S(p))`$ on the part where $`A_S(p)`$ belongs to a bounded semialgebraic set is either eventually zero or equivalent to

```math
                  c\,e^{-\alpha S} S^\beta(\log S)^l
```

with $`c\ne0`$, $`\alpha`$ in the rational span of the weights, $`\beta`$ rational, $`l`$ a nonnegative integer. In the absence of $`N`$, the factor involving $`S`$ reduces to a nonnegative integral power of $`S`$ alone.

Indeed with independent positive variables $`z_i=e^{-w_i S}`$ and $`q=1/S`$ the integrand including the indicator is globally subanalytic, by (AN5) and restriction of the entry functions to a compact box. Define it to be zero off the parameter domain or outside the box. Every integral exists. The integration theorem expresses the answer as a finite sum of products of globally subanalytic functions and logarithms of positive such functions. If $`N=0`$ omit $`q`$ altogether.

For precision about this substitution, put $`m_{a,b}=e^{-a S}S^b`$, with $`a`$ in the rational span of the weights and $`b`$ rational. Call a monomial small if it tends to zero. Globally subanalytic functions evaluated on these arguments are eventually zero or a monomial times a convergent real power series in finitely many small monomials, with nonzero constant term. Here is a verification.

* The asserted expressions are closed under products, reciprocal of a nonzero expression, positive rational roots on their domains, and addition. For addition first factor the larger leading monomial and include any strictly smaller ratio as an extra small variable. To handle cancellation in a power series group terms with equal monomial. Each group is finite, since generators with positive $`a`$ have bounded multiplicities at a given $`a`$, after which generators with $`a=0`$ have strictly negative $`b`$. The grouping is legitimate by absolute convergence. Retain one index for each nonzero sum. The series in these indices still converges near zero. In fact the total degrees of indices in any one group are within a fixed multiplicative factor of each other, by applying a linear functional $`K a-b`$ positive on the finite set of generators. The number of indices up to a given degree is polynomial in the degree. These facts preserve exponential coefficient bounds.
* Among the retained indices there are finitely many coordinatewise minimal ones, by the elementary ascending-chain property of monomial ideals. Split the series into finitely many series, each with one such index factored off, assigning overlaps once. Factor out the largest monomial among those indices and include the smaller ratios as new small variables. This gives a nonzero constant, or the original sum was identically zero. In particular all comparisons stabilize. Bounded expressions have limits, so analytic composition at those limits is allowed by the same operations.
* Induct on the number of arguments using the cited preparation theorem in the last variable. Each cylinder boundary is a function of fewer variables, so the curve eventually stays in one cylinder. On a graph use the lower-dimensional formula. On an open fiber the prepared function is a coefficient times a rational power of the absolute difference from a center, times a strong unit. This unit is analytic in bounded products of lower-dimensional coefficients and rational powers of that same difference, on a neighborhood of their limiting values. The preceding operations prove the assertion.

For a positive expression the logarithm consists of $`-aS+b\log S`$ and the logarithm of its analytic factor. A finite polynomial in $`\log S`$ with such coefficients has a leading term, by the same operations and comparison of its finitely many leading monomials. Without $`q`$, all initial $`b`$ are zero and only factors polynomial in $`S`$ enter via the logarithms. This proves the volume observation.

Take a small closed velocity coordinate box containing a zero of $`u`$ in its interior. Use ordinary Lebesgue volume for now, and set

```math
         \Theta(S)=|\{p\text{ in the box}: |A_S(p)|\le1\}|.
```

It is positive and has the asymptotic of the observation with $`\alpha>0`$. To see strict positivity of the exponent, the common zero set cannot have interior. It is locally analytic and closed on the velocity sphere by Theorem J and the angular momentum condition. An open part would therefore propagate across its relative boundary by analytic uniqueness, whereas outward velocities are excluded. At every zero a component has a nonvanishing derivative of some finite positive order along some line, uniformly on a small box in that direction. The volume where this component has modulus at most $`z`$ is $`O(z^{1/k})`$ there, for derivative order $`k`$. Indeed on any fiber with length measure $`l>0`$ in that sublevel set one can choose $`k+1`$ points of the set separated by $`l/(3k)`$, and the divided difference formula bounds the derivative at an intermediate point by $`C_k z/l^k`$. Use a finite cover and (AN5) backwards, giving $`|u|\le C(1+S)e^{-(\min w_i)S}`$ when $`|A_S|\le1`$. This also proves that exact collisions have probability zero.

Push forward $`dp/\Theta(S)`$ by $`p\mapsto(p,A_S(p))`$. These measures converge against continuous compactly supported functions to a nonzero Radon measure $`\mu`$ on the product of the closed box with amplitude space. Indeed on $`|A|\le R`$ their masses are uniformly bounded since $`\Psi_{-c}`$ sends this ball inside the unit ball for sufficiently large fixed $`c`$ and $`\Theta(S-c)/\Theta(S)\to e^{\alpha c}`$. The volume observation applied to polynomial moments on the bounded ball gives limits, as bounded ratios of functions with leading monomials. Polynomial approximation on each compact box times closed ball proves convergence of the stated integrals. A continuous cutoff equal to one on the unit ball proves nonvanishing. The support is over $`u(p)=0`$. In particular any continuous density or chart Jacobian can now be inserted.

By shifting $`S`$, the limit satisfies

```math
          \mu\{(p,A):(p,\Psi_c A)\in F\}
                               =e^{-\alpha c}\mu(F)             \tag{AN9}
```

for Borel sets $`F`$. Thus it gives zero mass to $`A=0`$. The measure of $`m\le x`$ is a positive constant times $`x^\alpha`$, by (AN7), properness and (AN9). There are no atoms on positive levels. Inserting a continuous nonnegative weight in $`p`$ preserves this scaling. Restrictions on $`(m b_i)_i`$ also preserve it, so this vector and $`m`$ are independent after conditioning on $`m\le x`$ and normalizing $`m`$ by $`x`$.

By the first assertion preceding (AN6), $`M\le\epsilon`$ lies in a fixed bounded amplitude ball. The same holds for $`B_i\ge1/\epsilon`$ since $`M B_i`$ is uniformly bounded by (AD9) on the near-collision neighborhoods and by continuity away from them. Apply (AN6) on compact annuli. The small ball about zero has arbitrarily small limiting mass, and the positive threshold levels for $`m`$ and $`b_i`$ have zero mass by scaling. Thus in the limit one uses $`r_0 m\le1`$ for the size event or $`b_i/r_0\ge1`$ for binding. The second event is $`r_0 m\le m b_i`$. Decomposing the measure in $`r_0 m`$ and the scaling-invariant vector $`(m b_i)_i`$ gives (AN2), also for the sum.

Finally cover the compact collision set by finitely many such boxes with interiors covering and choose a continuous partition of unity near the set. Use the largest asymptotic order among the unweighted $`\Theta`$ functions. Smaller orders disappear and equal orders add with constant factors after applying the partition and the true density. The leading constant for size is positive by using any full box of largest order as a lower bound and the assumed positivity near its zero set. Off the neighborhoods the events are absent for small $`\epsilon`$. The limiting product property survives this sum since every contributing radial law has the same exponent. The direct launch always contributes order $`\epsilon^\Lambda`$ by Theorem AD. This gives $`\alpha\le\Lambda`$ and proves Theorem AN. $`\square`$

A computational consequence is that $`\log^+(1/M)`$ has an exponentially decaying tail for every one of these fixed triangles. At fixed placement and energy all moments of the cost bound in (AH2) are therefore finite, with expectation polynomial in requested precision. This is an average over the specified velocity sphere. It supplies no numerical bound uniform over placements or densities.

## The law at a fold and its dependence on the placement

Work first at equal masses with zero spin. Write $`\gamma=(1+\sqrt{13})/4`$. The rescaling (AN5) is ordinary scalar dilation by $`e^{\gamma S}`$. A fold of the projection of the collision manifold onto placements gives a fold of the map from the two starting velocity coordinates to $`u`$. Indeed $`u=0`$ is a submersion equation in the full fixed-energy state by section transport. In local placement and velocity coordinates $`(q,p)`$ the vertical tangent kernel of the projection is the kernel of $`u_p`$. At rank one, differentiating $`u=0`$ twice on a curve tangent to this kernel and projecting modulo the image of $`u_p`$ identifies the two nonzero second derivative tests, since $`u_q`$ maps onto that quotient. This also proves the converse.

Choose linear amplitude coordinates and analytic velocity coordinates $`(x,y)`$ so that

```math
             u=(x,\ y^2+f(x)),\qquad f(0)=f'(0)=0 .
```

For detail, use one independent output as $`x`$ and subtract its linear multiple from the other output. Solve the critical point equation in the remaining input and translate to that point. The remainder is its squared displacement times a nonzero analytic factor. Set the sign and absorb the square root into $`y`$. Thus with $`x=\epsilon^\gamma a`$, $`y=\epsilon^{\gamma/2}b`$ the volume factor is $`\epsilon^{3\gamma/2}`$ and the limiting amplitude is $`(a,b^2)`$. On bounded amplitude balls the new variables remain bounded. Its pushforward from ordinary area has a positive density proportional to the inverse square root of the second coordinate on the positive half-plane. Boundary levels for size have measure zero by (AN7). This proves the local size exponent, including positivity.

For binding, at least one open set of amplitudes has positive limiting total binding by the isosceles escape in Theorem O. In the equal-mass shape tangent plane the cyclic relabelling acts by a rotation of order three, since the three infinitesimal squared lengths with sum zero are cyclically permuted. This action is the same on the two fastest amplitudes. Indeed they can be identified by their leading term at the equilibrium as in (AM4), because the change in (AN4) is tangent to identity and the unstable solution has stable components of quadratic order there. Permuting labels preserves the total binding. The three images of any nonzero amplitude span the plane and sum to zero. Thus the binding-positive set meets **every open half-plane through the origin**, including the half-plane selected by the fold. Scaling then gives positive limiting volume for the binding tail. Theorem K supplies exactly one fold and otherwise regular launches at each $`H_j`$, and only regular launches at the other heights in its interval. Theorem AD gives positive total-binding coefficients there. The moment assertions follow by integrating the tails. This proves Theorem AN.1. $`\square`$

One can also move the placement through the fold. Let $`d`$ be a smooth transverse placement parameter, zero at the fold and positive on the side losing two launches. Work with a smooth trivialization of the velocity spheres and a density continuous there, positive at the fold. The construction just given has the parameter-dependent form

```math
                 u=(x,\ y^2+f(x,d)),\qquad f_d(0,0)=c>0 .
```

The sign and nonvanishing follow from transversality. Denote by $`P_d`$ the contribution of a sufficiently small fixed neighborhood of the fold. When $`d/\epsilon^\gamma\to z`$ finite, we have

```math
 \frac{P_d(M\le\epsilon)}{\epsilon^{3\gamma/2}}\ \longrightarrow\ C_0\int_{\mathbb R^2}
      {\bf1}_{r_0 m(a,b^2+c z)\le1}\,da\,db ,\qquad C_0>0 .    \tag{AN10}
```

All amplitudes here use the indicated linear coordinates. Indeed the support stays bounded after rescaling, and the threshold has area zero by ordinary radial homogeneity of $`m`$ and absolute continuity of the image of $`(a,b)\mapsto(a,b^2+cz)`$. This proves (AN10) by dominated convergence. For large positive $`z`$ the right side vanishes by properness. As $`z\to-\infty`$ it is asymptotic to $`C_0`$ times the area of $`\{r_0 m\le1\}`$ divided by $`\sqrt{-cz}`$, by changing variables in the integral. On the side $`d>0`$ the smallest possible $`M`$ on a sufficiently small closed patch around the fold, with no other collision in the patch, satisfies

```math
       \min M\ \sim\ r_0\,d^{1/\gamma}
                      \min_{a\in\mathbb R,\ b\ge c} m(a,b) .
```

For this last limit use $`\epsilon=d^{1/\gamma}`$. The upper bound follows by testing fixed scaled coordinates. The reverse follows because all competitors within that upper bound have bounded scaled coordinates by (AN6) and the compactness assertion preceding it.

Two simple rules also cover many unequal-mass folds on the zero-spin sphere. Write $`w=\gamma_1<W=\gamma_2`$. If the rank-one image has a nonzero fast component and $`N=0`$, the local size exponent is $`W+w/2`$. Use the fast coordinate for $`x`$, subtract its slope in the slow coordinate, and note that this subtraction disappears in slow units. If the image lies in the slow axis and $`2w>W`$, the exponent is $`w+W/2`$. This time use the slow coordinate for $`x`$. The quadratic remainder $`f(x)`$ disappears in fast units. The proof in both cases is the same change of variables with different powers, and the limiting half-plane is invariant under the diagonal dilations. Without these extra hypotheses one can always use (AN1).

### Computing the power from the second derivatives

For a zero-spin fold at unequal masses there is a complete local rule. In the slow and fast coordinates of (AN4) write $`N=(0,\nu u_1^2)`$, so $`\nu=0`$ unless $`W=2w`$. Use small and large fixed boxes in rescaled amplitude as lower and upper tests for the size event, which is valid by (AN6), properness and continuity at zero. It suffices to find the order up to positive factors for each box. The volume observation then gives a leading equivalent, and (AN6) transfers it to $`M`$.

If the image line has a nonzero fast component, the order is $`\epsilon^{W+w/2}`$ even in resonance. To see this, write $`u_2=x,\ u_1=y^2+f(x)`$ after choosing the slow sign, without subtracting the slope. On the amplitude box $`|x|=O((1+S)\epsilon^W)=o(\epsilon^w)`$, $`\ |y|=O(\epsilon^{w/2})`$. The coordinate $`x+S\nu (y^2+f(x))^2`$ has derivative in $`x`$ uniformly close to one on this rectangle enlarged by fixed factors. Conversely on a smaller range of $`y`$ of that same order its values cover a fixed multiple of $`[-\epsilon^W,\epsilon^W]`$ within the slow constraint, taking the initial $`x`$ rectangle sufficiently large. This gives both bounds.

If the image line is slow, normalize by $`u_1=x,\ u_2=y^2+d x^2+O(x^3)`$ using the fast sign and changing $`\nu`$ accordingly. The conditions up to fixed factors become

```math
   |x|\le\epsilon^w,\qquad
   |y^2+(d+\nu S)x^2|\le\epsilon^W ,
```

since $`3w>W`$. The following are the size tail orders.

| Conditions | Order |
|---|---:|
| $`2w>W`$, or $`2w=W,\ \nu=0`$, or $`2w<W,\ d=0`$ | $`\epsilon^{w+W/2}`$ |
| $`2w<W,\ d>0`$ | $`\epsilon^W`$ |
| $`2w<W,\ d<0`$ | $`\epsilon^W S`$ |
| $`2w=W,\ \nu>0`$ | $`\epsilon^W S^{-1/2}`$ |
| $`2w=W,\ \nu<0`$ | $`\epsilon^W S^{-1/2}\log S`$ |

For proof let $`D=d+\nu S`$. If $`|D|\epsilon^{2w-W}`$ stays bounded, the rectangular bound in the first row is achieved on a fixed fraction. Otherwise use variables $`X=\sqrt{|D|}\epsilon^{-W/2}x`$, $`Y=\epsilon^{-W/2}y`$. The Jacobian contributes $`\epsilon^W/\sqrt{|D|}`$. For the positive sign the remaining area is of order one. For the negative sign it is of order $`\log(\sqrt{|D|}\epsilon^{w-W/2})`$ because at large $`|X|`$ the permitted $`Y`$ intervals have total length comparable to $`1/|X|`$. This proves the table. The rows are implications based on derivative tests. No realization of each sign by physical triangles is assumed.

There is also a consequence of adding spin at an equal-mass fold. Let $`j=1`$ or $`3`$. The weight-$`1/2`$ block $`z`$ is a submersion and its zero means precisely zero spin. Indeed in (AD4) the vertical mismatch is an invertible linear transform of spin depending on the state, by the full-rank inertia matrix. Its equation to first order along the stable graph is unforced by horizontal variations. In the flag construction one can keep the vertical coordinate as the first block, projecting to it unchanged, followed by the invertible diagonal normalization. No quadratic adjustment is called for at this lowest weight. The two horizontal coordinates have equal weight $`\gamma`$ and no resonance. Take $`z`$ as input coordinates, take one independent horizontal coordinate $`x`$ as another and reduce the final amplitude by the same quadratic argument to $`y^2+f(x,z)`$ up to sign. Here $`f(0,0)=f_x(0,0)=0`$ after a fixed horizontal shear. The volume in question has order

```math
 \left|\{ |z|\le\epsilon^{1/2},\quad |x|\le\epsilon^\gamma,
                      \quad |y^2+f(x,z)|\le\epsilon^\gamma\}\right| .
```

In particular it is $`O(\epsilon^{j/2+3\gamma/2})`$ since the admissible $`y`$ lengths are uniformly $`O(\epsilon^{\gamma/2})`$. Thus at all the equal-mass heights of Theorem K the binding has **finite variance** for both of the spheres allowing spin. For binding use (AN2) and the bound on $`M B`$. This distinction depends on how velocities are sampled.

For detail the full size order here takes only the following forms. Write $`f(0,z)=Lz+Q(z)+O(|z|^3)`$ and $`r=\mathop{\mathrm{rank}}\nolimits Q`$. All the terms involving $`x`$ in $`f`$ are $`o(\epsilon^\gamma)`$ on the indicated boxes.

* If $`L\ne0`$, the order is $`\epsilon^{j/2+2\gamma-1/4}`$. Use $`y=\epsilon^{1/4}Y`$ and $`z=\epsilon^{1/2}Z`$, then integrate in one $`Z`$ coordinate with derivative separated from zero after division by $`\epsilon^{1/2}`$. The slab width is of order $`\epsilon^{\gamma-1/2}`$ and a fixed open set of the other scaled coordinates crosses it.
* If $`L=0`$ and $`Q\ge0`$, the order is $`\epsilon^{j/2+3\gamma/2+r(\gamma-1)/2}`$. Scale $`y,z`$ by $`\epsilon^{1/2}`$. The remaining quadratic sublevel set has thickness of order $`\epsilon^{(\gamma-1)/2}`$ in each of $`1+r`$ constrained directions.
* If $`L=0`$ and $`Q`$ has a negative eigenvalue, the order is $`\epsilon^{j/2+2\gamma-1/2}`$, with an extra factor $`S`$ for $`r=1`$. After the same scaling the form in $`1+r`$ active variables is indefinite. On a spherical shell of radius $`R`$ above $`\epsilon^{(\gamma-1)/2}`$ the angular volume fraction has order $`\epsilon^{\gamma-1}/R^2`$ by the regular zero section on the unit sphere. Integrate in $`R`$ up to fixed constants. Inside that radius a small ball suffices, and the null coordinates are unrestricted up to fixed factors.

The omitted cubic error in the last two cases is negligible because $`\gamma<3/2`$. Each comparison holds for arbitrary fixed smaller and larger box factors, so the listed orders identify the powers in (AN1).

## A computed fold and the binary that survives it

At the exact first height $`H_1`$ in (K1) give the triangle an incoming shape speed $`w=\pm 2^{-p}`$, adjusting the radial component for **exact** zero energy. The reference $`w=0`$ is the fold launch. The base is one, the horizontal mass coordinate along it is $`r\cos\theta`$, the perpendicular one is $`r\sin\theta`$, and $`w=d\theta/d\tau`$ with $`dt=r^{3/2}d\tau`$. The height satisfies $`H=(\sqrt3/2)\tan\theta`$. Use the equal unit masses and $`G=1`$.

There is a deterministic comparison behind the test. At the fold the nearby meridian collapse curve in $`(H,w)`$ is

```math
 H=H_1-a w^2+O(w^3),\qquad
              a=-\frac{\sqrt3}{4\cos^2\theta\, V_\theta}>0
                       \quad\text{at the turn}.                 \tag{AN11}
```

Indeed $`\theta_\tau=w`$ and $`w_\tau=V_\theta`$ when $`w=0`$. Similarity restores base one and reversing the orbit changes only the sign of $`w`$ in this calculation. The mismatch $`u`$ restricted to the meridian vanishes on this curve and its height derivative is nonzero by the ordinary fold. Consequently at fixed $`H_1`$ it is $`w^2(a\,u_H+o(1))`$ and at height $`H_1+w^2`$ with zero kick it is $`w^2(u_H+o(1))`$. Since both weights equal $`\gamma`$, (AN6) gives

```math
  M(H_1,w)\sim C|w|^{2/\gamma},\qquad
   \frac{M(H_1,w)}{M(H_1+w^2,0)}\longrightarrow a^{1/\gamma}
                  \quad(C>0).                                 \tag{AN12}
```

The orientation of the incoming branch also identifies the limiting binary. The returning ejection arc to the first turn starts at $`\theta=-\pi/4`$. The side $`H>H_1`$ with zero kick lies outside its returning curve. The sign of its displacement at any fixed earlier section can be tracked in the phase plane. In incoming time the first integral gives $`v=-\sqrt{2V-w^2}`$ until the turn in radius. The shape equations in $`(\theta,w)`$ have vector $`(w,V_\theta-vw/2)`$. At $`(\theta(H_1),0)`$, the oriented area of this vector followed by the positive $`\theta`$ variation is $`-V_\theta>0`$. The area sign persists under finite transport by the flow. Near the negative pole the reference approaches from larger $`\theta`$ with $`w<0`$. Its tangent in these dynamics has negative first and positive second component and is asymptotic in direction to the stable eigenline. The growing eigenline has positive slope. Positive area therefore selects the growing branch toward **decreasing** angle. This is precisely the branch of Theorem O, with unbounded final scaled speed $`v`$. By the escape estimate in AD it has positive binding. Symmetry requires the bound pair to be the two base bodies. Hence $`M B`$ has a positive limit for both perturbations in (AN12).

### A second way to locate the first height

The [interval solver](../../checks/src/isosceles_turn.py) and verification (`verify_fold_law.py`) use the following procedure. To start the outgoing motion near $`+\pi/4`$, use $`x=1-\tan\theta`$, $`g=4-4x+2x^2`$. Before first alignment $`v=\sqrt r\,\dot r>0`$ is increasing, $`v(0)=\sqrt6`$ in this angle variable, and

```math
 (g v_x)^2+v^2=2V=2\sqrt{1-x+x^2/2}
                  \left(1+\frac{2}{\sqrt{1-3x/2+3x^2/4}}\right).
```

This follows from $`v_\tau=w^2/2`$ and $`x_\tau=-g w/2`$. Form a trial polynomial $`P`$ through degree $`n`$ with exact constant $`\sqrt6`$, zero linear term and positive quadratic coefficient. Match through degree $`n`$ by expansion, enclosing the coefficients outwards. With $`P_2`$ the quadratic coefficient, the divisor at each $`j\ge3`$ is $`2\sqrt6+64jP_2`$.

No convergence of this trial series is needed. On $`[0,x_0]`$, $`x_0=1/64`$, bound the modulus of the defect $`2V-P^2-(gP')^2`$ by $`D x^2`$. Sum the weighted absolute residual coefficients from degree two, adding the tail $`10(4x_0)^{n+1}/((1-4x_0)x_0^2)`$ for $`2V`$ after division by $`x_0^2`$. Both square roots are on analytic branches and $`|2V|<10`$ on the complex disk of radius $`1/4`$, by the triangle inequality. Check $`P>0`$ and $`gP'\ge qx`$ with $`q>1/2`$ by coefficients. The difference $`v-P`$ satisfies a scalar equation with damping $`(v+P)/(g^2(v_x+P'))>0`$ and forcing bounded by $`D x/q`$. Integrating from a positive lower cutoff and taking it to zero bounds $`|v(x_0)-P(x_0)|`$ by $`D x_0^2/(2q)`$. This selects the physical ejection by its positive root. Recover $`w`$ by energy with negative sign and integrate (K4) up to the first zero of $`w`$, verifying the preceding single line-up and the ordering of the two events. Reflect the negative turn to positive height. Degrees 80 and 90 of the trial and two subsequent meshes of widths $`1/24`$ and $`1/28`$ give overlapping intervals for $`H_1`$ near $`0.13314578028061025`$ with widths less than $`6.2\,10^{-88}`$ and $`2.6\,10^{-88}`$. This agrees at the quoted height precision of Theorem K with the separate action bracket construction there.

### Following the perturbation through an exact binary

Use $`s=\sin\theta`$, $`c=\cos\theta`$, $`z=c w`$, $`A=(1+2s^2)^{-1/2}`$ and $`l=\log(r(0)/r)`$. In a time element satisfying $`d\tau=c\,d\sigma`$, the equations are polynomial. With prime denoting $`d/d\sigma`$ they are

```math
\begin{split}
 s'&=cz,\quad c'=-s z,\quad A'=-2scz A^3,\quad l'=-vc,\\ z'&=-s/\sqrt2-4\sqrt2 s c A+s c v^2
                         -4\sqrt2 s c^3 A^3-c v z/2,\\ v'&=1/\sqrt2+2\sqrt2 c A-c v^2/2 .
\end{split}
```

Differentiate the definitions and substitute $`w^2=2V-v^2`$. At a binary $`c=z=0`$, $`|s|=1`$, $`c''=1/\sqrt2`$, so there is the returning quadratic gap and cubic physical clock. The equations agree there by analyticity with the regularized motion. The unique turn is the zero of $`v`$, which increases strictly on any nontrivial interval, with $`v'=1/\sqrt2`$ even at contact. Read $`M=r(0)e^{-l_*}`$ at that turn. On the tested angular changes the sign of $`z`$ reverses close to $`s=-1`$ before reaching the observed turn. In the outer sector $`\theta<-\pi/4`$, $`V_\theta<0`$ forbids a change from negative to positive $`w`$ at a regular zero. Thus a visit there with $`z>0`$ certifies a preceding base binary when coming from above. This last sign check is separate from the radius readout.

For a positive exterior height $`Y=\sqrt{3/2}\,r s`$ with $`\dot Y>0`$ and $`b_0=(\dot Y^2-6/Y)/3>0`$, let $`x_b=\sqrt2 r c`$ be the base. Then

```math
       \ddot Y=-3Y/(Y^2+x_b^2/4)^{3/2}\ge-3/Y^2 .
```

Thus the exterior escapes, $`b_0`$ never decreases and the instantaneous binding of the base by energy is at least $`b_0`$. Hence $`x_b\le1/b_0`$ forever. The base undergoes repeated binary collisions since between contacts $`\ddot x_b\le-2/x_b^2`$. There is no finite accumulation. From the same exterior equation, using $`1-(1+q)^{-3/2}\le3q/2`$ and integrating in $`Y`$, one obtains

```math
             b_0\le B\le b_0+\frac{1}{4b_0^2 Y^3}.             \tag{AN13}
```

Indeed the derivative of $`b_0`$ with respect to $`Y`$ is at most $`3x_b^2/(4Y^4)`$. The code uses units of $`M`$, computing $`M/r=e^{l-l_*}`$ and $`\dot Y\sqrt M=\sqrt{3M/(2r)}(s v+z)`$.

### Numerical bounds

The following values display the computed size to a few significant places. Every kick has a base contact on the incoming leg and the strict escape test (AN13) succeeds after the turn.

| $`p`$ | $`M(H_1,-2^{-p})`$ | $`M(H_1,+2^{-p})`$ |
|---:|---:|---:|
| 10 | $`1.4776431\,10^{-7}`$ | $`1.4697562\,10^{-7}`$ |
| 24 | $`7.0389639\,10^{-15}`$ | $`7.0389616\,10^{-15}`$ |
| 50 | $`1.7869996\,10^{-28}`$ | $`1.7869996\,10^{-28}`$ |
| 72 | $`5.6019317\,10^{-40}`$ | $`5.6019317\,10^{-40}`$ |

For $`p=72`$ each primary size interval has width below $`1.1\,10^{-71}`$, and

```math
         1.029\,10^{39} < B<1.030\,10^{39},\qquad
                  0.5767 < M B<0.5769 .
```

The normalized sizes $`2^{2p/\gamma}M`$ at $`p=50,72`$ all lie between $`0.02495135232000`$ and $`0.02495135232001`$. The primary mesh is $`1/32`$ with degree 65. The positive kicks at $`p=10,72`$ are repeated at $`1/36`$ with degree 66 and the separate height enclosure. On this mesh the ratio on the left of (AN12) minus $`a^{1/\gamma}`$ is between $`-4.0\,10^{-22}`$ and $`-3.9\,10^{-22}`$ at $`p=72`$, whereas its absolute value exceeds $`10^{-4}`$ at $`p=10`$. These are finite bounds on the comparisons. The limiting statements use the proof of (AN12).

For both signs at $`p=10,24`$ the verifier also builds the Cartesian state from the physical potential and the mass-orthogonal decomposition of the velocities. A separate integration with three spatial edge lifts and the minimum rule (AG5) intersects the meridian answer for $`M`$ and for the signed sine of the shape angle at minimum. It does not use the meridian equations to propagate. These checks concern the exact real starting height specified by the turning orbit. A fixed decimal approximation can leave the critical placement and change the asymptotic law.
