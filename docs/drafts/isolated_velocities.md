# Finitely many velocities near zero energy

[Subject index](README.md#collapse-at-different-energies) · [Reader’s guide](../CollisionCounts.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S5–S8 · Starting at a triple collision](ejection_chart.md)
* [S · Isolating possible launches](launch_atlas.md)
* [S12–S14 · Three reported collapse launches](velocity_cover.md)
* [T · Starting on a line](collinear_launches.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

A collapse can pass through many earlier line-ups and binary collisions. We count all such launches at a fixed triangle. The isolated binary continuation is understood throughout. We impose no restriction on mass ratios, shape symmetry, the number of encounters or the rank of the shooting test. The result concerns **exact** velocities.

Use centered velocities, fix the center velocity separately, and set $`r_0=\sqrt{I(0)}`$, $`V=rU`$, $`\kappa=\min V`$. The initial triangle is noncollinear. Given a compact set of such triangles and of positive masses and gravity, write $`k=h r_0/\kappa`$ for the signed scaled energy. Include both orientations if desired. Equivalently one can take a compact family of positive mass fractions and noncollinear shapes and use arbitrary size, total mass and gravity by changing units.

**Proposed theorem BR.** There are $`\epsilon>0`$ and a finite integer $`B`$ with the following properties throughout that set for $`|k|\le\epsilon`$.

* For $`h\ge0`$ there are at most $`B`$ velocities giving a first total collision at any future time.
* For $`h<0`$ there are at most $`B`$ velocities giving first total collision by $`P/2`$, where $`P=\pi\kappa/(\sqrt2|h|^{3/2})`$. The same list suffices for all deadlines from the end of the short interval of (NC2) up to, but excluding, the beginning of its long interval.
* Locally a finite list of ordinary monic polynomials in **one variable** with computable analytic coefficients in the data is enough to supply both coordinates of every velocity. Each polynomial uses only the given data. Its coefficients require no additional unknown velocity component. A finite list of real candidates containing the entire answer is computable without any equality tests. One simultaneous finite batch of real zero tests suffices to return the exact count, velocities and times. An arbitrary earlier deadline can be included in the same batch.

For effective compact input sets specified by finite rational boxes, or with an algorithm recognizing finite open covers, one can find such an $`\epsilon`$ and $`B`$ before giving any individual data in the set. The computation uses analytic enclosures. It can be expensive. At a single triangle one can also search for a working neighborhood. The result includes critical values of the real projection. The need for some equality information in general follows from the jump at a zero-energy fold in Theorem S.

The issue is that finiteness over the reals can disappear under an arbitrarily small perturbation. The real equation $`x^2+y^2=s`$ at $`s=0`$ has an isolated point that becomes a circle. Here the Newton equations allow a stronger conclusion. At zero energy **even the complex solutions of the two local equations are isolated** near each real solution.

## The two ways the projection can lose rank

Use the ejection direction and take the fixed radius to be one. Quotient by rotations in the plane. At a noncollinear placement this leaves two shape coordinates $`q`$ and two shape momenta $`p`$. We write $`p^t dq=\langle w,dY\rangle`$ with $`Y=X/r`$ and $`w=dY/d\tau`$ in the horizontal lift of (S1). The metric on shapes is the one induced by the unit configuration sphere. Write $`g`$ for its matrix. At unit radius and zero energy

```math
                  v=\sqrt{2V(q)-p^t g(q)^{-1}p}>0 .
```

Do not identify opposite signs of area along the path. The set $`L`$ of ejections on this section is a real analytic surface by Theorem J. Equations (S10) have independent differentials in the four variables $`(q,p)`$ along it. Indeed the collapse graph is cut out transversely before fixing radius and rotation by the late-section construction of Theorem S. The two removed variables are free on that graph by similarity and rotation. The tangent-space statement and these analytic charts also hold for the local complexifications.

By (J1) the following is an identity of one-forms on $`L`$,

```math
                             2\,dv=p^t dq .                     \tag{BR1}
```

In particular $`L`$ is Lagrangian, meaning that $`\sum_i dp_i\wedge dq_i`$ vanishes on it. The identity includes launches with intervening binaries. At fixed shape, rank here can be computed either from the two shooting equations in $`p`$ or from the map $`L\to q`$. Their kernels identify by $`dp`$, with the same dimension.

At a rank-two point the assertion is immediate. At rank one, solve one shooting equation for one momentum component by analytic inversion. The other equation on this curve cannot vanish identically at the prescribed real shape, since it would supply a real interval of solutions contrary to Theorem J. Its holomorphic extension has an isolated zero of finite order.

Suppose the rank is zero. Use $`p`$ as coordinates on $`L`$, writing $`q=B(p)`$, with $`DB=0`$ at the point. Equation (BR1) forces $`p=0`$ there since $`v_p=-g^{-1}p/v`$. The matrix $`DB`$ is symmetric throughout the chart by exterior differentiation of (BR1). Choose the origin of the shape chart at the point with orthonormal coordinates there. Differentiate

```math
                         2v\,dv=2\,dV-d(p^t g^{-1}p)
```

on the graph. The first derivative of $`v`$ vanishes at zero. Its second derivative also vanishes, by (BR1) and $`DB(0)=0`$. Therefore

```math
            \nabla V(0)\cdot D^2B(0)[\xi,\eta]=\xi^t\eta .      \tag{BR2}
```

In particular $`\nabla V(0)\ne0`$. Align it with the first axis and write $`c=1/|\nabla V(0)|`$. Since $`DB`$ is symmetric the three-index tensor of second derivatives is fully symmetric. In momentum coordinates $`(x,y)`$ this gives

```math
 B(x,y)=\left(\tfrac c2(x^2+y^2),\ cxy+\tfrac a2 y^2\right)
                 +O\!\left(|(x,y)|^3\right),\qquad a\in\mathbb R .
                                                               \tag{BR3}
```

The two quadratic forms have no common nonzero **complex** zero. On either complex line $`x=\pm iy`$, the second one is $`(a/2\pm ic)y^2`$. Their joint norm on the complex unit sphere thus has a strictly positive minimum. The higher terms are smaller on every sufficiently small sphere. This proves isolation.

There is a useful precise local bound in this last case. Continue the graph analytically in the parameters, taking a sufficiently small chart on which the equations can be solved for $`q`$ at given $`p`$. At the base data regard the first component of $`B`$ as a function of $`x`$ for fixed $`y`$. Its two roots close to zero are $`x=\pm iy+O(y^2)`$ by substituting $`x=yu`$ and using simple-root inversion. Count both at $`y=0`$. The product of the second component on these roots has leading term

```math
                            (a^2/4+c^2)y^4 .
```

As a symmetric contour product this is analytic, also as the data and the target shape vary. On shrinking the neighborhoods the perturbed product has four zeros with multiplicities by the argument principle. At each $`y`$, each distinct common $`x`$ contributes at least one to the order of the product there. To see this separate distinct first-component roots in small disks and factor the product by disks. Each factor with a common root is analytic and vanishes there. Hence there are at most four distinct nearby launches under perturbation. We do not assume that rank zero ever occurs.

The same complex isolation argument at zero energy applies at an ordinary line in a fixed plane for each velocity that leaves the line. Here the shape chart is smooth if signed area is kept, the local collapse graph comes from the noncollinear tail, and isolation over the reals is Theorem T. An accumulation at a wholly collinear launch requires separate analysis.

## Keeping all the solutions when the energy changes sign

Consider $`|k|\le1/4`$. Use all arrivals at nonnegative energy and arrivals by $`P/2`$ at negative energy. These have strictly decreasing size in the incoming convention before collision, by the virial identity or (NC4). In ejection time they have $`d\ge\kappa`$ by (S1), so

```math
            T\le \frac{2r_0^{3/2}}{3\sqrt{(3/2)\kappa}} .
                                                               \tag{BR4}
```

Indeed $`r\le r_0`$, $`v^2=2(d+hr)\ge3\kappa/2`$. For $`h<0`$, (BR4) is strictly below $`P/2`$ at these energies. There is a common finite time bound on the given compact set.

Use the two momentum variables as in Theorem S, with $`d\ge\kappa`$ on the possible launches. On each compact chart choose a larger bounded search square. Discard $`d<\kappa`$ by a strict test and use the analytic positive square root where $`d>\kappa/2`$. At zero energy a noncollapsing state survives strictly past (BR4), with an ordinary observation possible just beyond it. This excludes a full neighborhood for the count under consideration, including small changes of either sign of energy.

At a zero-energy launch, transport to a sufficiently late ordinary section near the collision, on the graph of (S9). Any nearby launch in our count is still present on reaching that section, by open survival. Its remaining arc is monotone. The small-$`d`$ shell test (S3) applies with strict slack even on the negative side, since the factor in (S1) is at least $`\sqrt{3/4}`$. Thus the remainder must be direct. The graph in (S9) continues analytically across zero energy. At small negative energy the graph describes the short direct ejection by continuity of its duration and (NC1)–(NC2). Any monotone remainder in this count has length below $`P/2`$, so agrees with this unique choice. Conversely any nearby match reaches its first total collision by attaching that direct tail. The section time plus the analytic tail time stays bounded and is below $`P/2`$ on the negative side after shrinking the neighborhood. This proves the exactness of (S10) with parameters on a two-sided neighborhood. In the regularized flow all positive clock normalizations can be chosen constant on a neighborhood. In particular no absolute value of the changing energy is needed for the local holomorphic continuations.

## Two contour calculations

Here is an explicit construction that needs no advance rank test. Take either local velocity coordinate $`u`$ to retain and the other $`z`$ to eliminate. Use two independent linear combinations of the two equations of (S10) called $`f,g`$. Choose them so neither is identically zero on the complex $`z`$-line at the base zero. That is possible with rational coefficients since a common interval of zeros there would violate isolation. Choose small disks about the two coordinates of the base zero. Both $`f,g`$ are nonvanishing on the $`z`$-boundary, uniformly for $`u`$ on the smaller closed disk about its base value and for all data sufficiently close to the originals. At the base data the closed product can be chosen to contain no other common zero.

Using the contour construction of Theorem S, make the two monic polynomials in $`z`$ whose roots are the zeros of the respective functions in its disk. Form the resultant $`R(u)`$ of these polynomials. It is analytic in $`u`$ and the data. For instance it is the product of the second polynomial on all roots of the first, with repetitions, a symmetric polynomial expression in the coefficients. It vanishes exactly at a common root in the disk. At the base data its only zero on the closed $`u`$-disk is the retained coordinate. Thus the $`u`$ contour is free of zeros and remains so on shrinking the parameter range. The contour calculation this time on $`R`$ gives a monic polynomial in $`u`$ with coefficients analytic in the given data. It includes the retained coordinate of every nearby solution.

Repeat with the two variables interchanged. The neighborhoods can differ. Take a smaller common real rectangle in their intersection. Both contours can have rational real centers and radii, and all required boundary exclusions are strict. This proves the finite bound locally, even at the two types of critical points. The only nonlocal ingredient for the rank-one case was isolation at zero energy.

For effectivity, enumerate open rectangles in data and momentum, with strict survival, strict exclusion, or a valid analytic chart and the two pairs of contours. The ejection graph, its complex bounds, and the fixed ordinary section test are obtained as in (S9)–(S10). Complex contour integrals with strict margins have effective error estimates by subdivision, or by Taylor bounds on a smaller complex neighborhood. Integral zero counts are recovered to error below $`1/4`$ and rounded. A test can require the contour exclusions uniformly on the entire closed parameter box. These searches require no Taylor coefficient to be tested for exact equality. The construction just proved supplies such an open cover at $`k=0`$. By compactness it covers a two-sided tube about the requested data. Search simultaneously over finite certificates, rational $`\epsilon>0`$ and finite covers of the tube. Their verification uses strict inequalities, so the search terminates. A common bound $`B`$ is the sum of the products of the two retained degrees over the finitely many solution charts. Sizes and transformations of units can be included in the cover or normalized in advance.

To recover the answer at one input, select a finite certified cover of its search square, with the data strictly inside every parameter domain used. Take the real parts of the two root multisets in each chart, using [Pauly and Steinberg, Lemma 17](https://arxiv.org/pdf/1512.03024#page=12) and sorting the real parts with multiplicities. Take their Cartesian product and clip each component to the certified closed rectangle within the analytic chart. Use rectangles chosen to cover with their interiors. This computable operation preserves every real solution, and spurious candidates will be tested in the same chart. Evaluate (S10), the analytic time, and the original velocity formula on the resulting candidates. In one finite batch test the residuals for zero, test coincidences of the physical velocities, and if needed test deadline equality. A nonzero comparison can then be signed by refinement. The accepted distinct candidates are exactly the desired launches, and the time and history are computable as in Theorem S. This completes the proof. $`\square`$

The contour argument works at any specified energy and deadline with the same proper analytic charts and complex isolation. The proof of (BR1)–(BR3) uses zero energy. Away from this range we have no general exclusion of a multiple family. The negative-energy short list does not include the delayed solutions created by large radial excursions.

## A count on both sides of zero for a scalene triangle

Take $`(m_0,m_1,m_2)=(1,101/100,51/50)`$, $`G=1`$, positions $`(0,0),(1,0),(49/100,1/20)`$ and zero center velocity. In this example write $`K=hr_0`$ and $`k=hr`$ without dividing by $`\kappa`$. We count on the same time ranges as Theorem BR.

**Computer-assisted assertion.** There are exactly three launches throughout $`|K|\le2^{-18}`$. The following times in the middle of this interval, $`h=0`$, are rounded to twelve places.

| Launch | Time of line-up | Time of total collision |
|:--|--:|--:|
| Direct | none | 0.154121938860 |
| Earlier alignment | 0.060257008584 | 0.151999775239 |
| Later alignment | 0.148127414396 | 0.149163215069 |

The energy verifier (`verify_energy_strip.py`) checks (BR3), establishes the three zero-energy launches by (S8), and tests regularity over a signed energy interval by the two-dimensional exclusion method of (S12)–(S14). This is a separate method of obtaining a quantitative interval in a regular case. The general complex contour search has no claimed speed in this example.

The estimates (S12) remain valid. Insert a factor $`1-2^{-20}`$ at each use of a shape length in the scalar cost argument, including the recovery. This is below $`\sqrt{1-2^{-18}/\kappa}`$ since $`\kappa>3`$. The first-contact bound still exceeds $`3.49264`$. The equations with independent variable $`\xi`$ and the area tests are unchanged. A direct arc in the negative-energy count always refers to the **short** solution. At each section the remaining arc to collision is in that same count. If its $`d`$ is below $`3.49`$ there can be no further line-up.

Here are the extra bounds needed when using zero-energy reference velocities throughout the test. Rescale a section to $`r=1`$. Define $`M_k`$ by the minimum of $`W_T+kT`$ over $`0<T\le1`$ for a noncollinear shape. At $`|k|\le2^{-18}`$ the unique minimizing time is the direct solution in the count. Indeed the duration derivative is $`k-E(T)`$, which changes sign exactly once on this interval by (NC1)–(NC5) and the nonnegative-energy theorem. The short solution has $`T<0.28`$ by integrating $`v^2\ge2(\kappa-|k|)`$. At a match $`D>2.4`$ and

```math
                   M_k\ge2\sqrt{2\kappa}-0.28\,|k|>4.8 .
```

The equilateral placement at this radius still minimizes over shapes by the scalar radial comparison.

To prove a signed-energy version of (S14), put $`b=4+1/128`$, $`s=T^{4/3}`$ and $`X=s W_1(H/s)`$ for the endpoint Gram matrix $`H`$. The function $`X`$ is convex by the perspective inequality. At the optimizing point consider

```math
                  (W_T+kT)^b=(X+k s^{3/2})^b s^{-3b/4}.
```

Normalize the second differential in $`(X,s)`$ by dividing by $`b`$ times the value. With $`u=d(X+k s^{3/2})/(X+k s^{3/2})`$ and $`z=ds/s`$ it is

```math
       (b-1)\left(u-\frac{3b}{4(b-1)}z\right)^2+
       \left(\frac{3(b-4)}{16(b-1)}+\frac{3kT}{4M_k}\right)z^2\ge0 .
                                                               \tag{BR5}
```

The derivative in $`X`$ is positive. On composing with $`X(H,s)`$ the Hessian remains nonnegative. On substituting the optimal $`s(H)`$ there is no term multiplying its second derivative, by stationarity. Thus $`M_k^b`$ is convex on the open shape disk. As in (S14), $`P=4\nabla M_k`$, and the last inequality of (S14) holds with $`C_0`$ multiplied by $`257/256`$. Indeed

```math
 \frac{(b-1)2}{M_k}\le \frac{3(257/256)}{\sqrt{2\kappa}} .
```

The inequality relative to the pole still holds by minimality and convexity of the power.

At a fixed disk point of height $`a>0`$ with $`V<4`$, write $`P_k=4\nabla M_k`$. Then

```math
                         |P_k-P_0|\le4|k|/a^2 .                 \tag{BR6}
```

To see this, fix its minimizing $`T`$ at a selected $`k`$. The function $`W_T(n)+eT-M_e(n)`$ of shape $`n`$ and energy $`e`$ has a minimum zero at the chosen data. Its Hessian there is nonnegative. Its energy entry is $`1/(-E'(T))<1/16`$ since (NC5) in physical units gives $`-E'(T)\ge 2(D+kT)/(3T^2)>16`$. For the shape entry use the same trajectory deformed on the left by the positive square root of

```math
              \mathrm{Id}+X_{\rm end}^{-t}\Delta H X_{\rm end}^{-1}.
```

The kinetic term is affine in $`\Delta H`$ and the relative change of any squared gap is bounded by $`2|\Delta n|/a^2`$ since $`\lambda_{\min}(H)\ge a^2/4`$. The potential integral on this orbit is $`D-2kT<3`$, by $`D^2\le2(V+k)`$. Thus the Hessian of $`W_T`$ on a unit shape variation is at most $`9/a^4`$, by the second derivative of the inverse square root. The lower bound from (BR5) for the Hessian of $`M_k`$ is at least $`-2/a^2`$. Cauchy–Schwarz in the nonnegative Hessian bounds the mixed derivative of $`M_k`$ by $`\sqrt{11/16}/a^2`$. Integration proves (BR6). The calculations for derivatives at the endpoints can equivalently be taken as one-sided limits.

The full search uses the two velocity coordinates $`p,q`$ given by

```math
      (W_2,W_3)=(p,q)+K(0.001282805,0.016602110).
```

This is a translation for each energy, chosen to reduce the interval width near the most sensitive branch. The square of half-width $`11/8`$ still contains all candidates requiring a line-up by (S12). In addition to the two derivative columns the cover program (`velocity_cover.cpp`) transports the derivative in $`K`$ at fixed $`(p,q)`$. The midpoint enclosure uses $`K=0`$ and adds the third derivative bound times the half-width in $`K`$, undoing the positive rescaling of that column. All three are included in the Taylor tube. The comparison with a zero-energy reference is used only at absolute heights at least $`1/4`$ and reference $`V<4`$. Add to the upper paired difference from (S14) the bound $`4|k|\|n-\tilde n\|_1/\tilde a^2`$ from (BR6) at the reference $`(\tilde n,\tilde a)`$. Here $`k=K e^{-\xi}`$ is enclosed within the flow. This permits use of references known to exist only at $`K=0`$.

The two local boxes have the same half-widths as in the positive-energy computation of (S12)–(S14), centered using the two zero-energy enclosures. They are disjoint. The negative definiteness tests apply on them uniformly at fixed $`K`$, giving at most one indirect solution in each, and full rank for any such solution. The remaining boxes either are excluded or permit only a direct solution. Consequently at every energy every launch is regular. The properness argument of (BR4) applies throughout this small interval. More explicitly all solutions have bounded time and speed at the initial placement, ordinary survival excludes limits without a collision by (BR4), and the late-section test and (NC1) identify all nearby solutions on the short leg. Hence the number is locally constant throughout the interval by analytic inversion and compactness. The direct launch is unique. At $`K=0`$ each indirect box contains a solution. This proves the count once the cover is verified. The verifier also compares 1,600 state and energy-derivative intervals to a separate polynomial formulation at both ends of the interval.

On the negative side another, late, direct solution is known from (NC1). The three in the table concern only the earlier time window when continued to that side.
