# Which energies need separate treatment?

[Subject index](README.md#collapse-at-different-energies) · [Reader’s guide](../CollisionCounts.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [L · Bounding earlier lineups](lineup_bound.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [T · Starting on a line](collinear_launches.md)
* [AH · Final average velocities and pair energy](escape_observables.md)
* [BR · Finitely many velocities near zero energy](isolated_velocities.md)
* [BX · Changing only the starting velocities](endpoint_phase.md)

</details>

Fix a labeled noncollinear triangle and three positive masses. Keep the placement, $`G`$ and center velocity fixed and vary the centered energy through the entire nonnegative axis. A launch here may have earlier line-ups and isolated binary encounters. We count all velocities that give a first total collision, without a time limit. The same answers hold for physical space since a collapsing launch lies in the plane of its starting triangle.

**Proposed theorem CB.** The following statements hold for **every** such triangle.

1. Only finitely many energies can have infinitely many collapsing velocities. The set of these possible exceptions is contained in a finite set $`D`$ of strictly positive energies. At all other energies even the local **complex** shooting equations have isolated solutions near every real launch. The contour search of Theorem BR then terminates, providing a finite candidate list with one simultaneous finite batch of real zero tests for exact selection. No knowledge of $`D`$ is needed to run this search.
2. The entire energy axis partitions into finitely many points and open intervals on which the number of velocities is constant. On each interval the number is finite. The velocities and their times to collision can be listed by continuous functions there after finite refinement. In particular there is one fixed finite count for all sufficiently high energies at the specified triangle.
3. On compact sets of noncollinear shapes and compact positive ranges of masses and gravity, the numbers of points, intervals, exceptions and all the finite counts have uniform bounds. At exceptional energies the number of connected components also has such a bound. At a fixed mass triple, possible exceptions to complex isolation, as pairs of normalized energy and shape, have dimension at most one. Outside a closed set of shapes of dimension at most one, locally on each such compact shape region, complex isolation at real solutions holds for **every** nonnegative energy.

Here one can use compact semialgebraic regions containing any compact family of interest in their interiors. The finite bounds in this theorem are existence statements. The proof does not exhibit a triangle with an infinite set of velocities at positive energy, nor exclude isolated exceptional energy values. A count can also change at an isolated critical point whose fiber is finite and complex isolated. In particular $`D`$ is not intended as a list of all changes of count.

## A three-dimensional family of ejections

Reverse time. Use mass-orthonormal columns $`X`$ and write $`R=\|X\|`$, $`Y=X/R`$. For $`h>0`$ change scale by multiplying lengths by $`2h`$ and velocities by $`(2h)^{-1/2}`$, restoring energy $`1/2`$. Thus for a fixed initial placement of size $`r_0`$ the terminal radius in the ejection direction is $`R=2hr_0`$. Increasing the energy corresponds to looking farther along ejections at a **single** energy. Throughout this section $`q`$ refers to the oriented shape modulo rotations, with metric $`g`$ induced by the unit configuration sphere on horizontal vectors. Use regular analytic coordinates. Put $`V(q)=U(Y)`$. Write $`a=\dot R`$ and use the conjugate momentum $`p`$ of shape. At an ordinary point

```math
 \begin{split}
 p&=R^2 g\dot q,\qquad |p|_{g^{-1}}=R|\dot X-aY|,\\ a^2+|p|_{g^{-1}}^2/R^2&=1+2V(q)/R,\qquad
             a^2\ge 1+2\kappa/R .
 \end{split}                                                     \tag{CB1}
```

Indeed the radial quantity $`d=R(a^2-1)/2`$ increases from $`\kappa`$ along the ejection by (S1), and $`a>0`$. The equilateral homothety is included.

At noncollinear ends the ejections form an embedded analytic three-manifold $`\mathcal L`$ in $`(R,q,a,p)`$ by Theorem J after quotienting by rotation. The projection to $`(R,q)`$ is proper over compact subregions. It includes both possible orientations at the singular end. The flow is tangent to $`\mathcal L`$ and

```math
              da\wedge dR+\sum_i dp_i\wedge dq_i=0
                                     \quad\text{on }\mathcal L.       \tag{CB2}
```

Use the ejection manifold version of the first-variation argument preceding (BX1). For the reduction, the momentum one-form on the zero-angular-momentum states is $`a\,dR+p^t dq`$. The rotation term has coefficient zero. Consequently at each fixed radius the ejection surface is Lagrangian in $`(q,p)`$.

Every compact part of this manifold is covered using a **common early section** as in Theorem T.1. In either limiting orientation choose a sufficiently small fixed radius and use the two shape coordinates on the direct graph there. These label distinct unscaled ejections modulo rotation. The label map to two copies of a plane patch has differential with kernel precisely the flow direction. This follows from analytic dependence of transport between ordinary transverse sections, including across intervening binaries. Labels are independent of how far the ejection has been followed. Restrict the compact part slightly inside the label charts.

## Control at arbitrarily high energy

We give the compactness and analyticity details because an infinite number of changes of count might otherwise escape to arbitrarily high energies. Work uniformly on compact sets as in the theorem. At large $`R`$ the velocity is $`Y+O(R^{-1/2})`$ by (CB1). Every gap is bounded below by a positive multiple of $`R`$. For all future elapsed times $`s\ge0`$, the acceleration is $`O((R+s)^{-2})`$ and

```math
                X(t+s)=(R+s)Y+O(s/\sqrt R)
```

where $`t`$ denotes the terminal time under consideration. Indeed bootstrap the gap lower bounds with half their initial normalized constant and integrate the force once and twice. Thus there is complete hyperbolic escape, with limiting velocity $`A=Y+O(R^{-1/2})`$, $`\|A\|=1`$. Its shape is in a compact noncollinear set.

The ejections giving these observations can all be labeled on a fixed compact set. Apply (AH1) from arbitrarily early times, letting the early radius tend to zero. With time measured from total collision,

```math
                       X(t)=t A+O(t^{2/3})                     \tag{CB3}
```

uniformly. At one large fixed time the configurations therefore lie in a compact noncollinear set, and the velocities are bounded. These states have compact closure on $`\mathcal L`$ by properness. The crossing time back to collision is continuous there by the direct-tail chart, so it still equals the chosen time in every limit. At that large fixed time the gaps remain uniformly separated in normalized units. Equivalently one can use one large fixed radius instead. This supplies the common early labels, and ordinary sections suitable for an analytic outgoing chart.

We use the analytic [Chazy expansion in the hyperbolic region, Duignan, Moeckel, Montgomery and Yu, Theorems 3.1 and 4.1](https://arxiv.org/pdf/1910.05871#page=12). Here are direct details ensuring uniform analytic dependence also on the mass parameters. Write $`\ddot X=F(X)=\nabla U(X)`$ in mass coordinates. From (CB3), $`F(X)=t^{-2}F(A)+O(t^{-7/3})`$. Two integrations give

```math
       X(t)=tA-F(A)\log t+C+O(t^{-1/3}),
       \qquad \dot X(t)=A-F(A)/t+O(t^{-4/3}).
```

The constants $`C`$ stay bounded by the estimates at the common fixed time. In fact $`X(t)/t=Z(1/t,\log(t)/t)`$ with $`Z`$ analytic in both arguments and in $`A,C`$ and the mass parameters. To verify this, solve

```math
 \begin{split}
 Z(u,z)&=A-F(A)z+Cu\\ &\quad+u\int_1^\infty\frac{v-1}{v^2}
  \left[F\left(Z\left(\frac u v,\frac{z+u\log v}v\right)\right)-F(A)\right]dv .
 \end{split}                                                      \tag{CB4}
```

This is the twice integrated remainder. Use bounded holomorphic functions on a small bidisk of common radius $`b`$ with constant term $`A`$ and values close to $`A`$. The two inner arguments shrink by a factor at most $`(1+\log v)/v\le1`$. For differences of functions vanishing at zero, the same factor bounds the supremum norm after substitution by Schwarz on radial disks. Hence the integral has finite norm and its Lipschitz constant after multiplication by $`u`$ is $`O(b)`$. This gives an analytic fixed point, uniformly on smaller complex parameter neighborhoods. On the real tail the expansion with the specified $`A,C`$ is unique. Indeed a bounded difference of two candidate positions tends to zero with derivative tending to zero. Its supremum beyond time $`t`$ is bounded by $`O(1/t)`$ times that supremum by the twice integrated force difference.

At a common large time the map from $`A,C`$ to $`(X,\dot X)`$ is locally analytically invertible. In the first row of its block differential the blocks are $`t\,\mathrm{Id}+O(\log t)`$ and $`\mathrm{Id}+O(\log^2(t)/t)`$. In the second they are $`\mathrm{Id}+O(1/t)`$ and $`O(\log^2(t)/t^2)`$. These follow by differentiation of (CB4) and the terms after degree one, including derivatives in $`A,C`$. Use the second-row first block and eliminate it. Thus $`A,C`$ vary analytically in the earlier labels, locally. Continuous selection of the correct inverse also follows from the uniform tail estimates giving $`A,C`$ as uniform limits on the indicated family.

To read at fixed radius put $`t=R b_1`$ and solve

```math
         1=b_1\left\| Z\left(\frac{1/R}{b_1},
               \frac{(\log R)/R+(1/R)\log b_1}{b_1}\right)\right\| .
```

At the two small inputs zero the derivative in $`b_1`$ is one at $`b_1=1`$. The solution is analytic in the two independent inputs near zero. Here and for other norm formulas use the analytic extension of the positive real square root. The actual ratio tends uniformly to one by (CB3). Consequently the observed shape at large radius is given on finitely many compact charts by restricted analytic functions of the labels, the physical parameters and $`1/R,(\log R)/R`$. Velocity and elapsed time also have such descriptions allowing division by $`1/R`$. A consequence needed below is the **direction** of the angular momentum conjugate to shape,

```math
                      p=(\log R)\,d_q V(q)+O(1).               \tag{CB5}
```

Indeed $`R(\dot X-Y)=(\log R)F(Y)+O(1)`$ modulo a multiple of $`Y`$. Use $`A-Y=O(\log R/R)`$ and pair with horizontal tangent vectors. The only noncollinear critical shapes of $`V`$ are equilateral, by the central configuration equations or strict convexity in the interior Gram disk.

## Finiteness of the description

Over a bounded interval including $`h=0`$, use the physical charts of Theorem J at the original placement scale. Over the remaining energies use (CB4) at the corresponding large radii. The incidence relation, including velocities and times, is thus definable in the real field with restricted analytic functions and exponentiation. More precisely on the high end take finitely many compactly contained boxes of labels and parameters about the limiting family. Throughout each such box the hyperbolic expansion holds by ordinary analytic dependence and the local inverses above. Include the observed shapes in the equations and restrict to the specified region. Each point of a box gives an actual ejection, and compactness covers every relevant observation for all sufficiently large $`R`$. One may also use overlapping local rotation choices.

We use [o-minimality of the real field with restricted analytic functions and exponentiation](https://annals.math.princeton.edu/1994/140-1/p05) and [cell decomposition and uniform finiteness](https://webusers.imj-prg.fr/~antoine.chambert-loir/enseignement/2024-25/omin/omin.pdf#page=40). Use cells first over masses and shape, then over energy, then over velocity components and time. Finiteness of each energy partition, the uniform component bounds and continuity of the lists on intervals with finite fibers follow. In particular, to prove finiteness of the exceptional energies at one fixed shape it suffices to exclude an **interval** of such energies. A compact exhaustion by itself would not suffice for this step.

## A fixed noncentral shape cannot be hit by a surface of ejections

Fix a non-equilateral $`q_0`$. Let $`Z`$ be the states on $`\mathcal L`$ with $`q=q_0`$. In this paragraph omit the states $`p=0`$. At each remaining point the flow changes at least one coordinate of shape. Use its fixed value to cut a transverse two-dimensional surface in $`\mathcal L`$. On this surface $`Z`$ is the zero set of one analytic scalar, the other shape difference. Let $`S`$ be the part where this last equation holds identically in a neighborhood. Thus $`S`$ is a two-manifold, both open and closed in $`Z\cap\{p\ne0\}`$. Closedness follows from the analytic identity theorem on each connected small transverse surface. If an interval of radii had infinite fibers, the incidence would have dimension at least two by cell decomposition. The locus $`p=0`$ has at most one state for each radius. The preceding local description therefore gives $`S\ne\varnothing`$.

The radius cannot be constant on an open part of $`S`$. Otherwise an open patch of the two-dimensional ejection surface at that radius would project to one point. This is excluded by the analytic rank argument of Theorem T.1. Alternatively, its image in the angular momenta $`p`$ would be open, and the analytic equations at fixed shape would vanish identically on a patch of the velocity hemisphere. Closedness and continuation on this hemisphere would give all inward launches, contradicting (CB1). In the latter argument the hemisphere is the open ball of shape momenta with positive $`a`$ from the energy identity. Equality $`a^2=1+2V/R-|p|_{g^{-1}}^2/R^2`$ permits arbitrarily small positive $`a`$ in this ball.

At any point of $`S`$ with nonzero radius differential, (CB2) gives $`da\wedge dR=0`$ on $`S`$. Hence $`a`$ is constant on the local curve of fixed radius. By (CB1) this supplies an arc of an entire momentum circle of positive radius centered at zero. In fact every point of the circle must occur at this same shape and radius. Restrict the analytic equations of the embedded ejection manifold to the circle and use properness and the identity theorem at each limit point of an interval, exactly as for (J1). But (CB5) puts **all** such momenta in one strictly positive half-plane when $`R`$ is sufficiently large, since $`d_q V(q_0)\ne0`$. This rules out $`S`$ there, because the points of nonzero radius differential are dense in $`S`$. For sufficiently small $`R`$, Theorem BR at the original scale already excludes $`S`$ by finiteness. There are thus two strict positive finite bounds between which the closure of $`S`$ is contained.

There are only finitely many states with $`p=0`$ in this compact region over $`q_0`$. Otherwise analyticity in $`R`$ and properness would force the radial launch at **every** radius. This is again impossible by (CB5). Now take the common early label map on the compact closure of $`S`$. Its restriction to $`S`$ is a local diffeomorphism since the flow is transverse to the fixed shape there. Its image is open in the two plane patches. Its boundary in the two planes is contained in the images of the finitely many possible points of $`\overline S\setminus S`$, since the closure is compact and the charts stay away from their edges. A nonempty bounded open subset of a plane cannot have finite boundary. For example rays in distinct directions from one interior point have distinct first exits. This contradiction proves $`S=\varnothing`$ and excludes any interval of infinite real fibers.

For the equilateral shape the single homothetic solution is regular by (S2) and the direct graph. We have proved assertions 1 and 2 as regards the real counts. This argument uses both small and large radii even when testing for a possible interval at intermediate energies.

## Complex isolation and an exact selection procedure

Work in a neighborhood of a real solution at finite $`R>0`$. Projection on shape in the analytic ejection surface at fixed $`R`$ has the same kernel dimension as the momentum derivative of its two defining equations at fixed shape. For a real isolated solution, rank two gives complex isolation, and rank one gives it by the single-variable argument of Theorem BR.

Suppose this rank is zero. Use $`p`$ as coordinates on the surface, continuing in $`R`$, and write $`q=B(R,p)`$. Then $`D_pB=0`$ at the point and the matrix is symmetric throughout the chart by (CB2) at each fixed $`R`$. If the real solution at the given radius and shape is isolated but the complex one is not, then also

```math
                            D_p^2 B=0 .                          \tag{CB6}
```

Here is a proof that uses only a cubic. Translate the momentum to zero. At the given radius write $`B-q_0=\nabla f`$, $`f(0)=0`$, using symmetry. A nonzero second derivative of $`B`$ would give a leading term of degree three for $`f`$. The complex critical germ along any curve through zero has $`f=0`$ identically by differentiation. To avoid a curve parametrization, one can take one critical equation with a nonzero quadratic term, choose a generic vertical axis where both that term and the cubic of $`f`$ are nonzero, and prepare the equation as a monic quadratic in the vertical variable with analytic coefficients in the horizontal variable. The two roots are analytic in the square root of the horizontal variable near zero by the quadratic formula, also when the discriminant vanishes identically. A sequence of distinct common solutions tending to zero gives one branch satisfying the other equation by analytic uniqueness. Along that branch $`f=0`$ as stated.

Now prepare $`f`$ as a monic cubic in the same vertical variable, up to a nonzero analytic factor. The branch gives repeated roots so its discriminant vanishes identically. The coefficients are real on real arguments. A real cubic with a repeated root has a **real** repeated root. On a small positive interval tending to zero this root depends analytically on the horizontal variable, either by the triple root formula or by simple separation of the single root. Indeed the triple-root conditions are analytic, so they are either identities or absent on a sufficiently short such interval. Along the repeated root both $`f`$ and its vertical derivative vanish. Differentiation gives vanishing of the horizontal derivative too. These real critical points converge to zero, contradicting isolation. This proves (CB6).

At rank zero with (CB6), differentiate the equation of motion along the graph. With radius as independent variable the Hamiltonian is

```math
               H(R,q,p)=-\sqrt{1+2V(q)/R-p^tg^{-1}p/R^2}.
```

Indeed solve the energy relation for the positive radial momentum and divide the physical equations by it. Consequently

```math
     B_R=H_p+D_pB\,H_q,\qquad
                    \partial_R D_p B=H_{pp}
 \quad\text{at a point with }D_p B=D_p^2 B=0.                   \tag{CB7}
```

In the first equation evaluate $`H`$ at $`q=B(R,p)`$ before composing its partial derivatives. The Hessian $`H_{pp}`$ is strictly positive definite. On any differentiable curve of such points differentiation of $`D_p B=0`$ therefore forces $`R'=0`$. Then $`q'=0`$ as well. This works with masses and gravity held fixed.

The subset defined by rank zero and (CB6) can be treated entirely in real variables. The differential conditions are definable on the incidence manifold, since derivatives of definable functions are definable by their limits. Equivalently use the implicit graph in local coordinates, with jets of the surface parametrization. For fixed masses and gravity its image in $`(R,q)`$ is finite on the stated region. Indeed any positive-dimensional definable image would supply a nonconstant differentiable projected arc with a differentiable lift after shortening, by definable choice and cell decomposition, contrary to (CB7). The small energy region already has complex isolation by Theorem BR. This controls all remaining complex exceptions to the search. Complexification in the original velocity equations gives the same germs under the analytic coordinate changes, by the transverse defining equations and the analytic inverse theorem.

For clarity, take as the excluded set the energies with infinite real fibers together with the rank-zero images just used at positive energies. All these conditions are definable in families. For the infinite-fiber condition, use the existence of a positive-dimensional fiber, equivalently a nonisolated point of that compact real set. At fixed mass triple and gravity, Theorem T.1 gives finitely many exceptional shapes per energy in the compact shape region. The rank-zero images are finite altogether. The union in energy and shape therefore has dimension at most one. Projection to the shape region and relative closure do not increase this dimension. Conversely at a fixed shape we just proved finiteness of the energy sections. Uniform finiteness gives the required common bounds even with changing masses, by treating masses as the earlier variables. The normalized energy coordinate is $`hr_0/\kappa`$ if the overall scales are removed.

At every energy outside the excluded finite set at the given shape use the two contour eliminations of Theorem BR. All real solutions are isolated over the complex numbers and the search region is compact. The exclusion charts and contour tests therefore have a finite passing cover, found by enumeration. If a rank-zero image happens to have complex isolation the same search can succeed there too. The search need not certify regularity or guess the energy partition. It provides a list containing every answer, with the exact selection subject to the stated zero tests. This proves Theorem CB. $`\square`$

## An encounter bound uniform in the energy

There is a further consequence with no restriction on the placement angle other than noncollinearity. Keep the masses and gravity fixed, and bound $`V`$ at the specified initial placement by a constant. Then for all nonnegative energies a collapsing launch still satisfies **the same** upper bound (L1) for line-ups and a constant bound on the number of binaries. In particular the constants in these two counts need no upper bound on $`hr_0`$. This assertion concerns counts, not the length in the polynomial clock out to arbitrarily high energy.

Indeed use the outgoing description at energy $`1/2`$ and $`x=\log R`$. Along the whole ejection $`d\le V_{\rm end}\le B`$ and

```math
       d_x=|w|^2/2,\qquad |Y_x|=|w|/\sqrt{2d+R}
```

in the horizontal lift with shape velocity $`w`$ of (S1). By Cauchy–Schwarz the variation of $`Y`$ on the part $`R\ge R_1`$ is at most $`\sqrt{2B/R_1}`$. This integral calculation passes isolated binaries by taking one-sided limits and using continuity. Thus choosing $`R_1`$ fixed and sufficiently large keeps every gap in units of size bounded below on this part, **even when the endpoint area is small**. There $`|w|`$ is bounded. In (L3) remove the first derivative by writing $`\alpha=\exp(-\int v/4)\,f`$, $`v=\sqrt{2d+R}`$. The resulting coefficient is

```math
      \mathop{\mathrm{tr}}\nolimits L(Y)-2V+4|w|^2-v'/4-v^2/16 <0
```

after increasing $`R_1`$, since $`v'\ge0`$ in the ejection direction. Two zeros are impossible by integration by parts.

We must also carry enough area information to apply (L1) at the cut. In the $`\tau`$ clock the length of this outer piece is at most $`2/\sqrt{R_1}`$. In (L3) the damping $`v/2`$ is positive and the remaining coefficient is bounded. Hence the derivative of $`\alpha^2+(\alpha')^2`$ is bounded above by a constant times this sum. Its norm at $`R_1`$ therefore controls the final absolute area from above, up to a uniform factor. The jet norm $`|J|`$ used in the proof of (L1) at the cut controls both components by its first two entries, since the normalized clock there is positive and bounded away from zero. Thus it is at least $`c\sigma_0`$ even if the cut itself is collinear. Apply that proof inward from the cut with $`hr=R_1/2`$ and the uniform potential bound there. It uses only this lower jet bound. If the observed radius is below $`R_1`$, apply (L1) directly. This proves the assertion.
