# Deciding eventual collapse

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [E · Two measurements of a direct launch](direct_pair.md)

</details>

Consider Newtonian trajectories from ordinary positions, with the analytic continuation of isolated binaries. Let $`T\in(0,\infty]`$ be the first future total-collision time, with $`T=\infty`$ for a forever-surviving orbit. A real input is specified by a procedure giving approximations with arbitrarily small certified errors. A real output has the same meaning. For an extended time we use $`T/(1+T)`$, with value 1 at infinity. Deciding occurrence requires a discrete yes or no.

**Theorem M.** For the general three-body problem, each of the following tasks has the stated computational degree. The lower bounds already hold at $`G=1`$, masses $`(1,1,1/8)`$, energy $`-1`$, zero spin, a **fixed noncollinear rational placement**, and just **one real parameter** in the velocity. The energy may instead be any prescribed negative computable number, with the size suitably chosen.

| Task | Equivalent operation on discrete data |
|:---|:---|
| Decide if $`T<\infty`$ | Decide if a binary stream has finitely many ones, $`\mathrm{FIN}`$ |
| Compute $`T`$ allowing $`\infty`$ | Sort a binary stream with all zeros first, $`\mathrm{Sort}`$ |
| Compute $`T`$ on the promise $`T<\infty`$ | Closed choice on $`\mathbb N`$, $`\mathrm C_{\mathbb N}`$ |

Equivalence means computable processing before and after one use of the indicated task in either direction, with the original input available in postprocessing. For $`\mathrm{FIN}`$ the reduction even preserves the answer. Occurrence is complete for effective $`\Sigma^0_2`$ sets under computable continuous transformations of names. Here the point masses and equations are fixed during the computation. A general real initial velocity can contain arbitrarily late information. The result does not resolve decidability for finite tuples of explicitly specified rational numbers.

We use the terminology of [Neumann and Pauly on Sort](https://arxiv.org/pdf/1602.08004#page=14) and [Brattka, de Brecht and Pauly on choice on the natural numbers](https://arxiv.org/abs/1002.2800). We give the reductions in detail. Closed choice on the naturals, presented by enumerating the complement of a nonempty set and asking for a surviving integer, is equivalent to finding an upper bound on the last one of a stream promised to have finitely many ones. In one direction enumerate indices that are too small to be such a bound. In the other track the least integer not yet eliminated, marking the stages at which it changes. A bound on the last change gives a survivor.

## Three upper bounds

The strictly increasing physical clock $`t(s)`$ of the all-pairs flow is computable at each finite rational $`s\ge0`$. Its limit is $`T`$. Thus $`T<\infty`$ is a countable union of effectively closed conditions $`\forall n\in\mathbb N,\ t(n)\le k`$, one for each positive integer $`k`$. Any countable union of effectively closed conditions reduces to $`\mathrm{FIN}`$. Run the refutations in parallel, keeping the least candidate index not yet refuted and issuing a one precisely when it changes. With no survivor infinitely many changes occur. Conversely the condition that all bits beyond some index are zero has this very form. This proves the upper classification and the completeness of the reference problem.

For the time, enumerate pairs of positive integers $`(n,m)`$ as candidate tail witnesses

```math
                 v(s)=\sqrt r\,\dot r\le-1/m
                       \qquad\text{for all rational }s\ge n ,
 \tag{M1}
```

where $`r=\sqrt I`$. These are effectively closed. Dilation has an analytic expression at a binary, and $`r`$ stays positive at finite $`s`$. If (M1) holds, $`d(r^{3/2})/dt=3v/2`$ gives

```math
              0\le T-t(s)\le (2m/3) r(s)^{3/2}
                                \quad(s\ge n).
```

The inequality extends by continuity and integration across each isolated binary. The clock has finite limit and $`r\to0`$ by the physical endpoint theorem. Thus a witness computes $`T`$ by searching for a small tail. Conversely every total collision has such a witness. For example on a sufficiently small final leg $`\ddot I\ge\kappa/\sqrt I`$, $`\dot I<0`$. Integration up to the endpoint gives $`v^2\ge\kappa`$. These arguments work also for wholly collinear motions.

Under the finite-time promise closed choice supplies one witness. Without the promise, enumerate failures of (M1) and write one zero for each unit increase of the least nonrefuted index starting at zero, with ones as filler. Sort this stream. If a witness exists, the first one in the sorted output identifies the least valid index by the number of preceding zeros. If there is none, the output is all zeros. To compute each digit of the compactified time, search in parallel for the first sorted one and for a physical clock lower bound so large that the compactified tail lies within the required tolerance of 1. One of these methods always finishes.

## A checked connection on the collision manifold

Take the planar isosceles problem with unit base masses and apex mass $`a`$. Use the radius $`r`$ and signed Jacobi angle $`\theta`$ defined by base length $`\sqrt2\, r\cos\theta`$ and signed height $`\sqrt{(2+a)/(2a)}\, r\sin\theta`$. Put $`u=r^{3/2}\dot\theta`$, $`v=\sqrt r\,\dot r`$ and $`dt=r^{3/2}d\tau`$. With fixed energy $`h<0`$,

```math
 \begin{gathered}
 V(\theta)=\frac1{\sqrt2\cos\theta}
       +\frac{2\sqrt2\,a}{\sqrt{1+(2/a)\sin^2\theta}},\qquad
 v^2+u^2=2V+2hr,\\ r'=rv,\quad \theta'=u,\quad v'=u^2/2+hr,\quad
 u'=V_\theta-vu/2 .
 \end{gathered}
 \tag{M2}
```

At base collisions use the analytic equations of the isosceles scattering construction, obtained with $`W=V\cos\theta`$, $`\chi=\cos\theta/\sqrt W`$, $`w=\chi u`$, $`d\tau=\chi\,d\sigma`$. In particular, on the fixed-energy shell

```math
 \begin{split}
  r_\sigma&=rv\chi,\quad t_\sigma=r^{3/2}\chi,\quad
   \theta_\sigma=w,\quad v_\sigma=\sqrt W-\chi v^2/2+2\chi hr,\\ w_\sigma&=\sin\theta\big(-1+\cos\theta\,(v^2-2hr)/W\big)
   +(\cos\theta-w^2/2)W_\theta/W-\chi vw/2 .
 \end{split}
```

The boundary $`r=0`$ is invariant. At a binary $`\theta=\pm\pi/2`$, $`w=0`$ and $`w_\sigma=-\sin\theta`$, giving the analytic bounce. The relevant dynamics are studied by [Simó and Martínez](https://doi.org/10.1007/BF01238762) and [Moeckel](https://doi.org/10.1137/0515065). Oppositely winding curves near the Euler homothety also occur in [Moeckel and Montgomery, Section 2.1](https://arxiv.org/pdf/1412.2263#page=9). We need a specific direction of the boundary connection and a return property for arbitrary sign-changing intersections. We verify both here.

Write $`L>0`$ for the equilateral angle, $`\sin^2 L=3a/(2+4a)`$, and $`\ell=\sqrt{2V(L)}`$. On $`r=0`$ put $`R=(L,0,-\ell)`$, $`Q=(L,0,\ell)`$ in $`(\theta,u,v)`$. Write $`A,B`$ for the outgoing and incoming Euler equilibria respectively at $`\theta=u=0`$, $`v=\pm\sqrt{2V(0)}`$. We require

```math
 R\longrightarrow A,\qquad A\longrightarrow B,\qquad
 B\longrightarrow Q,\qquad Q\longrightarrow R .
 \tag{M3}
```

The first and third are on the boundary, related by reversal. The second and fourth are interior homotheties of negative energy. The use of $`R\to A`$ starting with **negative** radial velocity is important.

Here is a rational certificate of $`R\to A`$ at $`a=1/8`$ and throughout $`0.12499\le a\le0.12501`$. On the boundary choose the unstable branch of $`R`$ with $`\theta`$ decreasing. This branch exists since $`V''(L)>0`$ gives a saddle on the boundary. The velocity $`v`$ increases, and for $`-\ell<v<\ell`$ there is no turn away from a binary since $`V\ge V(L)`$. Unfold the visit to the negative binary by

```math
 x=\tan(\theta/2)=z^2-1,\qquad D=1+x^2,\qquad
 p=\sqrt{1+\tan(L/2)},\quad m=\sqrt{1-\tan(L/2)} .
```

Then $`z`$ increases from $`-p`$ through 0 to $`m`$ as $`\theta`$ moves from $`L`$ to $`-\pi/2`$ and back to $`-L`$. Continue towards $`p`$ while the angle keeps increasing. From $`dv/d\theta=u/2`$ the scalar equation is

```math
 \frac{dv}{dz}=\frac{2}{D}\sqrt{\frac{\sqrt2 D}{2-z^2}
   +z^2\left(\frac{4\sqrt2\,a}{\sqrt{1+8x^2/(aD^2)}}-v^2\right)} .
 \tag{M4}
```

The right side is regular at $`z=0`$. The limiting initial value is $`-\ell`$. No uniqueness assumption for a square-root equation starting at this zero is made.

The barrier verification (`verify_spiral_return.py`) replaces negative radicands by zero only to evaluate comparison functions. It constructs piecewise linear lower and upper barriers starting strictly to either side of $`-\ell`$. On each cell the increase of the upper barrier strictly exceeds the largest right side on that barrier times cell width. The lower barrier has zero increase or a positive increase strictly below the corresponding minimum times width. Interval arithmetic checks these final tests independently of how the increases were proposed. At a first touch the derivative inequalities, or monotonicity against a constant lower barrier, preclude crossing. At $`a=1/8`$ using 4096 cells on each of $`[-p,0],[0,m],[m,p]`$ gives

```math
 0.0030 < v(0)<0.0144,\quad
 1.1914 < v(m)<1.1995,\quad 1.384706<\ell<1.384707 .
```

The upper barrier up through $`m`$ is below $`\ell`$, so no earlier turn could invalidate the calculation. The branch reaches $`m`$ in finite regularized time after any fixed initial departure. A proposed earlier ordinary asymptotic stop would require $`u\to0`$ at an intermediate limiting $`v`$ strictly between $`-\ell`$ and $`\ell`$. The binary is a regular passage. By cell 3739 on $`[m,p]`$ the lower barrier exceeds $`1.384710`$. Thus the branch must reach $`v=\ell`$ inside $`|\theta|<L`$, or would have crossed this lower barrier. A turn there already requires $`v>\ell`$. At an interior point with $`v=\ell`$ we have $`u\ne0`$, so the strict inequality follows. The same test with 5000 cells passes, as does a uniform interval-mass calculation with 4096 cells, passing by cell 3756.

Once $`v>\ell`$ inside this sector, $`|\theta|`$ stays bounded away from $`L`$ by the energy constraint. The only possible limit is $`A`$, by the invariant limit set and $`v'=u^2/2`$. This proves (M3). In particular the boundary passage includes an isolated binary and the limit at its far end is the outgoing Euler equilibrium.

## A repeatable delay in a one-parameter family

An ordinary analytic curve on the energy surface transverse to the flow can be transported locally to a two-dimensional section. Call a parameter a *crossing* if the state belongs to a specified sheet of $`W^s(R)`$ and the curve changes sides of that sheet there. Equivalently a local defining function restricted to the curve has a zero of odd order. We allow arbitrary odd order. Transversality of every new crossing will not be needed.

**Return lemma.** There is a fixed rational $`b>0`$ such that every crossing with positive radius is approached by other crossings of the same curve whose first total collisions are later by more than $`2b`$ in physical time. This holds in every sufficiently small parameter neighborhood of the crossing, using the ordinary initial curve.

**Proof.** At $`R`$ the stable dimension in the fixed-energy shell is two and the unstable dimension one. At $`Q`$ these dimensions are reversed. At $`A`$ the stable dimension is two, the unstable direction radial. At $`B`$ the reversed flow has the same dimensions as the forward flow at $`A`$. These facts follow from $`r'=rv`$ and the shape characteristic equation $`\lambda^2+v\lambda/2-V''(\theta_*)=0`$. At the two Euler points the shape roots are nonreal since $`a<55/4`$. The small neighborhoods may be taken in the ordinary angular charts, extended analytically across $`r=0`$.

First $`W^u(Q)`$ and $`W^s(R)`$ intersect transversely along the interior $`L`$ homothety. A common tangent has angular variation $`\eta`$ satisfying

```math
                    (r^2\dot\eta)^{\displaystyle\cdot}
                                   = V''(L)\eta/r .
```

The endpoints have $`\eta,r^{3/2}\dot\eta`$ bounded by the local unstable and stable manifold estimates. Thus $`r^2\eta\dot\eta`$ tends to zero at both ends. Its derivative is the nonnegative sum $`r^2\dot\eta^2+V''(L)\eta^2/r`$. Therefore $`\eta=0`$, leaving only the radial flow direction. This gives transversality in the three-dimensional energy shell.

Follow the given curve forward near $`R`$ on the side exiting toward $`A`$. Follow a section curve of $`W^s(R)`$ near the interior $`L`$ homothety **backwards** near $`Q`$ on the side exiting toward $`B`$. The preceding transversality supplies this second curve at any small outward radius on the homothety. For each construction the exit approaches the specified boundary branch as the initial parameter approaches its crossing. In local coordinates straighten the stable and unstable manifolds of the respective saddle to $`x=0`$ and $`y=0`$, with $`x`$ scalar. Invariance gives $`x'=a(x,y)x`$, $`y'=B(x,y)y`$, with $`a`$ bounded below by a positive constant and $`B(0,0)`$ strictly stable. In a fixed quadratic norm $`y`$ decays exponentially. At a fixed small $`|x|`$ exit, the passage time tends to infinity and $`y\to0`$. The sign of $`x`$ can be chosen because the initial curve changes sides. A finite flow along the selected boundary branch reaches a small attracting angular neighborhood of the corresponding Euler point, with incoming radii tending to zero and angular vectors tending to a **nonzero** vector on the boundary branch. The earlier binary along the branch is regular in $`\sigma`$.

At $`A`$ in forward time, and at $`B`$ in reversed time, radius now grows with logarithmic derivative bounded above and below by positive constants. Up to a fixed small radius the shape vector $`(\theta,u)`$ contracts in an adapted quadratic norm, since the radial axis is invariant and the limiting angular matrix is strictly stable. It never vanishes along these nearby orbits. Time in the neighborhood tends to infinity. The angular velocity of its ordinary polar argument has a fixed sign and is bounded away from zero. For the forward clock the numerator is

```math
              \theta V_\theta-(v/2)\theta u-u^2 .
```

Its quadratic part is negative definite since the Euler roots are nonreal, and reversal changes the sign. Thus the two curves spiral in opposite directions. At the fixed radius exits they approach the radial states. Continue to the common section $`v=0`$ near the Euler radial maximum. It is transverse since $`v'=hr<0`$ there on the homothety. In section coordinates $`(\theta,u)`$ each final transport preserves the sign of winding. Its differential at the center is the fundamental matrix of the shape variation, of positive determinant, as the adjustment of hitting time has zero angular contribution there. A smooth local diffeomorphism with orientation-preserving differential at zero changes a lifted polar argument by a bounded amount. The forward lifted angle therefore tends to $`-\infty`$ and the backward one to $`+\infty`$.

For completeness we justify the topology needed at this step. Each sufficiently short punctured parameter interval gives a regular embedded analytic arc in the punctured section, tending to its center. Flow between local transverse sections is a local analytic diffeomorphism. It is injective on these arcs by choosing consecutive entry and exit sections of the two small neighborhoods and a narrow finite flow tube between them. In the first neighborhood one may enter at a fixed small radius which decreases strictly there, and use the first exit at the chosen $`x`$. In the second, a small contracting angular norm gives the entry and increasing radius gives the exit. Each passage has a unique reverse on its image. The finite tube uses the regularized flow. One can discard any earlier turns of the initial curve by restricting it near the assigned parameter. These choices also show that distinct parameter points on either punctured arc correspond to distinct section points.

Lift to the strip coordinates $`(l,\varphi)=(-\log|(\theta,u)|,\arg(\theta,u))`$. On both arcs $`l\to+\infty`$. Take a left edge $`l=l_0`$ arbitrarily far out, and start each arc at its last meeting with that edge. Translate the angular lift of the descending arc by a multiple of $`2\pi`$ so that it starts above the other. At a sufficiently distant right edge their order is reversed because of the opposite angular limits. Stop each at its first meeting with that right edge after its chosen start. The resulting simple compact arcs have interiors in the open strip, and have opposite endpoint order. They have at least one side-changing intersection. Indeed place them in a large rectangle, and use separation by one of the arcs. Interior intersections are isolated by analyticity, since coincidence on an open segment would continue to a common boundary endpoint, contrary to the strict ordering. A change of component therefore requires an odd-order crossing. No monotonicity of the projected radius is necessary.

Projecting that crossing back to the section and then to the original curve gives a crossing of another sheet of $`W^s(R)`$. Advancing $`l_0`$ produces such parameters arbitrarily close to the original crossing. All finite passages have $`r>0`$, since the radial equation preserves positivity. Each new trajectory ends at $`R`$ and has a finite positive remaining physical time there.

Finally choose a compact ordinary subarc of the expanding Euler homothety before its maximum and after its small-radius exit. Take $`4b`$ less than its positive physical duration. The new trajectories follow this subarc with durations tending to the reference duration. They first follow the original orbit on every compact interval before its total collision. These two intervals are in the indicated order, by the diverging saddle passage near $`R`$. In particular the new duration exceeds the original one by more than $`2b`$ for sufficiently close crossings. The same $`b`$ works at every iteration because the Euler passage is fixed. This proves the lemma. $`\square`$

## Fixing the positions and computing successive choices

At $`h=-1`$ use the three positions

```math
                    (0,0,0),\quad (1/2,1/2,0),\quad (1/2,0,1/2).
```

They are equilateral, with $`r_0=\sqrt{W/M}/\sqrt2`$ for pair weight sum $`W=1+2a`$ and total mass $`M=2+a`$. Here $`V(L)+hr_0>0`$. Use the centered isosceles velocities obtained by differentiating the base and height formulas with the fixed initial axes, $`\theta=L`$, $`r=r_0`$, and

```math
              u=\xi,\qquad v=-\sqrt{2(V(L)+hr_0)-\xi^2}.
```

The parameter $`\xi`$ varies in a small open interval about zero. Every state has the same energy and zero angular and linear momenta. For any other prescribed $`h<0`$ decrease the rational placement scale if necessary. At $`\xi=0`$ the inward homothety gives a crossing. Indeed any tangent in the stable sheet would have $`\eta=0`$ initially, and $`r^2\eta\dot\eta\to0`$ at the ending collision. The same positive integral as above forces $`\eta\equiv0`$, contrary to the variation of $`u`$. The whole initial curve is transverse to the flow on this small interval by $`\dot r<0`$.

Here are the effective details of iterating the return lemma. Work in a small, fixed, computable hyperbolic neighborhood of $`R`$. The local stable manifold is an analytic graph with a computable defining function. For instance use the stable counterpart of the contraction in Theorem E. At this saddle the equilibrium and the splitting are computable. With the explicit analytic field, rational interval estimates on sufficiently small boxes give strict Lipschitz and exponential kernel bounds. Iteration with a geometric truncation bound and exponential integration tails computes the graph. See [Graça, Zhong and Buescu, Theorem 9](https://arxiv.org/abs/1201.0164). On a smaller stable patch $`v`$ stays strictly negative, bounded away from zero, and the remaining physical time is computable by (M1). A rational $`b`$ as above is available by integrating on a fixed interior segment of the scalar Euler orbit.

Maintain a computable crossing parameter $`c`$, its computable time $`T_c`$, and a rational interval containing $`c`$ in its interior. In any smaller open interval about $`c`$ search for a closed rational subinterval and a fixed positive rational regularized duration such that

1. the finite flow of the whole subinterval is certified, has elapsed **physical** time $`>T_c+b`$, and lands in the domain of the smaller stable graph,
2. the defining function has opposite strict signs at the two endpoints.

Use the analytic $`\sigma`$ system for this search. Refine interval covers, durations and precision in parallel. A later crossing from the lemma supplies such tests by continuing close enough to $`R`$ and using continuous dependence. The strict elapsed-time and domain tests hold on an entire neighborhood. Signs persist under changes of the fixed regularizing duration because flow preserves the stable manifold and its local sides. The search does not have to compute the rotation count or find a tangency. Within the successful subinterval keep finding strictly interior rational brackets of opposite signs with lengths decreasing at least geometrically. They exist because the defining function after finite transport is analytic with opposite signs. The limit is a computable crossing since zeros cannot accumulate on this compact interval and the signs change arbitrarily near the limit. Its time is computable from the local stable test. The whole chosen closed subinterval survives beyond $`T_c+b`$. Thus all subsequent descendants can be kept in this survival neighborhood.

## Three lower bounds

For a binary input stream start at $`\xi=0`$. For each one at position $`j`$ choose a new crossing by the effective construction within $`2^{-j-3}`$ of the current one, retaining the nested intervals. Keep the current value for a zero. The limit parameter is computable from the stream with a known geometric modulus, irrespective of the effort spent in a finite step. With finitely many ones it is the last crossing and collapses. With infinitely many ones it survives forever, since the retained closed intervals have certified survival times tending to infinity. This gives the many-one reduction of $`\mathrm{FIN}`$. One may perform several successive choices for a single one while retaining the same displacement bound, by first restricting the entire new interval.

For $`\mathrm{Sort}`$ mark input zeros instead. The output sought is one zero per mark followed by ones if the marks stop, or all zeros if they continue forever. Given the extended lifetime of the constructed state and the original stream, at a known crossing with time $`T_c`$ decide between $`T=T_c`$ and $`T\ge T_c+b`$ by the separating midpoint in compactified time. If equal, output ones forever. Otherwise search for the next mark, output a zero, reproduce its computable child and continue. If $`T=\infty`$ this keeps producing zeros. No equality of two unrestricted real names is decided here. The gap is guaranteed by the construction.

Finally, under a finite-ones promise, at a one at position $`j`$ take enough successive children within the displacement budget to ensure that their final time exceeds $`j`$. The finite time of the limiting state gives an integer upper bound on the last one, by any strict integer upper estimate of that time. This gives $`\mathrm C_{\mathbb N}`$ and finishes the proof. $`\square`$

For comparison, at fixed nonnegative energy the virial deadline makes occurrence equivalent to just one all-zero test, and on the finite-collapse promise the remaining time has a computable shrinking upper bound. The negative-energy difficulty is the lack of a bound on how many later excursions must be considered. The construction concerns point particles with Newton's equations and regularized binary continuations. It does not use a rule for departing from an actual total collision.
