# Positive energy without a lineup

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [B, C · Action, straight paths and the first lineup](collision_minimizers.md)
* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)

</details>

In a fixed center-of-mass frame prescribe one noncollinear starting triangle, fix its placement and impose zero angular momentum. We classify all launches at a given positive energy that remain noncollinear at every later finite time. Motion is planar, even when the triangle is initially given in space. A binary counts as a line-up. We also treat ejections that start at total collision.

The existence of expansive minimizers with prescribed behavior at infinity has an extensive theory. See [Polimeni and Terracini, Theorems 1.6–1.8 and Corollary 1.9](https://doi.org/10.1007/s00222-024-01289-7) for the hyperbolic, parabolic and mixed problems and the renormalized action, [Maderna and Venturelli](https://arxiv.org/abs/2410.23164) for hyperbolic Busemann functions and generic uniqueness with **placed** final directions, and the [survey of expansive motions in that existence paper](https://link.springer.com/article/10.1007/s00222-024-01289-7). Our endpoint conditions permit a common orthogonal change of the data at infinity independently of the starting triangle. This imposes zero spin. The issues here are uniqueness for every starting Gram matrix, the complete list of parameters and the collinear alternative. We include the existence estimates in this setting.

## The data at infinity

Use a centered mass-orthonormal velocity matrix $`V`$ with $`\|V\|^2=2h>0`$. Give one of the following specifications, modulo a common orthogonal transformation.

1. **Three distinct velocities.** Require $`Vb_{ij}\ne0`$ for each pair. Prescribe $`V`$ up to congruence, equivalently its Gram matrix.
2. **Two equal velocities.** Let the tied pair be $`i,j`$. Give also a unit vector $`e`$ in the direction of its eventual relative displacement, with the sign convention $`Xb_{ij}=q_i-q_j`$. Put

```math
  \beta_{ij}=\left(\tfrac92 G(m_i+m_j)\right)^{1/3},\qquad
  W=\frac{\beta_{ij}}{|b_{ij}|^2}e\,b_{ij}^t .
```

Thus $`W`$ accounts for that pair alone, leaving its center fixed. The extra datum is just the cosine between $`e`$ and the nonzero outer velocity relative to the pair. Opposite sides of the plane with the same cosine are congruent. In case 1 set $`W=0`$.

**Theorem H.** For every such specification and any initial Gram matrix there is exactly one minimizing ray in Gram coordinates with

```math
                      X(t)=tV+t^{2/3}W+O(t^{1/3}).
 \tag{H1}
```

Here one constant alignment is chosen in (H1). If the initial triangle is noncollinear, its placement determines the initial velocity uniquely. These are exactly all zero-angular-momentum launches from that triangle at energy $`h`$ which never reach a syzygy in forward time. At each tied velocity the different cosines in $`[-1,1]`$ give distinct launches. For three distinct velocities the error in (H1) is $`O(\log t)`$.

For a ray **from total collision**, if the prescribed data span a plane, the ray is noncollinear for all $`t>0`$. If the data lie in a line, order the bodies by their velocities, breaking a tie using $`W`$. The ray is wholly collinear if and only if this ordering passes the Euler test $`\lambda\le9U_*/8`$. Otherwise it is noncollinear at every finite positive time, becoming collinear only in the limit of shape. In all cases uniqueness is up to constant congruence. For placed noncollinear data at infinity the congruence fixes the plane pointwise.

## Necessity of the asymptotic form

A zero-spin arc staying noncollinear on the open half-line is minimizing in Gram coordinates on every finite prefix by Theorem G. For any such minimizing ray (G3) gives a nonzero $`V`$. Distinct velocities imply all gaps grow at least linearly and $`\ddot X=O(t^{-2})`$. Integrating to the limiting velocity gives (H1) with logarithmic error.

In the tied case write $`x=q_i-q_j`$, $`r=|x|`$, $`y`$ for the outer displacement and $`k=G(m_i+m_j)`$. We have $`r=O(t^{2/3})`$ and $`y=t v_o+O(t^{2/3})`$ for $`v_o\ne0`$. Thus $`\ddot y=O(t^{-2})`$ and

```math
      y=t v_o+O(\log t),\qquad
      \ddot x=-kx/r^3+F,\qquad |F|\le C r/t^3 .
```

The last bound uses the derivative of the exterior force, as the whole inner segment is far from the third body. Define the inner specific energy $`e_i=|\dot x|^2/2-k/r`$ and angular momentum $`\ell=x\times\dot x`$. By (G2)–(G3),

```math
        \int_L^{2L} \big(|\dot x|^2+1/r\big)\,dt=O(L^{1/3}).
```

Indeed the mean inner velocity has magnitude $`O(L^{-1/3})`$. Hence the variation of $`e_i`$ on this interval is $`O(L^{-5/3})`$ by $`\dot e_i=\dot x\cdot F`$ and Cauchy–Schwarz. Dyadic summation gives a limit, necessarily zero by the integral estimate. It follows that $`e_i=O(t^{-5/3})`$. Also $`\ell`$ is bounded, since its derivative is $`O(t^{-5/3})`$.

Now $`(r^2)''=4e_i+2k/r+2x\cdot F\ge c t^{-2/3}`$ for some $`c>0`$ eventually. Two integrations give $`r\ge c' t^{2/3}`$ and $`\dot r>0`$ at late times. Then

```math
        \sqrt r\,\dot r=\sqrt{2k+2e_i r-|\ell|^2/r}
                       =\sqrt{2k}+O(t^{-2/3}).
```

Integration gives $`r=\beta_{ij}t^{2/3}+O(1)`$. The direction of $`x`$ has speed $`|\ell|/r^2=O(t^{-4/3})`$, so converges to a unit vector $`e`$ with error $`O(t^{-1/3})`$. This proves (H1). Any two rays with these data differ after alignment by $`O(t^{1/3})`$. The mixing lemma proves uniqueness.

## Existence with no restriction on the initial Gram matrix

Shift the initial time to 1, which affects only bounded terms in (H1). Put $`R(t)=tV+t^{2/3}W`$ and separate the tied inner potential $`U_i`$ from the sum $`U_o`$ of the others. Without a tie use $`U_i=0`$. Then $`\ddot R=\nabla U_i(R)`$. In the tied case $`L_i(R)`$ has just one nonzero eigenvalue, $`2/(9t^2)`$. The other gaps of $`R`$ grow linearly for $`t\ge t_0`$ with $`t_0>1`$ sufficiently large.

Minimize on $`[1,T]`$ between the prescribed initial Gram matrix and that of $`R(T)`$, and align the end to $`R(T)`$. Write $`Z=X-R`$, $`b=\|\dot Z\|_{L^2[1,T]}`$. The norm of $`Z(1)`$ is bounded independently of $`T`$. The tangent inequality in squared lengths and integration by parts give

```math
 \int_1^T (K_X+U_i(X)-K_R-U_i(R))\,dt
 \ge \tfrac12 b^2-\tfrac19\int_1^T\|Z\|^2/t^2\,dt-C .
```

The boundary term at 1 is bounded. Integration by parts at weight $`1/t`$ gives $`\|Z/t\|_2^2\le\|Z(1)\|^2+2b\|Z/t\|_2`$, so the right side is at least $`b^2/18-C(1+b)`$. For $`t\ge t_0`$ the negative part of $`U_o(X)-U_o(R)`$ is bounded by $`C\|Z\|/t^2`$, by the triangle inequality for each gap. Its integral is at most $`C'(1+b)`$ since $`\|Z(t)\|\le C+\sqrt t\,b`$.

Subtract $`\int_1^T(K_R+U_i(R))`$ and $`\int_{t_0}^T U_o(R)`$ from the action. A trial connecting the initial configuration to $`R(t_0)`$ and then following $`R`$ bounds the result above by a fixed constant. The lower bound just proved forces $`b`$ uniformly bounded. Compactness on finite intervals, with $`T\to\infty`$, gives a limiting ray with $`\dot Z\in L^2[1,\infty)`$ and $`Z=o(\sqrt t)`$, the latter by the Cauchy–Schwarz estimate from an arbitrarily late time.

For clarity, each limiting prefix minimizes. The fixed-duration value is continuous at positive durations and arbitrary endpoint Grams. For the upper estimate align convergent representatives by using positive semidefinite square roots and constant orthogonal maps at each end. Compress the trial slightly and add connectors as in Theorem C. For the lower estimate use weak compactness and Fatou's lemma. Thus the limit is a minimizing ray. The asymptotics already proved for any such ray recover the prescribed $`V`$ and $`W`$ since $`o(\sqrt t)=o(t^{2/3})`$. Theorem G now proves the assertion for ordinary noncollinear starts. The two alternatives are classified by intrinsic Gram data. For example in case 2 the angle is recovered from the normalized inner and outer dot product, so different cosines cannot give the same Gram history.

## Which rays from zero stay on a line?

If the data span a plane, a collinear solution is impossible. If the data are collinear there is just one possible ordering, up to reversal. A collinear minimizer would have the Euler initial limit for that order. A strict spectral violation rules it out by the test near zero in Theorem B. For positive energy the compact argument there uses $`v'=\|w\|^2/2+hr`$, and the term $`hr`$ tends to zero at ejection. In particular $`v`$ is positive, nondecreasing and bounded near zero. The same compact limit proof applies.

Suppose now that the ordering passes. First construct a solution by minimizing on the line with this fixed order. The preceding existence argument works in the closed ordering cone. Both reference gaps are positive at late times, a finite-action ordered connector from zero exists, and the same estimates apply. On finite prefixes the value is continuous for endpoints in this cone. Indeed the chord connector can be augmented by $`\delta[u(1-u)]^{2/3}`$ times a fixed strictly ordered configuration, for endpoint distance $`\delta`$, giving action $`O(\sqrt\delta)`$ at duration $`\delta^{3/2}`$. Thus the infinite limit minimizes on the line on every prefix. There are no interior collisions. At an alleged collision either vanishing gap is $`O(\sqrt{|t-t_b|})`$ by finite kinetic action, so its inverse square has infinite integral. Increase both gaps by a small nonnegative smooth bump constant near that point. The kinetic variation is finite and the one-sided derivative of the potential integral is minus infinity by monotone convergence. This contradicts minimality. Estimate (G2) on that line also holds by an ordered bump on the affine chord, so (H1) follows as before.

Write the adjacent positive gaps as $`a,b`$ and masses in order as $`A,m,B`$. The equations include

```math
       \ddot a=G\big[-(A+m)/a^2+B(b^{-2}-(a+b)^{-2})\big] ,
 \tag{H2}
```

and its reverse. This first acceleration decreases with the other gap. Let $`a_0,b_0`$ be the gaps of the **parabolic Euler homothety** from zero for this ordering. Each is a positive constant times $`t^{2/3}`$, measuring time now from collision. At zero both ratios $`a/a_0,b/b_0`$ tend to one by the Euler limit. At infinity both have lower limit greater than one. For an inner tie the coefficient $`\beta_{ij}`$ exceeds that of the corresponding Euler gap, by the positive exterior term in (H2) on the homothety. Other gaps grow linearly.

If the minimum of both ratios were $`s<1`$, say $`a=s a_0`$ at an interior minimum and $`b\ge s b_0`$, then

```math
              s\ddot a_0\le\ddot a\le s^{-2}\ddot a_0 < s\ddot a_0 .
```

The last sign uses $`\ddot a_0<0`$. The same reasoning applies to the other gap. Consequently all three gaps dominate the parabolic Euler gaps. Termwise comparison gives
$`L(X(t))\preceq L(X_{\rm Euler}(t))\preceq\mathrm{Id}/(4t^2)`$.
By (1) every prefix is a global fixed-time minimizer from zero, also in the Gram problem. The uniqueness already proved completes Theorem H. $`\square`$

## The disk of velocities at fixed positive energy

**Corollary H.1.** From every fixed noncollinear triangle, at every $`h>0`$, the set of centered zero-spin velocities giving no future syzygy is an embedded closed disk in the sphere of velocities of that energy and spin. The interior consists of escapes with three noncollinear limiting velocities. On its boundary three open arcs of collinear but distinct limiting velocities alternate with three closed arcs on which a pair has equal limiting velocities. Each closed arc records the extra cosine in Theorem H.

To see the topology of the parameter space start with the closed disk of positive semidefinite velocity Gram matrices of trace $`2h`$. Its three binary points have to be resolved. Near one of them use mass-normalized Jacobi velocities $`x,y`$ for the pair and the exterior body, so $`\|x\|^2+\|y\|^2=2h`$. For $`0<\|x\|<\epsilon`$ use coordinates $`\|x\|`$ and $`(x\cdot y)/(\|x\|\|y\|)`$ in $`(0,\epsilon)\times[-1,1]`$. Adjoin the whole interval at zero, with the specified relative sign convention. Topologically this replaces a cap by a closed rectangle attached along one edge. Indeed the curve $`\|x\|=\epsilon`$ is a straight chord in the velocity Gram disk. Choose disjoint caps. The remaining disk with three rectangles attached along their chords is a closed disk. The interior of the resulting space is precisely the positive definite region.

The correspondence in Theorem H is continuous, including at the added intervals. We prove the only delicate uniform estimate. Near a tie put $`\nu=|Vb_{ij}|`$. Use for the reference $`R`$ in the existence proof an outer displacement linear in $`t`$ as before, and an inner displacement $`r_\nu e`$ with

```math
       \dot r_\nu=\sqrt{\nu^2+2k/r_\nu},\qquad r_\nu(0)=0 .
```

If $`\nu>0`$, $`e`$ points along $`Vb_{ij}`$. If $`\nu=0`$, use the added direction. This choice is continuous at each fixed time after alignment, by inverting the strictly increasing radial time integral. Moreover

```math
 \beta_{ij}t^{2/3}\le r_\nu(t)\le\nu t+\beta_{ij}t^{2/3}.
```

The first bound follows by integrating the parabolic inequality. Insert it in $`\dot r_\nu\le\nu+\sqrt{2k/r_\nu}`$ for the second. For fixed $`\nu>0`$, $`r_\nu(t)-\nu t=O_\nu(\log t)`$ by $`r_\nu\ge\nu t`$. In particular this gives the same data at infinity in the existence argument. The inner force eigenvalue is at most $`2/(9t^2)`$ uniformly. Since the outer speed is bounded away from zero and $`\nu`$ can be kept small, the two outer distances are at least $`ct`$ from a common $`t_0`$ onward. All the preceding bounds on $`\|\dot X-\dot R\|_{L^2[1,\infty)}`$ are therefore uniform. Away from ties take the straight reference, again with uniform constants locally.

Given converging parameters, align these references and the corresponding rays as in the construction. Compactness on prefixes and the bound
$`\|X(t)-R(t)\|\le C(1+\sqrt t)`$
imply that every subsequential limit retains the desired limiting data, even the term of order $`t^{2/3}`$ at a tie. Uniqueness and alignment at the prescribed ordinary start imply convergence of the initial velocities by ordinary dependence on a short interval. This proves continuity. At fixed noncollinear start the centered velocities of zero spin form a real three-dimensional vector space, by the symmetric matrix description. The energy constraint cuts out a sphere. A continuous injection of the compact parameter disk into this sphere is an embedding. The assertion about its interior and boundary follows from invariance of domain. $`\square`$

## A time-direction test

For any zero-spin full-rank orbit starting at $`t=0`$ with $`\dot X(0)=X(0)P_0`$, $`P_0`$ symmetric, a negative eigenvalue $`-\ell<0`$ implies first syzygy or singularity in time at most $`1/\ell`$. This follows directly from $`\dot P\preceq-P^2`$. On a perpetual forward ray, $`P(t)`$ is positive definite at every finite time, since $`\dot P`$ is negative definite. In particular every such velocity is initially expanding. There is no entire zero-spin solution noncollinear at every real time. Applying the positive-definiteness test in the two opposite time directions already gives a contradiction.
