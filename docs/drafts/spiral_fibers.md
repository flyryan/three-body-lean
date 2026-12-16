# Why launch counts can grow near a line

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [E · Two measurements of a direct launch](direct_pair.md)
* [F · First lineups for unequal masses](shape_rays.md)
* [L · Bounding earlier lineups](lineup_bound.md)
* [R · Nearly straight triangles](near_euler.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S · Isolating possible launches](launch_atlas.md)
* [T · Starting on a line](collinear_launches.md)

</details>

Fix any positive masses, gravity $`G`$, size $`r_0>0`$ and energy $`h\ge0`$. Choose one ordering on a line up to reversal. Write $`U`$ and $`\lambda`$ for its Euler potential and unused force eigenvalue at unit radius. Suppose

```math
                 \Omega=\sqrt{8\lambda/U-9}>0 .
```

Call this a spiraling ordering, as the transverse linearized equation has a pair of nonreal roots. At least two orderings satisfy the condition for every choice of masses by Theorem F. In a neighborhood of a nonbinary shape of the ordering take $`a=2\det Y`$ and a local longitude $`b`$ on the shape sphere, where $`Y`$ is the mass-normalized configuration. The longitude is unchanged by reflection across the equator. It can be the arclength of the nearest collinear shape along the ordering. Prescribe center velocity and count distinct velocities at the given placement.

**Theorem U.** For every closed subarc of the ordinary collinear ordering, all sufficiently small $`0<|a|`$ with projected longitude on this subarc give a **finite** number $`N(a,b)`$ of collapsing launches. There are constants $`C_1,C_2`$ independent of the longitude on the subarc and of $`a`$ such that

```math
    \frac{2\Omega}{\pi}\log(1/|a|)-C_1
       \ \le\ N(a,b)\ \le\ C_2(1+\log(1/|a|)).                  \tag{U1}
```

At every ordinary collinear placement in this ordering, including Euler, infinitely many planar collapse velocities leave the line. At zero energy there are exactly countably many. No absence of earlier line-ups or earlier binary collisions is imposed.

**Theorem U.1.** At zero energy there is a leading coefficient at each fixed longitude other than Euler and the turning shapes of (T3). Let $`n(b)`$ be the collinear count (T3). Let $`c`$ be the number of sides of the incoming connections, defined below, that leave Euler on the side of $`b`$. This is a finite positive integer. Then

```math
           N(a,b)=\frac{2\Omega}{\pi}\,c\,n(b)\log(1/|a|)+O(1). \tag{U2}
```

In this assertion a side refers to one side of a parameter on the initial circle. A tangency can contribute two or zero. No assumption of transverse intersection is required. At fixed positive energy, if all incoming intersections for the ordering and all purely collinear terminal matches are transverse, (U2) holds with $`c`$ equal to the number of incoming connections and $`n(b)`$ the number of purely collinear matches at this energy. Each term counted in (U2) has a sequence of ordinary folds with successive absolute heights in ratio tending to $`e^{-\pi/\Omega}`$. Different sequences need not be disjoint.

In particular the hypotheses of Theorem U do not require a mass near equality, a longitude near the central shape, or a generic target. Under them the possible exceptions of Theorem T.1 stay out of a whole neighborhood on the noncollinear side of any ordinary point of the ordering. We do not give numerical widths. Theorem R includes a more specific conclusion on a uniform mass neighborhood up to infinite scaled energy.

## Outgoing sections and compact passages

Use (R3) and similarity so that $`r_0=1`$, replacing $`h`$ by $`h r_0`$. We use increasing log radius only between **ordinary** sections. An intervening binary is treated in regularized time. The map to a prescribed larger radius is analytic near every trajectory with ordinary endpoints and $`v>0`$. Indeed integrate the regularized analytic equations and invert the radius at the terminal ordinary point. Reversing the flow proves local invertibility. The argument still holds at zero energy and on varying the initial scaled energy near zero, by taking the analytic choice of sign for the normalization on the nonnegative side. The orientation of shape is continued through a binary by the actual regularized positions.

Use a first small ellipse about the positive Lagrange pole, with the $`H`$ norm in (S9). Each noncollinear ejection reaching the specified neighborhood can be reflected initially to start from this pole. It crosses the ellipse outwards exactly once. For details, take the entire small closed disk to have $`V<\kappa+\delta`$ as in (S3), so no visit to it is possible after an alignment. The direct velocity field points strictly outward on the ellipse for small radii by (S9). This sign holds on a sufficiently small ellipse uniformly for all $`0\le k\le h`$. Indeed at the pole, in an $`H`$-orthonormal eigenbasis of $`4(\mathrm{Id}-pp^t)H`$, the two angular variations at fixed log radius have separate equations $`z_x=w/v`$, $`w_x=\gamma z/v-w/2`$, $`\gamma>0`$. Each growing variation starts with both signs positive and preserves them, so the disk derivative of the direct field for $`n_x`$ is positive definite in this norm. Compactness and Theorem E give the asserted sign. Label the ellipse by $`\eta`$ on a circle and let $`L`$ be the log radius remaining to the terminal section. Then $`k=h e^{-L}`$ on the ellipse. The two coordinates determine the trajectory up to rotation and our choice of initial reflection.

We record a compactness argument that permits arbitrarily close binaries. On the family under consideration $`d`$ on the starting ellipse is bounded below by $`\kappa+\epsilon`$ for some $`\epsilon>0`$. This follows from strict gain on every nonconstant prefix and compactness. Throughout the remaining arc

```math
             \kappa+\epsilon\le d\le V_{\rm end}\le B,\qquad
             0\le k\le h,\qquad 0 < v_*\le v\le v^* .
```

Here $`B`$ is finite since the terminal subarc is away from the binaries. The same estimates apply on any family of expanding zero-spin arcs with these bounds, even if the initial states do not arise from ejection. The compactness proof in Theorem L uses only a bound on $`|v|`$, scaled energy and zero spin to put these states on a compact regularized set with velocity factor bounded below. In the outgoing direction

```math
            \frac{dx}{ds}=v C(R/r)^{3/2}H_c\Pi
```

in the notation of (L2). This is bounded above. On each full unit of $`s`$ its integral is bounded below uniformly by a positive constant, by compactness and the isolated zeros at binary points. Thus long segments in either clock are long in both, and bounded passages in one clock are bounded in the other. All convergence statements on ordinary sections follow by continuous dependence, including if a preceding point was binary.

On a semi-infinite zero-energy orbit with these bounds, the shape state tends to a single Euler equilibrium at the infinite end. Indeed $`v`$ is monotone with finite limit. A translated limiting solution has constant $`v`$, and on ordinary open intervals this forces constant central shape by (S1). The limit cannot include a binary, since its adjacent ordinary arcs have constant regular shape. The Lagrange value is excluded by the strict lower bound on $`d`$. The limit set in reduced shape and shape velocity is connected, and the Euler equilibria are isolated. The same argument applies at an infinite past end with $`k\to0`$.

In a neighborhood of an outgoing Euler equilibrium of *any* ordering on the zero-energy surface, there is just one growing direction, the longitudinal one. The other longitudinal eigenvalue is negative. Both transverse eigenvalues have negative real part since $`\lambda>U`$, including when they are real or repeated. These facts follow from (L3) with the outgoing sign. The unstable manifold consists of collinear states, since that subspace is invariant and already has the full unstable dimension. If $`k`$ is included as a variable it adds a growing direction and the unstable manifold still lies in the collinear subspace.

It follows that a nonconstant orbit leaving Euler at $`k=0`$ cannot have bounded $`d`$ for the entire future. It stays collinear in the same ordering through every binary, and its $`d`$ grows strictly above the value at this ordering's unique central shape. The preceding limit argument would require it to return to that same shape. This precludes a passage from one very long Euler visit to another.

More precisely consider $`L\to\infty`$ and a convergent sequence of terminal shapes in an ordinary neighborhood, with the displayed bounds. Take a convergent subsequence of initial parameters. Its initial limiting orbit at $`k=0`$ tends to some Euler point. Fix a sufficiently small neighborhood of this equilibrium in the extended shape state including $`k`$, and a fixed length $`S`$ after which the limiting orbit stays strictly inside. Except for a bounded final length, the approximants after $`S`$ stay inside this neighborhood. Otherwise their first exits drift arbitrarily far from both ends. Translation to these exits gives a zero-energy orbit on the unstable manifold with bounded $`d`$ forever, contradicting the preceding paragraph. At an exit the limiting state is ordinary, separated from the equilibrium by the chosen neighborhood. The nontrivial departing state belongs to the unstable manifold because the entire bounded past stays in the small hyperbolic neighborhood.

Translation instead to the terminal end gives a limiting orbit asymptotic in the past to this same Euler point, now with $`k=h e^x`$ for $`x=\log r\le0`$. Indeed all but a bounded final length of its past stays in the Euler neighborhood, and the limit test at $`-\infty`$ applies. Hence the entire limiting orbit is collinear and retains its ordering, even across binaries. Thus if the terminal shapes tend to a specified ordinary collinear placement, the only possible long visit is at the Euler point of **that ordering**. The limiting final motions are the finite list in Theorem T. These sequential arguments give localization on finitely many small neighborhoods after the initial and terminal possibilities have been identified.

## The incoming connections

At $`k=0`$ call a trajectory from the positive Lagrange pole on the small ellipse tending to the given outgoing Euler point an incoming connection. It is incoming to that equilibrium in reduced shape variables. The existence of a topologically transverse connection and the finiteness assertion are known in the collision-manifold formulation. See [Moeckel, Proposition 2 and the discussion on page 17](https://www-users.cse.umn.edu/~rmoeckel/research/SymDyn5.pdf#page=17). We give a winding argument to specify the use of transversality, including a possible contact of higher order.

First take **any** continuous loop of ordinary zero-energy reduced data with $`v>0`$, $`d>\kappa`$ whose oriented shapes wind once on the sphere with the two equilateral poles deleted. These conditions hold on the small section curve. At any finite later log radius its projected loop still winds once. The projected positions vary continuously through binaries, $`r`$ increases to infinity, and the deleted poles cannot occur since $`d>\kappa`$. In the Gram disk join $`p`$ to the desired Euler point by the straight chord. Taking both oriented copies gives a simple path between the two deleted poles. By convexity the potential on it is at most $`U`$. Winding forces each later loop to meet this path. The trajectory up to each such meeting has $`d\le U`$.

Let the log radius at these meetings tend to infinity. The compactness argument just given applies to this arbitrary initial loop, with $`k=0`$ throughout. The limiting terminal motion is collinear. The only collinear point of the path is the selected Euler shape, so the initial limit is a connection to precisely that equilibrium. This works for all three orderings.

On the section circle the set of connections to a given equilibrium is closed. For a converging sequence choose terminal times tending to infinity with terminal states approaching that equilibrium. The same compactness argument forces the limiting direction to connect to it. Near each connection the condition is a single analytic equation: transport to an ordinary point far along the connection and require membership in the local stable hypersurface. No nearby connection to this equilibrium can leave the small neighborhood again. Otherwise translate to a first exit tending to infinite time. The limit is a nonconstant unstable orbit already at $`d>U`$ there, contrary to the bound $`d\le U`$ on a connection. The analytic equation cannot vanish along an interval, since otherwise it continues around the circle by closedness and local analyticity, contradicting existence for the other orderings. There are only finitely many connections.

There must be a connection at which the defining scalar **changes sign**. Otherwise perturb the initial loop slightly near each of the finitely many contacts, towards the side on which it already lies. The local stable sheet is a smooth hypersurface in the full initial state space by invertible transport, so this perturbation can be made using its local normal coordinate and a bump. Keep $`v>0`$, $`d>\kappa`$ and the winding. The local description proved above holds also for arbitrary nearby initial states, so the perturbed loop avoids all connections to the selected equilibrium. This contradicts the loop argument. No nonvanishing derivative is inferred from the sign change.

At a connection distinguish the two sides of its parameter $`\eta`$ on the ellipse. Each has a definite sign relative to the stable sheet. Orient that sign by the growing direction toward increasing longitude in the given ordering. This defines the sides counted in (U2). Following the unstable collinear motion through bounces cannot move it to the other side of Euler, since $`d>U`$. At a sign-changing connection there is one parameter side for each direction.

## Matching with two free end variables

Fix one incoming connection and one collinear terminal solution at a longitude $`b_0`$ under consideration. Fix $`S,D`$ large enough to put the motion after $`S`$ and before the last $`D`$ units near Euler, as above. Both cuts are ordinary. Increase $`D`$ so $`k_d=h e^{-D}`$ is small. Put $`T=L-S-D`$ and use $`s`$ for the log radius measured from this first cut, so $`k=k_d e^{s-T}`$. Write the local equations in the coordinates $`q=(u,y)`$ of (R4), with $`y=(l,z)`$, $`z`$ transverse and $`\beta=\Omega/4`$. Denote the transported data after $`S`$ by

```math
         (u_{\rm in},Y_{\rm in})(\eta,k_d e^{-T}).
```

These are analytic, even if the limiting connection passed through earlier binaries. We have absorbed the fixed factor $`e^{-S}`$ in the entrance energy into the map. Use the following boundary conditions on the middle piece:

```math
       y(0)=Y_{\rm in}(\eta,k_d e^{-T}),\qquad u(T)=\alpha .
```

Unlike a boundary condition prescribing the final longitude, these conditions need no projection of either curve to have a nonzero derivative.

Use the integral equations (R7) with these fixed boundary terms. Their contraction estimate gives a unique small solution for every large $`T`$ on small fixed neighborhoods of $`(\eta_0,\alpha_0)`$ determined by the two reference orbits. For this solution write

```math
 \begin{split}
 I_T(\eta,\alpha)&=u_{\rm in}(\eta,k_d e^{-T})-u(0),\\ B_T(\eta,\alpha)&=b_{\rm fin},\qquad
 A_T(\eta,\alpha)= e^{T/4}a_{\rm fin}.
 \end{split}
```

The last two quantities are evaluated after the fixed terminal passage of length $`D`$, with a local continuous choice of longitude. We need precisely

```math
             I_T=0,\qquad B_T=b,\qquad A_T=\pm |a|e^{T/4}.
                                                                    \tag{U3}
```

In particular no condition is imposed at intermediate rank drops.

We spell out the uniform estimates used for counting zeros. Denote the local stable graph at $`k=0`$ by $`u=\mathcal S(y)`$. Let $`B(\alpha)`$ be the longitude on the extended unstable orbit with $`u=\alpha`$ at the right cut, $`k=k_d`$, followed to the endpoint. Then

```math
 \begin{split}
 I_T&=i(\eta)+O(e^{-cT}),\qquad
       i(\eta)=u_{\rm in}(\eta,0)-\mathcal S(Y_{\rm in}(\eta,0)),\\ B_T&=B(\alpha)+O(e^{-cT}),\\ A_T&=C(\eta,\alpha)\cos(\beta T)+
            F(\eta,\alpha)\sin(\beta T)+O(e^{-cT}).
 \end{split}                                                       \tag{U4}
```

Here $`c>0`$ may be reduced at each use. The function $`i`$ has an isolated zero of some finite order $`m\ge1`$. The function $`B-b_0`$ has an isolated zero of some finite order $`n\ge1`$. Indeed the local unstable graph at $`k_d`$ is part of a connected analytic collinear graph containing the Euler state. The cubic continuation argument of Theorem T.1 excludes an open interval of constancy, also at $`k_d=0`$. The analytic amplitude satisfies $`C^2+F^2>0`$ near the reference parameters.

For the estimates take $`q_-`$ on the stable graph with $`y(0)=Y_{\rm in}(\eta,0)`$ and $`q_+`$ on the unstable graph with $`u(0)=\alpha`$, $`k(0)=k_d`$. They lie on opposite half-lines. Both and their relevant tails decay exponentially away from their finite boundaries, as in (R6). The residual of their sum in the integral equations is exponentially small by the same product estimate as in (R6). Thus the solution differs from this sum by that amount. To obtain the last equation of (U4) one removes the scalar decay and splits the transverse transport at $`T/2`$ as in (R8). The entering transverse vector is nonzero at the connection, since a collinear motion cannot come from the pole. The final transverse row is nonzero by local invertibility of the terminal transport. Indeed that map commutes with reflection and its derivative along a collinear trajectory is an isomorphism on the two odd directions. This argument uses only ordinary initial and final sections, including when there was a binary in between. The two limiting matrices multiplying the rotation are invertible. This proves the amplitude assertion.

The estimates apply holomorphically on fixed small complex neighborhoods of $`\eta_0,\alpha_0`$ and for $`T=N+t`$, $`|t|<2`$, as $`N\to+\infty`$ through the integers. In the errors replace $`T`$ by $`N`$. Here are details. The analytic half-line orbits extend to bounded imaginary times along their tails, with the same exponential decay up to a constant. For instance start at a large real time and follow the bounded imaginary interval by the analytic equation, using that the field vanishes at the equilibrium. The initial compact parts admit a strip of positive width. When restricting to $`s=pT`$ with $`0\le p\le1`$ the imaginary part near a finite boundary tends uniformly to zero on each such compact part, also for $`s-T=(p-1)T`$. Small complex boundary data are allowed by the analytic stable and unstable graphs or directly by the half-line contraction. In the stretched variable $`p`$, the kernel norms are uniformly integrable because their bounds are constants times $`|T|e^{-c\mathop{\mathrm{Re}}\nolimits(T)|p-p'|}`$. Rotation through the imaginary part contributes only a bounded factor. Consequently the residual and the contraction estimates persist. On each half-interval the integral of the coefficient error in the transverse equation is still exponentially small. Rotation removed, the limiting matrices are obtained on the real half-lines and the remaining integrals along the terminal imaginary segments are exponentially small. This proves (U4) with complex parameters. It also proves the estimates for any fixed number of derivatives on smaller neighborhoods by Cauchy's formula.

## Upper bound through multiple contacts

Fix the ordinary longitude $`b_0`$. By the compactness argument any matches for $`L`$ arbitrarily large and $`b\to b_0`$, $`a\to0`$ localize at the finitely many pairs just described. The bounded $`L`$ part has a uniform bound on its number of matches near that placement as long as $`a\ne0`$, by the local version of Theorem T.1. The first consequence of (U4) for a long match is

```math
                        T\le4\log(1/|a|)+O(1).
```

We show that each unit interval $`N\le T\le N+1`$ contributes only a bounded number, uniformly even if $`m`$ or $`n`$ exceeds one.

If such a bound failed in all sufficiently small neighborhoods at large length, take a sequence with $`N\to\infty`$ and $`b\to b_0`$. Pass to a subsequence with $`\beta N`$ converging modulo $`2\pi`$ to $`\phi`$ and $`\pm |a|e^{N/4}`$ converging to a finite real $`A`$. Use either sign separately. The three holomorphic equations in $`(\eta,\alpha,t)`$ then converge uniformly on smaller closed polydisks to

```math
       i(\eta)=0,\qquad B(\alpha)-b_0=0,\qquad
       H(\eta,\alpha,t)=
       C(\eta,\alpha)\cos(\phi+\beta t)+F(\eta,\alpha)\sin(\phi+\beta t)
                         -A e^{t/4}=0 .
```

At $`(\eta_0,\alpha_0)`$ the last function of $`t`$ is not identically zero, including for $`A=0`$.

For clarity, one can count without a transversality hypothesis by two contour products. Use small disks isolating the first two zeros and a disk centered at $`t=0`$ of radius between 1 and 2 free of zeros of $`H(\eta_0,\alpha_0,\cdot)`$ on its boundary. For all sufficiently large indices there are exactly $`m`$ zeros of the first approximating equation in the $`\eta`$ disk at each $`(\alpha,t)`$, counted with multiplicity. Multiply the second and third left sides separately over these zeros. The products are holomorphic, including at coincidences. For each power sum of the evaluated function integrate its power times the logarithmic derivative of the first left side over the circle with factor $`1/(2\pi i)`$. Newton's identities give the product. These formulas also give uniform convergence to $`(B(\alpha)-b_0)^m`$ and $`H(\eta_0,\alpha,t)^m`$ respectively. The first product has $`mn`$ zeros in the $`\alpha`$ disk for each $`t`$. Multiplying the second product over these gives a holomorphic function of $`t`$ tending uniformly to

```math
                       H(\eta_0,\alpha_0,t)^{m^2 n}.
```

Every common root yields a zero of this last product. Rouché's theorem bounds the number of these zeros by a fixed finite number. For each such $`t`$ at most $`mn`$ values of $`\alpha`$ and then at most $`m`$ values of $`\eta`$ need to be considered. Spurious coincidences in the elimination can only enlarge the bound. This excludes the proposed sequence. Neighborhoods can be taken with closures inside the isolating charts, by the localization already proved. Summing over both signs, the finitely many charts and the logarithmic length range proves the upper bound locally.

## Lower bound

Choose a sign-changing connection and the no-binary collinear terminal match of Theorem T. For the latter $`B'(\alpha_0)\ne0`$. Thus we may first solve $`B_T=b`$ uniquely for $`\alpha`$ near $`\alpha_0`$, uniformly in $`T`$ large, $`\eta`$ nearby and $`b`$ near $`b_0`$. Choose a small closed $`\eta`$ interval straddling the connection, with opposite strict signs of $`i`$ at its ends. On these two sides $`I_T`$ still has those signs. At successive maxima and minima of the leading sinusoid at $`(\eta_0,\alpha_0)`$ take lengths $`T_j`$ spaced $`\pi/\beta`$ apart. Shrink the parameter intervals and take the first $`T_j`$ sufficiently large. The alternating strict signs of $`A_T`$ on those cuts then persist throughout the $`\eta`$ interval with absolute values bounded below by a positive constant $`2c_0`$.

For every $`j`$ with $`|a|e^{T_{j+1}/4}\le c_0`$, and for each of the two signs in (U3), the two remaining equations have a zero inside the corresponding rectangle in $`(\eta,T)`$. Indeed the boundary values are homotopic off the origin to the two centered coordinate functions, with suitable signs, by a straight-line homotopy. Their winding prevents a zero-free extension over the rectangle. Different rectangles and signs give distinct matches for $`a\ne0`$. The first section recovers the parameters uniquely, and for noncollinear placement the actual velocity determines the sign of the final orientation relative to the initial pole. Thus the count is at least

```math
               2\frac{\beta}{\pi}\,4\log(1/|a|)-O(1).
```

Taking a finite cover in longitude proves (U1) uniformly on the specified closed subarc. At $`a=0`$ every such rectangle gives a motion leaving the line, distinct even modulo reflection at the prescribed line. Countability in the plane at $`h=0`$ follows from Theorem T. This proves Theorem U. $`\square`$

## The coefficient away from turning values

When both scalar zeros in (U4) are simple, solve $`I_T=0`$, $`B_T=b`$ by the implicit function theorem near the chosen pair. In the product neighborhood all solutions for large $`T`$ are described by one branch tending exponentially to that pair, with two derivatives in $`T`$. This applies at any $`h\ge0`$ under the stated transversality conditions. The signed height along the branch has precisely the expansion (R8). Its successive ordinary folds and the number for the two signs together are therefore as in (R1) and (R2).

At $`h=0`$ fix $`b`$ different from Euler and all the turning values. Every terminal scalar zero is simple by (T1) and (T3). Solve $`B_T=b`$ for $`\alpha`$ first. To include a multiple incoming contact straighten the local stable graph by $`U_0=u-\mathcal S(y)`$, choosing the sign as in the definition of sides. Since $`k=0`$ the equation has the exact form

```math
             (U_0)_s=(\nu+g_0(q))U_0,\qquad g_0(q)=O(|q|).
```

Use this on the mixed solution. Then $`I_T=0`$ is equivalent to

```math
          i(\eta)=e^{-\nu T}K(\eta,T),\qquad
          K=U_0(T)\exp\left(-\int_0^T g_0(q(s))\,ds\right).
                                                                    \tag{U5}
```

By the exponential sum estimate of (U4), the integral tends exponentially to the sum of the two half-line integrals. Indeed the product of their decaying tails has exponentially small integral, and so does the error in the mixed solution. The argument in complex neighborhoods gives the derivative estimates as well. Thus $`K`$ tends to an analytic function nonzero at $`\eta_0`$. Its sign there is that of the departing collinear branch, since this is a noncentral endpoint and the unstable graph intersects the stable graph only at Euler. In particular all terminal visits in (T3) at this $`b`$ have the same sign.

Write $`i(\eta)=(\eta-\eta_0)^m i_0(\eta)`$ with $`i_0(\eta_0)\ne0`$. Every nearby real solution of (U5) has $`\eta-\eta_0=e^{-\nu T/m}w`$ with $`w`$ bounded. The rescaled equation tends exponentially with two derivatives to

```math
                  w^m i_0(\eta_0)=K(\eta_0,\infty).
```

Its real roots are simple, one per parameter side of the required sign. Each gives exactly one branch for large $`T`$, by the implicit function theorem, and compactness excludes others. On each branch (R8) and its two derivative estimates still hold. Each has nonzero derivative in the eliminated coordinates for every sufficiently large finite $`T`$. In particular the longitude can be used as an independent output coordinate, so the extrema in $`T`$ are ordinary folds of the original placement map. More explicitly, the mixed problem uses the stable incoming data and the final growing coordinate as boundary values. Invertibility of the Jacobian of $`(I_T,B_T)`$ in $`(\eta,\alpha)`$ excludes a nonzero variation of the initial angle at fixed length preserving the longitude. Such a variation would solve the linearized mixed equations with these two zero residuals.

Distinct pairs of limits may be taken in disjoint neighborhoods by separating either the entrance angles or the terminal collinear states. The finite initial length range contributes only a bounded count. Summing the count of (R8) over the resulting branches proves (U2), including the stated fold ratios. $`\square`$
