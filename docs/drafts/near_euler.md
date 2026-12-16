# Nearly straight triangles

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [B · Action, straight paths and the first lineup](collision_minimizers.md)
* [F · First lineups for unequal masses](shape_rays.md)
* [H · Positive energy without a lineup](escape_rays.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)
* [K · How the number of launches changes](collapse_count.md)
* [L · Bounding earlier lineups](lineup_bound.md)

</details>

A single open set of masses suffices for arbitrarily large finite multiplicities. Both the placement and the masses can break every reflection symmetry. The energy can be strictly positive. In this regime the exceptional placements where two velocities merge have a precise limiting spacing.

Work with $`G=1`$, one ordering, and fixed center velocity. Use mass-orthonormal coordinates, $`r=\sqrt I`$ and $`Y=X/r`$. On the oriented shape sphere let $`a=2\det Y`$ and take a smooth signed longitude $`b`$ along the equator measured from the Euler shape for this ordering. Use the continuation of this longitude normal to the equator. Thus reflection of the physical plane reverses $`a`$ and leaves $`b`$ unchanged. A sign choice of the physical plane is immaterial. Denote the Euler potential on the unit sphere by $`U`$ and the unused eigenvalue by $`\lambda`$ as in Theorem B. Write

```math
                  \Omega=\sqrt{8\lambda/U-9}.
```

At equal masses $`\Omega=\sqrt{51/5}`$. We work where it is positive.

**Theorem R.** Fix any finite $`K\ge0`$. There is a neighborhood of the equal unit masses and a number $`\delta>0`$ with the following properties. For each triple of masses in that neighborhood, each starting size $`r_0>0`$, energy $`0\le h r_0\le K`$ and longitude $`|b|<\delta`$, consider the entire set of collapse velocities from a triangle with $`0<|a|<\delta`$. Count different centered velocities, with no restriction on time or on earlier encounters.

1. Their number is finite. No such motion has an intervening binary. Uniformly in the indicated data, the count satisfies

```math
              N(a,b,h r_0)=\frac{2\Omega}{\pi}\log(1/|a|)+O(1).
              \tag{R1}
```

2. Apart from a fixed finite set of early branches described below, all changes in the count occur at **ordinary folds**. For fixed masses, $`b`$ and $`h r_0`$, the late transition levels $`A_j>0`$ decrease to zero, with

```math
             \frac{A_{j+1}}{A_j}\longrightarrow e^{-\pi/\Omega}.
             \tag{R2}
```

For all sufficiently small positive $`|a|`$, only these late folds can give critical values. At each one the count increases by two as $`|a|`$ decreases through the level, taking the intermediate value exactly at the fold. In particular for the same fixed masses, longitude and scaled energy, all sufficiently large odd counts occur at regular triangles and all sufficiently large even counts at folds. The starting level for this last assertion may depend on the fixed data.
3. For the equal unit masses on the isosceles meridian of Theorem K, the number is finite for **every** $`0<H<\sqrt3/2`$ at any $`h\ge0`$. The asymptotic in that theorem holds also with $`h r_0`$ any fixed finite nonnegative value, and hence with any fixed nonnegative energy and base one.

Here the neighborhoods are obtained by a compactness argument. No numerical width is asserted. The statement does not concern collinear starting data. For the coefficient in (R1) it matters that there is only one long passage, with two possible signs of the final height. A construction of many passing trajectories would alone give no upper bound.

## A section of outgoing motions

Use the ejection direction. By similarity set $`r_0=1`$, replacing $`h`$ by $`h r_0`$. Write $`k=hr`$, $`v=\sqrt r\,\dot r`$ and $`w=dY/d\tau`$ horizontally, where $`dt=r^{3/2}d\tau`$. Use the shape metric, one quarter of the unit sphere metric. Put $`V=\mathcal U(Y)`$, $`d=v^2/2-k`$. The radial identities and shape equation in the independent variable $`x=\log r`$ are

```math
 \frac{dY}{dx}=\frac{w}{v},\qquad
 \frac{\nabla w}{dx}=\frac{\nabla V}{v}-\frac w2,\qquad
 v=\sqrt{2(V+k)-\|w\|^2},\qquad
 \frac{dd}{dx}=\frac12\|w\|^2,\qquad \frac{dk}{dx}=k .
 \tag{R3}
```

Here $`Y`$ in shape equations denotes its shape class, and $`\nabla w/dx`$ is covariant differentiation. In particular the system is analytic in ordinary local coordinates when the gaps and $`v`$ are positive.

Each noncollinear ejection has an initial direct segment at a Lagrange pole, by the collision-limit and direct-tail results. Reflect so its initial orientation is positive. In a sufficiently small shape neighborhood the direct velocity field at size one and scaled energy $`k`$ is analytic jointly in shape, masses and $`k`$ by Theorems A and E. The direct graph at other sizes follows by similarity.

Choose a small fixed circle enclosing the pole, translating its center with the masses in smooth disk coordinates. It can be used as a **first** section, crossed strictly outwards by every ejection under consideration. Here is a justification uniform for $`0\le k\le K`$. For equal masses, the shape derivative of the direct field at the pole in the variable $`x`$ is a positive scalar times the identity. The two shape modes coincide by the order-three symmetry and reflection. Along the positive-energy homothety their linear equation in orthonormal shape coordinates is

```math
                 y_x=p/v,\qquad p_x=\gamma y/v-p/2,\qquad \gamma>0,
```

with $`v=\sqrt{2(\kappa+k)}`$. The growing mode as $`x\to-\infty`$ has $`y,p>0`$ and both stay positive by the equation. This is the derivative of the direct graph: the tangent modes from the local collision chart have just this growing initial condition, and the size direction has zero shape variation on the homothety. At $`k=0`$ it is the positive eigenmode. Compactness and continuity of the graph make the symmetric part strictly positive on a uniform small neighborhood, also for nearby masses. The radial derivative in the translated disk coordinates is therefore positive away from the pole. Every point on the circle at every chosen radius is reached by the unique initial direct arc, which must stay inside the circle up to that point. Indeed the direct field points outward all along the circle. No homothety has the requested endpoint.

Parametrize the crossing by angle $`\eta`$ and radius $`e^{-L}`$, $`L>0`$. Take the direct data there at $`k=h e^{-L}`$ and integrate (R3) for length $`L`$. To match the endpoint up to orthogonal alignment the tests are $`b_{\rm fin}=b`$, $`|a_{\rm fin}|=|a|`$. A match with $`a\ne0`$ gives exactly one velocity at the specified triangle. The rotation or reflection aligning the final full-rank configurations is unique on the plane. Conversely given the velocity we recover the whole motion and hence the first section. This also gives smooth local coordinates on the collapse manifold with size and overall rotation added back at noncollinear endpoints. Recovery of the first section is smooth by transversality and the local direct chart. The two possible final signs are counted separately.

## Compactness and exclusion of other approaches

All normalized gaps on the motions in question are bounded below by a fixed positive number after shrinking the neighborhood. For clarity, at equal masses and the Euler endpoint the bounds through (K3) hold with the same strict margins as for the noncollinear endpoints of Theorem K. For nearby data use $`d\le V_{\rm fin}`$ and the second gap estimate there down to the level $`0.30`$. The step bounds and the return cost have strict slack. They persist for close masses: identify the unit shape spheres by mass Jacobi coordinates and use the normalized length of the corresponding Jacobi column times $`\sqrt2`$ as $`s`$. Its gradient bound is unchanged. On each band bounded away from a binary the potentials converge uniformly wherever all gaps are bounded below. For the lower bound on a whole band one may first discard neighborhoods of the other binaries where the potential exceeds the required finite bound uniformly. The initial values of $`s`$ tend to 1, so one may omit the first mesh interval of the descent or shorten it continuously to start below the initial value. In the latter argument take a fixed level sufficiently close to 1 that the finite recursion still has strict slack. The final gaps exceed $`0.40`$. Thus a visit to $`0.30`$ and return are excluded. This proves the claimed compactness, since $`d\ge\kappa`$ also bounds $`v`$ away from zero and the energy bounds all velocities in (R3).

At exactly equal masses with final shape the chosen Euler point, the symmetry argument of Theorem K applies including at this collinear endpoint. On the inner meridian all orbits stay between the two poles, since $`d`$ increases strictly and their pole potential is $`\kappa`$. They cannot reach Euler with zero transverse velocity on a finite segment. The derivative of terminal longitude with respect to initial section angle along this meridian is nonzero on every finite segment ending at Euler. In fact (K5) still holds in $`\tau`$ at positive energy since the added radial energy changes only the damping, and $`\|w\|^2\le2(V-\kappa)`$ still holds. Start with positive transverse coordinate and transverse derivative on the small circle, by the positive derivative of the direct field and the symmetries. The integrating factor keeps the variation and its derivative positive. At the meridian the first variation of the radial motion in this variation is zero by symmetry, so fixing $`x`$ instead of $`\tau`$ gives the same shape variation.

Consequently, on any fixed bounded range of $`L`$, in a small neighborhood of all possible matches the longitude equation can be solved for $`\eta`$ as an analytic function of $`L,b,h`$ and the masses. At the reference data the remaining signed-height function is analytic in $`L`$ and not identically zero. Indeed on the meridian it continues to $`L=0`$ where the section has nonzero height, with no singularity along the way. At every reference zero some finite-order derivative is nonzero. Retain this sign on a smaller chart and apply Rolle's theorem. Compactness gives a uniform finite bound for the number of matches in the bounded range. In the same way the critical points in that range have only finitely many heights for each choice of the parameters. One may work with finitely many relatively compact charts and extend them a little past the cut values of $`L`$.

Consider now a sequence of matching arcs with masses tending to the unit values, $`a,b\to0`$ and $`L\to\infty`$. At the beginning of the interval, in time $`s=x+L`$ from the section, any limit is an entire forward zero-energy shape orbit, with $`d\le U_{\rm eq}=5/\sqrt2`$ and gaps uniformly positive. It must approach an Euler shape. Indeed the square velocity is integrable by (R3), the vector field and its first derivatives are bounded, and hence $`w\to0`$ and $`\nabla V\to0`$ by uniform continuity. The limiting set is connected, the central shapes are isolated, and the strict gain of $`d`$ rules out a Lagrange pole.

This limit is the inner symmetric orbit of (K4). To see this, a nonsymmetric orbit cannot stay forever in its original hemisphere by Theorem F. After first contact it still has $`d>3.40`$ and, as in (K3), cannot have a gap minimum $`\le0.61`$ since its limiting gaps are at least $`1/\sqrt2`$. Thus it cannot reach a binary meridian after first contact. The sector equation forces its longitude strictly away from the Euler edge, precluding an Euler limit. Before first contact it could not meet a symmetry meridian except by being symmetric. The outward symmetric branch toward a binary cannot remain on the compact set, since it cannot return across its pole. This leaves the inner branch.

Once the limit orbit has reached a sufficiently small neighborhood of its Euler limit, the entire remaining segment of the approximants stays in any prescribed slightly larger neighborhood in shape and shape velocity, provided the entrance is taken late enough. Otherwise take a sequence of later first exits. The remaining available increase in $`d`$ tends to zero as the entrance times tend to infinity because the endpoint bound tends to $`U_{\rm eq}`$. On any fixed-length segment ending at the exit the integral of $`\|w\|^2`$ would tend to zero, so a limiting segment is constant in shape and central by (R3), even when $`k`$ is varying. An exit selected at a small fixed distance from any central shape with zero velocity contradicts this. If an exit were too soon for a full segment, compact continuous dependence at a central state gives the same contradiction. Thus the Euler ordering must be the requested one.

These sequential arguments give uniform localization. For a prescribed small Euler neighborhood, choose a sufficiently large fixed entrance time $`S`$ on the reference connection and an arbitrarily small neighborhood of its initial section point. After increasing the lower cutoff for $`L`$ and shrinking the mass and endpoint neighborhoods, every long match begins in that section neighborhood and stays in the Euler neighborhood from $`S`$ to the end. Otherwise the sequences just considered would violate one of these properties. We next solve the entire long portion, including its dependence on length.

## Matching the growing longitudinal mode

Use shape and shape-velocity coordinates centered at the Euler state, with two coordinates each even and odd under reflection across the equator. At $`k=0`$ the longitudinal linearization in (R3) has eigenvalues $`\nu>0`$ and $`-\xi<0`$, since the ordered potential has a strict minimum with positive second derivative on the circle. In the transverse plane the eigenvalues are $`-1/4\pm i\beta`$, $`\beta=\Omega/4`$, by the area equation of Theorem L with outgoing $`v=\sqrt{2U}`$. Make a real linear change separately in the two planes, varying smoothly with the masses. Write $`u`$ for the growing scalar, $`l`$ for the decaying longitudinal scalar, $`z\in\mathbb R^2`$ for the transverse pair, $`y=(l,z)`$ and $`q=(u,y)`$. With $`J`$ the quarter-turn matrix the equations are

```math
 \begin{split}
  u_x&=\nu u+f(q,k),\\ y_x&=A y+g(q,k),\qquad A=\mathop{\mathrm{diag}}\nolimits(-\xi,-\mathrm{Id}/4+\beta J),\\ f(0,k)&=g(0,k)=0,\qquad \|D_q(f,g)\|\le C(|q|+k).
 \end{split}                                                   \tag{R4}
```

They are analytic locally. The last estimate is used only at small $`k`$. For fixed larger $`k`$ the Euler state is still a solution and reflection still commutes with the field.

Remove the first $`S`$ units after the section and the last $`D`$ units before the endpoint, with $`S,D`$ fixed large. Denote the middle length by $`T=L-S-D`$, set $`s=0`$ at its left edge, and put $`k_d=h e^{-D}`$. Then $`k=k_d e^{s-T}`$. The initial curve and the condition on the terminal longitude have equations

```math
                  y(0)=F(u(0),k_d e^{-T}),\qquad u(T)=G(y(T),b,h).
                    \tag{R5}
```

The suppressed mass dependence is smooth. These equations follow by the implicit function theorem. At the left, the section-angle variation on the reference orbit projects nontrivially onto $`u`$ by the positivity from (K5). More explicitly the angular coordinate $`n_2`$ and its rate in $`x`$ vary with positive signs. One may use those two as longitudinal variables near the reference Euler point. The growing eigenvector has components of the same sign and the decaying one of opposite signs. Projection onto the former is therefore positive. The derivative of the decaying variable divided by that of the growing variable stays bounded independently of large $`S`$. The transverse variation is zero by interchange symmetry. At the right, the longitude derivative along the growing mode is positive from the Euler variational equation $`b_x=p/v`$, $`p_x=V_{bb}b/v-p/2`$ in an orthonormal longitudinal coordinate. Both signs are preserved also over the part with large $`k`$. The derivative on the decaying mode divided by that on the growing mode stays bounded independently of $`D`$, since a fixed positive multiple of the growing vector dominates both signs of the decaying vector componentwise, and the linear transport preserves the positive quadrant. The longitude derivative in transverse variables is zero at the Euler state. Thus the local Lipschitz constants in (R5) can be taken bounded by a common $`M`$ after shrinking the charts. At the left we work around the actual finite entrance point of the connection, not necessarily around $`u=0`$.

We give the details of the long-interval estimate. First take the left half-line problem for $`k=0`$, with the left boundary of (R5) and a solution staying small for $`s\ge0`$. At equal masses this is the reference orbit. At nearby masses it persists uniquely nearby. In fact the local stable manifold is a graph of $`u`$ over $`y`$ with arbitrarily small slope near zero, transverse to $`y=F(u,0)`$ by the bound just obtained. Call this solution $`q_-(s)`$. Next take the right half-line $`t=s-T\le0`$, $`k=k_d e^t`$, requiring the right boundary of (R5) at $`t=0`$. The unstable manifold of the extended equilibrium $`(q,k)=(0,0)`$ is a graph of $`y`$ over $`(u,k)`$ with small slope. Reflection and uniqueness give $`z=0`$ on it. Its slice at $`k=k_d`$ intersects $`u=G(y,b,h)`$ transversely, giving a unique nearby solution $`q_+(t)`$, with $`q_+=0`$ at $`b=0`$. Both statements are ordinary hyperbolic stable and unstable manifold assertions. Their estimates, including derivatives in the time variable through any fixed finite order, give

```math
              |q_-(s)|\le C e^{-c s},\qquad
              |q_+(t)|+k_d e^t\le C e^{c t}\qquad (c>0).
```

The first arc has nonzero transverse pair on every finite section. Otherwise (R4) and reflection would force collinearity throughout.

For all sufficiently large $`T`$ there is exactly one local match and, in the stretched variable $`p=s/T\in[0,1]`$, it satisfies

```math
 q(Tp)=q_-(Tp)+q_+(T(p-1))+O_{C_T^2}(e^{-c' T}) .               \tag{R6}
```

Here the error and its first two length derivatives at fixed $`p`$ are bounded uniformly, with a possibly reduced exponent $`c'>0`$. To verify this, let $`\alpha=u(0)`$ and $`\omega=y(T)`$ be unknowns. Given trial values of these two, solve the pair of integral equations with fixed mixed boundary values

```math
\begin{split}
 u(s)&=e^{-\nu(T-s)}G(\omega,b,h)-
       \int_s^T e^{-\nu(\sigma-s)} f(q(\sigma),k(\sigma))\,d\sigma,\\ y(s)&=e^{As}F(\alpha,k_d e^{-T})+
       \int_0^s e^{A(s-\sigma)} g(q(\sigma),k(\sigma))\,d\sigma .
\end{split}                                                       \tag{R7}
```

The integral operators have sup norms bounded by a common constant. Choose the Euler neighborhood and upper bound on $`k_d`$ so small that their product with the Lipschitz bound in (R4) is $`\epsilon`$ with $`\epsilon(1+M)`$ as small as needed. These choices are compatible with increasing $`S,D`$ by the derivative bounds above. The trial solution is a contraction in $`q`$. Its Lipschitz constant with respect to the trial boundary inputs is at most $`C M/(1-\epsilon)`$, using the maximum of the two block norms. Reading off $`(u(0),y(T))`$ multiplies the direct boundary dependence by $`O(e^{-c T})`$ and the integral dependence by at most $`\epsilon`$. So this second map is also a strict contraction for large $`T`$.

For precision on existence in the local domains, center the construction at the displayed sum in (R6). The residuals in (R7) and both boundary equations are exponentially small. The left and right equations hold separately, their cross terms are bounded by
$`C|q_-(s)|(|q_+(s-T)|+k_d e^{s-T})`$, and the opposite tails and $`k_d e^{-T}`$ at the boundaries are exponentially small. First take fixed small closed balls for the trial boundary inputs within the charts, then a ball in function space large enough to absorb their Lipschitz effect but still in the Euler neighborhood. For large $`T`$ the residuals fit inside the strict contraction margins. This proves existence. The same difference estimates apply to any two matches staying in the chosen neighborhoods, giving uniqueness throughout. The right-end chart contains all localized matches by taking the late entrance sufficiently close to Euler, or directly by continuous dependence over the fixed last $`D`$ units and the compactness argument. The left-end chart contains them by localization on the initial section.

Finally the differentiated equations on the fixed interval $`0\le p\le1`$ have uniformly bounded coefficients as operators through order two. For example the kernels are $`T e^{-T C|p-p'|}`$ on one side of the diagonal with exponentially stable exponent; their first and second length derivatives have bounded integral norms. Derivatives of $`k_d e^{T(p-1)}`$ are bounded. The residuals of the displayed sum and their derivatives are still exponentially small by the same cross-term estimate and smoothness. The two contraction estimates bound the inverse of the linearized equations uniformly (solve for $`q`$ first and then for the boundary inputs). Differentiating the residual equations once and twice proves (R6). They also prove regularity of the longitude constraint: a variation at fixed $`T`$ with zero longitude change solves the homogeneous linearized equations and so is zero. The initial section curve was regular. The terminal longitude is therefore a local coordinate in place of $`\eta`$.

## The rotation remaining at the end

Write $`R_\theta=\exp(\theta J)`$. Reflection makes the transverse equation exactly of the form

```math
                 z_s=(-\mathrm{Id}/4+\beta J+B(q,k))z,\qquad
                 B(q,k)=O(|q|+k),
```

with $`B`$ smooth, by integrating the transverse derivative along the segment from $`z=0`$. Remove the scalar decay by multiplying by $`e^{s/4}`$. For $`B_-(s)=B(q_-(s),0)`$ the fundamental matrix $`U_-(s,0)`$ of the remaining equation satisfies

```math
             R_{-\beta s}U_-(s,0)\longrightarrow M_-
```

exponentially, with $`M_-`$ invertible. For $`B_+(t)=B(q_+(t),k_de^t)`$ the corresponding limit is $`U_+(0,t)R_{\beta t}\to M_+`$ as $`t\to-\infty`$. Both follow by removing the rotation, integrating the exponentially decaying perturbation and bounding the inverse by the same argument. The estimates hold through two derivatives in the moving end time by the equations.

Cut the finite interval at $`T/2`$. By (R6) its first half has coefficient within exponentially small integrated error of the left problem, and its second half of the shifted right problem. This holds with two derivatives in $`T`$ at fixed stretched coordinate, allowing polynomial factors of $`T`$ in front of the exponential. To see the effect on propagators, all subinterval propagators after removing the scalar decay are bounded by $`\exp\int\|B\|`$, uniformly bounded here. The difference is the integral of the coefficient difference between the two propagators. On the stretched interval its first two length derivatives obey the same exponential estimate since differentiating a propagator inserts at most two integrals with polynomially bounded norms. Thus the product on the full length, after removing the decay, is

```math
                  M_+ R_{\beta T} M_- + O_{C_T^2}(e^{-c''T}).
```

The initial transverse vector tends to $`z_-(0)\ne0`$ with the same derivative control. At the last cut the transverse vector is therefore of order $`e^{-T/4}`$. The terminal signed height after the last $`D`$ units is an odd function of this pair. Its transverse derivative row at $`q_+(0)`$ is nonzero, since the flow on the two transverse coordinates is invertible along a collinear orbit. Taylor expansion, using (R6) for the longitudinal variables, gives

```math
       a_{\rm fin}(L)= e^{-T/4}
          \bigl[C_0\cos(\beta T+\phi)+O_{C_T^2}(e^{-c_0 T})\bigr],
          \qquad C_0>0 .                                         \tag{R8}
```

The amplitude is nonzero because a rotating nonzero vector is tested by a nonzero row. It stays bounded above and away from zero on the parameter neighborhood, after shrinking. All length derivative estimates here concern the curve on which the longitude is matched.

For large $`T`$ the derivative, divided by the positive exponential, is close in $`C^1`$ to a nonzero sinusoid with simple zeros. There is one critical point per successive half-turn, its sign alternating and its second derivative nonzero. The absolute critical values decay with successive ratio $`e^{-\pi/(4\beta)}`$, proving (R2). Each complete lobe of absolute height greater than the target contributes two intersections and each equality one. The bounded initial part contributes $`O(1)`$. Counting the lobes up to $`T=4\log(1/|a|)+O(1)`$ proves (R1). Longitude regularity and the nonzero second derivative give ordinary folds of the placement projection. For fixed parameters the bounded initial part has only finitely many critical values, so none interferes at sufficiently small positive heights. Theorem J gives oddness at the regular placements. This proves parts 1 and 2.

For equal masses on the indicated meridian at other heights, start on a sufficiently small circle inside the target latitude. By Theorem K every member is symmetric. The inner-meridian solution for any section radius stays in the compact angular region between the poles by (R3). Its final signed height depends analytically on $`L`$, starts at a larger absolute height than requested, and tends to zero by (R8), which constructs exactly this meridian solution at large $`L`$ by symmetry and uniqueness. The number of intersections is finite. As $`H\downarrow0`$, $`|a|`$ is a positive constant times $`H`$ to first order. Base one and fixed energy keep $`h r_0`$ bounded, so the uniform estimate (R1) applies. This proves part 3. $`\square`$

## Uniformity up to infinite scaled energy

**Theorem R.1.** One can take the mass and shape neighborhoods and the bounded remainder in (R1) **independent of the upper energy bound**. There is also an additional boundary problem at infinite scaled energy. Fix $`h>0`$ and prescribe three distinct, noncollinear asymptotic velocities in the center frame with kinetic energy $`h`$. Use the shape $`(a,b)`$ of their mass matrix divided by $`\sqrt{2h}`$. Count ejections from total collision at time zero having these limiting velocities, allowing earlier line-ups. The same conclusions 1 and 2 of Theorem R hold for this count, including the coefficient and successive ratio. In this boundary problem the continuation with no finite line-up is the unique one of Theorem H. Other ejections, when present, have additional line-ups on their way out.

Rescale to $`h=1`$ for the high-energy portion, so the terminal radius is $`h r_0`$ in the original units. Include $`r_{\rm end}=\infty`$. A motion with the prescribed limiting velocities has $`X(t)/t`$ converging to their mass matrix, and its normalized shape tends to the prescribed shape. Conversely when all normalized gaps are bounded below on a tail at positive energy, $`\dot r\ge\sqrt2`$, the accelerations are $`O(t^{-2})`$ and the limiting velocities exist. Their gaps are positive and the limiting normalized shape gives their Gram data. This follows also directly from (R3), since the speed in shape per unit log radius is $`O(r^{-1/2})`$. Alignment is unique at rank two. Any such ejection lies in the plane of its limiting velocities by zero spin and invariance of the plane on ordinary noncollinear arcs.

The exclusion of small normalized gaps in the proof of Theorem R uses only $`d\le V_{\rm fin}`$, the shape-length estimate and endpoint separation. All three hold at arbitrarily large radius and in the limit. Indeed $`d`$ increases and is bounded by $`V`$ on every section. Thus on all matching motions $`\|w\|\le C`$, independent of the final radius. Choose a fixed large $`R_0`$ so that the shape distance remaining beyond $`R_0`$ is at most

```math
                  \int_{\log R_0}^{\infty} C e^{-x/2}\,dx
```

and this bound is less than one quarter of the distance from the target neighborhood to the initial pole. The first section must already have been crossed by $`R_0`$. For all terminal radii $`\ge R_0`$, make the construction with section radius $`R_0e^{-L}`$ and use $`R_0`$ as the finite reference at the right end of the long interval. Use the pole section valid on $`0\le k\le R_0`$. At the right cut, the last map now goes from $`k_d=R_0 e^{-D}`$ to the prescribed terminal radius in $`[R_0,\infty]`$. We justify the needed uniformity of this map.

On a sufficiently late compact shape patch with positive gaps and bounded $`w`$ the analytic coordinate equations have the form

```math
 Y_x=e^{-x/2}F_1(Y,w,e^{-x}),\qquad
 w_x=-w/2+e^{-x/2}F_2(Y,w,e^{-x}).
```

The functions are bounded and holomorphic on a common small complex neighborhood, in local analytic coordinates, since the radicand after division by $`r`$ tends to 2. Solutions starting in a smaller patch remain there on the whole tail if the initial $`x`$ is large enough and there is a margin for the size of $`w`$. More precisely one uses a small ball for shape and a sufficiently large bounded ball centered at zero for $`w`$, then the integral kernels $`1`$ and $`e^{-(x-s)/2}`$ and the small integral of $`e^{-s/2}`$ bound the displacements in shape and the correction to free damping. This works also with complex initial data in a smaller open set. Hence the shape output converges uniformly and analytically in the initial data with all fixed orders of derivatives on yet smaller sets, by Cauchy's formula. The derivative with respect to the late starting shape at fixed late $`w`$ tends uniformly to the identity. Thus the limiting map to shape has full rank. Along a collinear solution, in particular, the transverse row is nonzero by reflection and invertible finite transport to this late patch. These arguments apply locally along any of the compact reference orbits used for the bounded $`L`$ part as well as along the Euler orbit. No analyticity in the compactifying terminal parameter is needed.

At an equal-mass limit with Euler endpoint at infinity the symmetry argument still applies. In the absence of a finite line-up the sector equation itself precludes asymptotic approach to the Euler edge from the interior of a sector; it forces motion strictly away from that edge. After any first line-up the very same gap and sector bounds apply. The longitudinal variation of (K5) along the symmetric solution is positive and increasing on the entire tail, so the longitude constraint stays regular in the limit. The reference signed height for bounded $`L`$ is analytic and nonconstant: it continues back to a section at $`R_0`$ where the remaining displacement cannot take it to Euler, and it tends to zero for large $`L`$. For this argument the same tail estimate holds for every inner symmetric solution since it stays between the poles, with $`d\ge\kappa`$. Enlarge $`R_0`$ initially if necessary. Compactness at varying right endpoints uses ordinary continuous dependence on each finite interval and the uniform bound on the remaining displacement. The initial-limit and no-exit arguments about Euler are applied only up to $`R_0`$; if a limiting arc there is exactly Euler, all remaining finite portions are Euler and the bound on the remaining displacement forces the same ordering at infinity.

This supplies all hypotheses of (R4)–(R8), uniformly in the extra compact parameter $`1/r_{\rm end}\in[0,1/R_0]`$. In particular the bound on the derivative ratio at the right cut holds by passage to the limit in the positive quadrant comparison. For a fixed noncollinear regular value of the limiting endpoint problem, the finite count and regularity persist for all sufficiently large finite radii. No matches can approach the section boundary or $`L=\infty`$, by the separation estimate and (R8). Thus the parity assertion follows from Theorem J as well. Combine this compact range with Theorem R for $`0\le h r_0\le R_0`$. $`\square`$
