# First lineups for unequal masses

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../FirstAlignment.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [B, C · Action, straight paths and the first lineup](collision_minimizers.md)
* [E · Two measurements of a direct launch](direct_pair.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)

</details>

We give the full alternative at the mass threshold. Use oriented shapes, choosing the hemisphere of positive area. A ray here is a nonconstant zero-energy ejection from the positive equilateral shape, followed until first contact with the equator, with similarity and rotation factored out. A ray that stays in the open hemisphere for all positive time is allowed. A first contact is allowed to be binary.

**Theorem F.** For arbitrary positive masses, every point of the open hemisphere other than the equilateral point lies on exactly one ray. The rays form a circle of choices, parametrized by their intersections with any of a family of nested ellipses in the Gram disk. Exactly one of the following alternatives holds.

1. Every Euler ordering has $`\lambda>9U_*/8`$ for its unoccupied eigenvalue. Every ray reaches the equator in finite time and the first-contact map is a homeomorphism of circles.
2. One Euler ordering has $`\lambda\le9U_*/8`$. A single nontrivial **closed interval** of the equator is omitted by first contact. It lies strictly inside this ordering and contains the Euler point in its relative interior. Exactly one ray stays noncollinear for all positive time. It tends to that Euler shape as time tends to infinity. The remaining rays map homeomorphically onto the open complementary arc of the equator.

In the second case each point of the omitted interval is reached by a minimizing collinear arc. The two ends of the interval have a characterization by positivity of a one-dimensional matrix differential operator. The threshold includes equality. All assertions concern labelled triangles. Every binary point is reached in finite time.

## A convex shape function and an expanding distance

Use mass-orthonormal planar matrices $`X`$ and write $`H=X^tX`$, $`r=\|X\|_F`$, $`Y=X/r`$. The Gram variable here uses mass-orthonormal columns. It differs from the ordinary edge Gram matrix by a fixed invertible congruence. Put

```math
 n=((Y^tY)_{11}-(Y^tY)_{22},2(Y^tY)_{12}),\quad
 z=2\det Y,\quad |n|^2+z^2=1.
```

Write $`p`$ for the disk coordinate of the equilateral shape. It need not be the center. In the interior let $`W(H)`$ be the fixed-unit-time minimum action from zero and $`M(H)`$ the duration-free minimum at zero energy. Both are positive. By scaling,

```math
                  M(H)^4=\inf_{a>0} a W(H/a)^4 .
```

Indeed $`a=T^{4/3}`$. The fixed-time supporting-plane argument proves strict convexity of $`W`$. Thus $`M^4`$ is convex by the perspective formula. More explicitly take two optimizing $`a_i`$, interpolate both $`a`$ and $`H`$ linearly, and use the convex combination of $`H_i/a_i`$ with weights proportional to the original weights times $`a_i`$. This inequality is strict for nonproportional $`H_i`$. In particular

```math
          P(n)=M(Y^tY)^4
```

is strictly convex on the open disk. Its unique minimum is at $`p`$ by comparison with the scalar radial action using $`\mathcal U\ge\kappa`$. The function $`M`$ is differentiable there and at every interior point. For example the unique optimizing duration varies continuously by compactness, and the supporting-plane derivatives of the fixed-time value vary continuously with duration and endpoint. Sandwich the increment of the infimum between increments using the old and new optimizing durations.

Every nonconstant ejection from $`p`$ up to first contact is minimizing on each prefix. Conversely every interior shape other than $`p`$ is reached by such a ray. The direct-tail theorem gives the equilateral initial limit for any noncollinear ejection, also at masses outside the spiraling range. Equality and scaling as in Theorem C give interior uniqueness and uniqueness at any reached boundary point.

With zero spin, horizontal shape kinetic energy has metric

```math
       4\|dY\|_F^2=|dn|^2+dz^2
               =dn^t(\mathrm{Id}-nn^t)^{-1}dn .
```

One can verify the first equality at a diagonal $`Y`$ by using $`dY\,Y^t`$ symmetric and traceless. Left and right orthogonal changes preserve both sides. Use $`dt=r^{3/2}d\tau`$. At a unit-size endpoint the first variation of $`M`$ in a shape direction is $`\langle Y',dY\rangle`$, by orthogonality to the radial direction. The same formula holds after any rescaling to unit size by similarity. Thus $`dn/d\tau=4(\mathrm{Id}-nn^t)\nabla M`$, with $`M`$ evaluated on the unit-size disk. Setting $`d\sigma=d\tau/M^3`$ gives

```math
                \frac{dn}{d\sigma}=(\mathrm{Id}-nn^t)\nabla P(n).
 \tag{F1}
```

The change of parameter is positive, and $`M`$ is bounded above and below away from zero on this disk by the uniform trial and the kinetic and potential lower bounds.

For any two solutions at a common $`\sigma`$ (arbitrary choices of origin), set

```math
       B(n,m)=\frac{1-n\cdot m}{\sqrt{1-|n|^2}\sqrt{1-|m|^2}} .
```

This is the hyperbolic cosine of distance in the Klein disk. Only its explicit formula is needed. It is at least one with equality just on the diagonal, by Cauchy–Schwarz on the two unit vectors with last coordinates positive. Differentiation of (F1) cancels the radial factors and gives

```math
       \frac{dB}{d\sigma}=
        \frac{(n-m)\cdot(\nabla P(n)-\nabla P(m))}
             {\sqrt{1-|n|^2}\sqrt{1-|m|^2}}>0
                     \qquad (n\ne m).
 \tag{F2}
```

Take $`m=p`$. Every nonconstant ray crosses each ellipse $`B(n,p)=c>1`$ exactly once. Indeed it starts at $`p`$ and either reaches the equator or has infinite life. In the latter case $`v`$ is bounded by the minimizing-action estimate and the compact limit proof in Theorem C applies. Its final limit must be central, cannot be equilateral by strict increase of $`v`$, and therefore is on the equator. The levels are ellipses by squaring their equations, with $`p`$ in the enclosed component. Every level point lies on a ray by interior coverage. This proves the circle parametrization.

## Which points admit a collinear minimizer?

A syzygy endpoint on the unit-size circle always has a minimizing path by the direct method. Reflection makes the path full rank in the interior or wholly collinear. In the latter case the perpendicular test gives $`\mathcal Q_X\ge0`$ on compact supports. Conversely a collinear ejection with this positivity is globally minimizing up to the endpoint by the two comparison inequalities. It precludes a noncollinear first arrival by the equality case. A wholly collinear minimizer cannot end in a binary. Turn the Jacobi vector of the colliding pair slightly while keeping the exterior displacement fixed, as in the brake comparison. The same competitor is admissible here because the initial point is zero. This strictly decreases potential action with unchanged kinetic action. Thus a point is missing precisely when it has a wholly collinear minimizer.

Fix an ordering and the angular parameter $`\theta`$ on its centered unit mass circle on the line. Up to reversal it describes the corresponding open portion of the equator without repetition. The potential $`V(\theta)`$ is strictly convex there with a single minimum at $`\theta_*`$. Every zero-energy collinear ejection in the ordering before any binary starts there by the compact limit argument. With $`w=\theta'`$ in time $`\tau`$ its equations are

```math
       \theta'=w,\qquad w'=V_\theta-vw/2,\qquad
                  v=\sqrt{2V-w^2}>0,\qquad v'=w^2/2 .
```

At $`(\theta_*,0)`$ the shape linearization has determinant $`-V''(\theta_*)<0`$. Its one-dimensional unstable manifold has one outgoing branch on each side. The remaining choice of $`r`$ is a similarity. On the increasing branch $`w`$ remains strictly positive, since at a proposed zero $`w'=V_\theta>0`$. Moreover $`dv/d\theta=w/2\le\sqrt{V/2}`$, integrable even near the terminal binary where one gap has a simple zero in $`\theta`$. Hence $`v`$ stays bounded. No interior limit on that side is possible. An infinite-time limit would have $`w\to0`$ by the compact argument and would have to be critical. Near the end $`w=\sqrt{2V-v^2}`$ tends to infinity and the remaining $`\tau`$ length is finite. Physical terminal time and radius are finite since $`r'=rv`$. The decreasing branch has the same properties with reversed angular direction. This describes the only candidates for collinear minimizers, including the constant Euler solution at $`\theta_*`$.

If $`\lambda>9U_*/8`$, no such candidate passes the compact form test even on an arbitrarily short prefix, by the asymptotic logarithmic variation of Theorem B. Suppose $`\lambda\le9U_*/8`$. The central homothety passes for all time. Each of the other two branches passes on a sufficiently short initial prefix, **also at equality**. Indeed convergence at the hyperbolic saddle is exponential in $`\tau`$. Since $`r'=rv`$ with positive limiting $`v`$ and $`(r^{3/2})^{\displaystyle\cdot}=3v/2`$, we obtain

```math
        t^2L(X(t))=2L_* /(9U_*)+O(t^\delta)
```

for some $`\delta>0`$. To absorb the perturbation in the borderline case use, for compact tests on $`(0,T)`$,

```math
 \int_0^T\left(f'^2-\frac{f^2}{4t^2}\right)dt
       \ge\frac14\int_0^T\frac{f^2}{t^2\log^2(T/t)}\,dt .
```

Substitute $`u=\log(T/t)`$ and apply Hardy's inequality to $`f/\sqrt t`$ as a function of $`u`$. The factor $`t^\delta\log^2(T/t)`$ has supremum $`O(T^\delta)`$. Taking $`T`$ sufficiently small proves positivity.

The set of passing prefix times is downward closed. It cannot extend to the terminal binary, since then every compact test on the open arc would pass and the comparison would contradict the strict turning competitor. Its positive supremum occurs strictly before the binary and passes, since any compact test ends earlier. The two angular endpoints selected by these suprema, together with the Euler point, bound the claimed nontrivial closed interval of missing shapes.

At most one ordering can be on the passing side of the spectral threshold. To verify this, put the larger outer mass $`B`$ on the right, the other $`A`$ on the left, and the middle mass $`m`$ at zero. Write the outer positions as $`-1,x`$. The centrality polynomial

```math
     A x^3(x^2+3x+3)+m(x^3-1)(x+1)^2-B(1+3x+3x^2)
```

has one positive root and is nonpositive at $`x=1`$, so $`x\ge1`$. Before normalization and with $`G=1`$ the occupied eigenvalue obeys

```math
 \mu=A+m-B(x^{-2}-(x+1)^{-2})
     =(B+m)/x^3-(A/x)(1-(x+1)^{-2}).
```

Subtracting $`2\mu`$ from the trace gives at least $`B(x^{-2}-(x+1)^{-2})`$. Multiplication by $`x^3`$ gives at least $`3B/4`$ because $`x(2x+1)/(x+1)^2`$ increases on $`x\ge1`$. If $`m\le B`$, division by $`\mu`$ yields $`\lambda/U_*-1\ge3/8`$. Thus any passing middle mass must be strictly largest.

## One exceptional ray, including the repeated-root case

On the reached subset of the equator, the inverse first-contact map to any fixed ellipse is continuous. Normalize endpoints to radius one and take convergent subsequences of minimizing arcs as in Theorem C. If the limit point is reached, no minimizer to it is wholly collinear by equality. The limiting Gram path is unique and the crossing of the ellipse is strict by (F2). Thus the chosen intersections converge. In the all-spiraling case the compact limit test excludes an Euler limit at infinity. The continuous bijection from the equator to the ellipse is a homeomorphism. In the other case the reached subset is an open arc. Its continuous injection into the ellipse cannot cover the ellipse, by invariance of domain in dimension one and noncompactness. There is at least one infinite ray. Any such ray converges to the unique passing Euler point by the compact limit test at infinity.

We show there cannot be two. Rotate disk coordinates to place that Euler point at $`(1,0)`$. Write

```math
              n=\sqrt{1-z^2}\,(\cos x,\sin x),\qquad z>0 .
```

On an infinite nonconstant ray approaching this point we claim $`x=o(z)`$. In time $`\tau`$ the oriented area equation, with $`z=2\det Y`$, gives

```math
     z''+(\gamma+o(1))z'+(c+o(1))z=0,\quad
     \gamma=\sqrt{2U_*}/2,\quad c=\lambda-U_*>0 .
```

Here $`c\le\gamma^2/4`$. The ratio $`z'/z`$ is bounded at infinity. Its Riccati derivative is at most minus half its square at sufficiently large absolute values, which prevents upward escape and would force finite-time blowup after sufficiently negative values. Every limit must be a root of $`q^2+\gamma q+c`$. In fact on a closed interval avoiding roots the derivative eventually has fixed strict sign bounded away from zero, precluding repeated crossings or convergence within it. By connectedness $`z'/z\to-\beta`$ for some $`0<\beta<\gamma`$, including the double root. Thus $`z=\exp(-\beta\tau+o(\tau))`$ and $`z'=O(z)`$.

In the same coordinates the angular equation is

```math
 x''+\left(\frac v2-\frac{2zz'}{1-z^2}\right)x'
                   =\frac{4\mathcal U_x}{1-z^2}.
```

For example this follows from the horizontal metric above in $`(x,z)`$, with squared element $`\big((1-z^2)dx^2+dz^2/(1-z^2)\big)/4`$, or by projecting the normalized matrix equation. The potential is smooth and even in $`z`$ near this ordinary Euler point, with $`\mathcal U_x(0,0)=0`$ and $`\mathcal U_{xx}(0,0)>0`$ by angular convexity on the line. Consequently $`(x,x')`$ satisfies a linear system with constant limiting matrix having roots of $`s^2+\gamma s-4\mathcal U_{xx}=0`$, a matrix perturbation tending to zero and a forcing $`O(z^2)`$. Its negative root $`-\alpha`$ has $`\alpha>\gamma`$. Pick $`\beta<d<\min(\alpha,2\beta)`$. Then $`(x,x')=O(e^{-d\tau})`$. Indeed after a late time integrate the stable component forward from its given value and the unstable one backward from infinity. On bounded functions these integral equations contract when the matrix perturbation is sufficiently small, by the exponential kernels. They also contract with weight $`e^{d\tau}`$, since $`d<\alpha`$ and the weighted forcing is bounded. Uniqueness in the bounded space identifies the two solutions. This proves the claim without requiring distinct vertical roots.

Now choose a point on each proposed infinite ray at the same small height $`z`$. For these points $`n,m`$ we have

```math
                   B(n,m)=1+|n-m|^2/(2z^2)\longrightarrow1 .
```

Shift their $`\sigma`$ origins so the chosen points are simultaneous. Follow them backward in the common parameter until the first ray meets a fixed ellipse $`B(\cdot,p)=2`$. Both extend indefinitely backward in $`\sigma`$. By (F2) the second point has distance tending to zero from that fixed intersection. This is impossible for distinct rays. A sequence on the second ray approaching an interior point other than $`p`$ must do so at bounded parameter times, because its two ends tend to $`p`$ and the Euler point. A common interior point implies identical rays. Thus there is precisely one infinite ray. The inverse map on the reached arc is now a continuous bijection between open arcs and hence a homeomorphism. $`\square`$

## Interior foliation and regularity at first contact

[Hsiang and Straume, Problem 7.8](https://arxiv.org/pdf/math-ph/0609076#page=57), ask about a foliation for general masses. In the open hemisphere with the pole removed the field (F1) is analytic by Theorems A and E and nowhere zero by (F2). Hence there is an analytic foliation there, including the exceptional leaf when it exists. If only arcs having a **finite** first equator contact are retained, the exceptional leaf is absent in alternative 2. Also the endpoint circle is then missing an interval. In alternative 1 all leaves reach the equator. In this case there is a homeomorphism from the closed disk with its usual radial segments to the shape disk with these arcs. Label each segment by its point of intersection with the equator and parametrize the arc by physical time divided by its first-contact duration, using similarity to normalize the endpoint radius. Send the center to the pole. Continuity follows from the compact minimizing-arc argument, including at the center by uniform convergence for convergent endpoint sequences. The result is a continuous bijection of compact disks. In the Gram disk this description places the image of the center at $`p`$, which for unequal masses can be off center.

We next give a local statement about the boundary correspondence, valid in either alternative on the reached part. Use the analytic parameter of any transverse initial ellipse in (F2). For equal masses one can equivalently use the limiting longitude of Theorem C.

**Theorem F.1.** At every ordinary first contact the boundary correspondence is a local analytic diffeomorphism. At each binary direction it is piecewise analytic, continuously differentiable with locally Lipschitz derivative, and has a zero of exactly second order on each side in a local coordinate centered at the hit. The inverse has sharp local Hölder exponent $`1/2`$ there.

**Proof.** Choose a local analytic family of lifts in a fixed plane. Start it on the initial ellipse at a fixed physical size, or use a smaller ellipse and transport along the analytic field. The direct velocities at this section are analytic. Time from ejection is analytic too by the time inverse in Theorem E. We can rescale and rotate the individual lifts smoothly. At fixed physical time near zero each resulting Jacobi variation $`Z=\delta X`$ satisfies

```math
              Z=O(t^{2/3}),\qquad \dot Z=O(t^{-1/3}).
```

For detail, in $`\log r`$ the graph on shape at the pole has a linearization with positive real eigenvalues by the unstable chart. On a small backward tail a smooth family and its first variations in shape decay exponentially in $`|\log r|`$, by putting the linear part in an adapted norm and absorbing a small derivative perturbation. The orientation equation of the horizontal lift has a smooth connection there, with integrable angular velocity and variation in this parameter. Since $`dt/d\log r=r^{3/2}/v`$ with $`v`$ smoothly bounded away from zero, the clock and its variation at fixed radius are $`O(r^{3/2})`$. Changing to fixed physical time gives a bounded variation of $`\log r`$. The initial estimates follow by $`X=rY`$, $`\dot X=r^{-1/2}(vY+w)`$.

Use mass-orthonormal coordinates and $`D=\langle X,\dot X\rangle`$. For each ordinary interior endpoint of the ejection, the zero-energy first variation gives $`2\delta D=\langle\dot X,Z\rangle`$, as in (J1). We use the following exclusion. At an ordinary contact time $`T`$ fixed by rescaling, the variation cannot have $`Z(T)=cX(T)`$ after constant-in-time rotations. Indeed the first variation gives

```math
        \langle X(T),\dot Z(T)\rangle=-cD(T)/2,\qquad
        \langle Z(T),\dot Z(T)\rangle=-c^2D(T)/2.
```

On the other hand integration of the Jacobi equation gives

```math
 \langle Z(T),\dot Z(T)\rangle
   =\mathcal Q_X(Z)+3\int_0^T\sum_i c_i
      \frac{\langle X b_i,Z b_i\rangle^2}{|X b_i|^5}\,dt,\qquad
 \mathcal Q_X(Z)=\mathcal Q_X(Z-cX)+c^2D(T)\ \ge\ c^2D(T).
 \tag{F3}
```

The second identity follows by integration by parts against the equation of $`X`$. Positivity on vanishing-endpoint variations follows from the direct comparison, and $`D(T)>0`$. Thus $`c=0`$ and every pair-length variation vanishes throughout the interior. The Gram variation vanishes too. This contradicts the nonzero variation of the selected ellipse point: its crossing is strict, so at zero fixed-time shape variation its crossing time also has zero variation. At an ordinary line-up the signed area crosses transversely by the area equation and uniqueness. The hit depends analytically on the family. If its shape derivative were zero, aligning the line and fixing time by similarity would give exactly the excluded variation. This proves the first assertion.

At a binary write the two mass Jacobi vectors as complex numbers $`x,y`$, with $`x`$ the colliding pair. Use the local Levi-Civita chart $`x=u^2`$, $`dt/ds=|u|^2`$. It is analytic with $`u_s\ne0`$ at a binary. Indeed multiplication of the fixed-energy Hamiltonian by $`|u|^2`$ after the cotangent lift gives a nonzero constant multiple of the squared new momentum minus the binary force coefficient plus analytic terms divisible by $`|u|^2`$. The outer velocity is regular there. Rotate the local frame smoothly to make $`y`$ real positive, using a continuous half angle on $`u`$, and denote the rotated square root by $`\widetilde u`$. Reflections allow a choice of sign convention making $`\mathop{\mathrm{Im}}\nolimits(x/y)>0`$ on the reference approach. The incident tangent of $`\widetilde u`$ can be taken in the **open** first quadrant when directed back into the incoming arc. Otherwise $`x`$ would approach along the line of $`y`$. The outer velocity is along that line at the binary by zero spin, since the inner angular momentum tends to zero. Reflection in the line, possibly followed by the deck change $`u\mapsto-u`$, would fix the complete regularized data, forcing an identically collinear orbit by uniqueness.

Take a local ellipse parameter $`\epsilon`$ zero at the reference direction. Move the origin of regularizing time smoothly so that the component of $`\widetilde u`$ along the reference tangent vanishes there. This is an analytic implicit equation. Use $`\xi`$ for remaining regularizing time from this origin, positive on the incident side. With $`\ell>0`$ and $`0<\theta<\pi/2`$,

```math
         \widetilde u=\ell e^{i\theta}(\xi+i c_1\epsilon)
                         +O((|\xi|+|\epsilon|)^2).
```

We show $`c_1\ne0`$. If it were zero, both first variations of the square root at the chosen origin would vanish. Normalize physical time from ejection to this origin to be $`T`$ for all parameters by similarity, and fix the direction of $`y`$ there by a constant rotation of each physical path. These changes preserve vanishing of the square-root variation at that point. In the unrotated dynamical variables at the reference solution, $`u=O(\xi)`$, $`\delta u=O(\xi)`$, $`T-t\asymp \xi^3`$ and $`\delta t=O(\xi^3)`$ at fixed $`\xi`$. The variation of $`\xi`$ at fixed $`t`$ is $`O(\xi)`$. Thus at fixed physical time

```math
 Z_x=O(\xi^2),\quad \dot Z_x=O(1/\xi),\qquad
 Z_y=c y(T)+O(\xi^3),\quad \dot Z_y=O(1).
```

For the last estimates use $`dy/ds=|u|^2\dot y`$ with the physical outer velocity analytic in the regularized variables. Its variation has a finite limit. For the inner velocity differentiate $`2u u_s/|u|^2`$. The same bounds hold for the reference coordinates and speeds with $`c=1`$.

All endpoint identities in (F3) now hold by limits. The colliding-pair terms in the integrals are $`O(\xi^{-2})\,dt`$, hence integrable. Both $`Z`$ and $`X`$ have finite kinetic integral and $`Z-cX`$ vanishes at the ends. Products of the inner positions or variations with inner velocities or their variations tend to zero. Thus $`2\delta D=\langle\dot X,Z\rangle`$ again gives a limiting boundary product $`-c^2D(T)/2`$. The same contradiction proves $`c_1\ne0`$.

A line-up near the reference time is given by either $`\mathop{\mathrm{Re}}\nolimits\widetilde u=0`$ or $`\mathop{\mathrm{Im}}\nolimits\widetilde u=0`$. Both roots are analytic in $`\epsilon`$ by the open-quadrant property. On the incoming arc take the larger $`\xi`$. These are first contacts: away from a small neighborhood of the hit, noncollinearity persists by compactness and by the direct initial portion. In the signed equator coordinate $`x/y`$, the two sides give respectively

```math
 \frac{x}{y}=
 \begin{cases}
 -\ell^2c_1^2\epsilon^2/(|y(T)|\cos^2\theta)+O(|\epsilon|^3),
                  & c_1\epsilon>0,\\ \hspace{0.78em}\ell^2c_1^2\epsilon^2/(|y(T)|\sin^2\theta)+O(|\epsilon|^3),
                  & c_1\epsilon<0.
 \end{cases}
```

This coordinate measures the signed ratio along the line, so it is regular on the labelled equator. Both coefficients are nonzero. Piecewise analyticity gives the derivative estimates and the sharp inverse exponent. $`\square`$
