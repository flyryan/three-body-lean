# A second mass threshold at zero energy

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [I · Zero energy without a lineup](parabolic_rays.md)
* [R · Nearly straight triangles](near_euler.md)
* [W · Sending a target to infinity](distant_targets.md)

</details>

Use $`d_0`$, the normalized distance functions $`F_B`$ and the notion of a ray limit from the distant-target problem. A point of this boundary specifies **one launch at every noncollinear starting triangle**, by (W2). At a single starting triangle all the possible individual launches are already listed by Theorem I. We now determine which choices across different starting triangles can result from the **same sequence of destinations**.

**Theorem X.** For three positive masses the zero-energy boundary of the Gram problem is as follows. Here $`\lambda/U_*`$ refers to the unoccupied Euler eigenvalue divided by the normalized Euler potential. Check all three orders. At most one order has $`\lambda/U_*\le9/8`$.

1. If every ratio exceeds $`9/8`$, the boundary is one point.
2. If one ratio is at most $`35/32`$, the boundary is the closed interval of ray limits in Theorem I.
3. If one ratio is in $`(35/32,9/8]`$, the boundary is a **closed disk**. The ray limits are one closed arc of its boundary circle. All the other functions, including the entire interior of the disk, are limits not arising from a single ray.

For equal outer masses one and middle mass $`m`$ in this order the disk case is precisely $`55/4\le m<221/12`$, since the ratio is $`(m+2)/(m+1/4)`$. For example $`m=14`$ and $`m=21`$ both admit an interval of parabolic velocities without future line-ups from each starting triangle. Only the first gives the disk of launch rules.

Here are the parameters of the extra functions in case 3. In terms of Theorem I put

```math
       \alpha=\delta,\qquad \beta=1/3-\alpha.
```

Thus $`1/12<\alpha\le1/6`$, $`\alpha\le\beta<3\alpha`$. The two coefficients $`(a,b)`$ of an Euler-limit ray are defined by its perpendicular length $`d(t)`$ in (I1):

```math
 t^{-2/3}d(t)=
 \begin{cases}
       a\,t^{-\alpha}+b\,t^{-\beta}+o(t^{-\beta}),&\alpha<\beta,\\
       t^{-\alpha}(a\log t+b+o(1)),&\alpha=\beta .
 \end{cases}                                                       \tag{X1}
```

Fix units throughout. Each ray limit selects **the same** $`a\in[0,\infty]`$ at every starting triangle, using $`\infty`$ for the equilateral limit. The additional rules have two parameters

```math
          k\in\mathbb R,\qquad m\ge0 .
```

Here $`m`$ is a parameter of a function, independent of the masses. At each noncollinear start the launch is the **unique** Euler-limit ray with

```math
                            a>0,\qquad b=k a-m .                  \tag{X2}
```

It is the second coefficient that makes this rule possible. It need not be included to select an individual ray from a given triangle.

## The coefficient comparison

Equations (W1)–(W3) and Theorem I reduce all possible limits to the equilateral case or to a single Euler ordering. In fact the equilateral case gives just one function by (W2), realized on the equilateral ray. In the Euler case with $`\alpha\le1/12`$, two rays calibrating one function must have the same slow coefficient $`a`$. In the occupied Euler basis the 22 Gram entry divided by $`t^{4/3}`$ has leading term $`a^2 t^{-2\alpha}+o(t^{-2\alpha})`$. Indeed the normalized longitudinal displacement of the second column is $`o(t^{-\alpha})`$ by the longitudinal rates in Theorem I. For two different $`a`$'s the Jensen gap in (W3) is bounded below on a tail by $`c t^{-2/3-4\alpha}`$ with $`c>0`$. The three squared lengths determine all three Gram entries linearly, and the potential has uniformly positive Hessian on a small neighborhood of this normalized Euler matrix, where every gap is positive. This lower bound has divergent integral, even at equality. Thus each function selects one $`a`$. Every such rule occurs by taking the destinations on a ray with this coefficient, which calibrates the corresponding function by the triangle inequality. Compactness, (W2) and the continuity in Theorem I give the asserted topology. This proves cases 1 and 2.

Work henceforth in case 3. In (I2)–(I3) reflection in the Euler line reverses the two transverse variables and preserves the longitudinal ones. Let $`s_0=\log t`$. For $`d<\alpha`$ sufficiently close to $`\alpha`$, the longitudinal deviations and their first derivatives are $`O(e^{-2d s_0})`$ by the longitudinal eigenvalues and the quadratic forcing. The transverse nonlinear forcing is then $`O(e^{-3d s_0})`$ by oddness. Since $`3d>\beta`$, integration in the two transverse modes gives (X1) with error $`O(e^{-(\beta+\epsilon)s_0})`$ for some $`\epsilon>0`$, also for differentiated terms. In the repeated case the polynomial factors in the kernels are absorbed by slightly decreasing $`\epsilon`$. If both coefficients vanished, backward integration in both transverse modes would force the transverse variables to vanish identically. Indeed their equation has perturbation of the constant matrix of order $`O(e^{-2d s_0})`$ multiplying those variables, and the integral from infinity contracts on a late tail with weight $`e^{(\beta+\epsilon/2)s_0}`$. In particular $`b>0`$ at $`a=0`$ for a ray from a noncollinear start.

For a noncollinear initial Gram $`H`$ write $`b_H(a)`$ for the second coefficient. Both coefficients vary continuously under convergence on compact ordinary intervals to a ray with Euler limit, within the set of zero-energy minimizing rays. This is the no-exit argument at the end of Theorem I, which applies also for varying starts. At any fixed sufficiently late time the limiting $`v`$ is close to its maximum possible final value, $`\sqrt{2U_*}`$. All nearby rays therefore have Euler limit, and on a uniform tail they stay in the small stable chart. At a purported sequence of first exits the size divided by $`t^{2/3}`$ would approach the equilibrium size by integration of $`v`$, and the shifted limit would have constant $`v`$, hence be central, just as in that argument. The integral expressions for both coefficients converge uniformly on a smaller stable chart by $`3d>\beta`$. These arguments apply in particular to a limit starting at zero. Also for fixed $`a>0`$ and $`H\to0`$ we have $`b_H(a)\to b_0(a)`$: use the common reference in (I5)–(I6) with uniformly bounded initial connectors. Compact limits retain this $`a`$ and the Euler shape, so the coefficient continuity applies. This reasoning is uniform for $`a`$ in compact subintervals of $`(0,\infty)`$.

For $`a>0`$ the map

```math
                             a\longmapsto b_H(a)/a                 \tag{X3}
```

is strictly decreasing, also for $`H=0`$. Apply (W4) to two different positive coefficients. For $`H=0`$ the lower-end value of $`\mathcal B`$ is still zero by $`P=O(1/t)`$ and $`H_X=O(t^{4/3})`$. In the basis of (I3), for distinct roots one obtains

```math
 \lim_{t\to\infty}\mathcal B(t)
     =-(\beta-\alpha)(a_1^2-a_2^2)(b_1/a_1-b_2/a_2),
                                                                    \tag{X4}
```

and at the double root the same formula with $`\beta-\alpha`$ replaced by $`1`$. For detail, both the 11 and 12 differences of normalized Grams are $`O(t^{-2d})`$, and the corresponding differences of $`tP`$ are $`O(t^{-2d})`$ by (I3) and the bounded logarithmic derivative of the transverse coordinate. Their products contribute $`O(t^{1/3-4d})=o(1)`$, taking $`d>1/12`$. In the 22 entry use

```math
 tP_{22}=2/3+w'/w+O(t^{-2d}),\qquad
 (H_X)_{22}/t^{4/3}=w^2+O(t^{-4d})
```

with $`w`$ the signed transverse coordinate in (I3). For simple roots the correction to $`w'/w=-\alpha+o(1)`$ is $`-(\beta-\alpha)(b/a)t^{\alpha-\beta}+o(t^{\alpha-\beta})`$. For a repeated root it is $`1/(\log t+b/a)`$ up to exponentially small errors in $`\log t`$. This gives (X4). Strict positivity by (W4) proves (X3).

Under $`X(t)\mapsto l^{2/3}X(t/l)`$, $`l>0`$, the coefficients become

```math
   (l^\alpha a,l^\beta b),\qquad
   (l^\alpha a,l^\alpha(b-a\log l))
                                                                    \tag{X5}
```

in the distinct and repeated cases respectively. In particular $`b_0(1)<0`$ for distinct roots by (X3). For general $`H`$ take $`l=a^{1/\alpha}`$ in (X5) and evaluate at coefficient one from $`l^{-4/3}H`$. As $`a\to\infty`$ the quotient in (X3) tends to $`-\infty`$, by continuity at zero initial Gram. As $`a\downarrow0`$ it tends to $`+\infty`$ for $`H`$ positive definite. Hence (X2) has exactly one solution there, since $`k-m/a`$ is nondecreasing. Moreover for each fixed $`a>0`$ the values $`b_H(a)`$ are unbounded as the starting size varies. In (X5) take $`l\to\infty`$ with input coefficient $`a/l^\alpha`$ from a fixed noncollinear triangle, and use $`b_H(0)>0`$. In the repeated case the logarithmic subtraction is dominated by the power of $`l`$. Thus the rules (X2) never have constant coefficient $`a`$ and no two such rules agree on the entire cone.

## Passage near the Euler shape

We next determine which rules arise from finite destinations. Details are included because a first-order linear approximation alone does not control the second term at a nearly collinear endpoint.

Use the **size** as clock on an expanding portion, writing

```math
       r_*=(9U_*/2)^{1/3},\qquad s=\tfrac32\log(r/r_*).
```

The reduced shape equations are analytic near the Euler rest point. They are the equations in Theorem R at $`h=0`$, with $`d/ds=(2/3)d/d\log r`$. Take a signed normal coordinate $`u=r_*\det Y`$ on the oriented shape sphere, where $`Y=X/r`$, and a longitude $`\eta`$ on the equator vanishing at the Euler point. Use the longitude of the orthogonal projection onto the equator, locally unwrapped. The two coordinates and their first $`s`$ derivatives give four local variables. The longitudinal characteristic roots are $`\gamma>2/3`$ and $`-\gamma-1/3`$, and the transverse roots are $`-\alpha,-\beta`$. For example, in (I2) the angular longitudinal eigenvalue on the right is $`2/9+4\lambda/(9U_*)>2/3`$. The time ratio $`ds/d\log t`$ is one at the equilibrium, and the shape linearization discards the radial and rotation variations. The normalized equation in the size clock gives the same roots. Also the coefficients in (X1) are unchanged when using $`u,s`$ in place of $`t^{-2/3}d(t),\log t`$. Indeed the size ratio to $`r_*t^{2/3}`$ is $`1+O(t^{-2d})`$, and the same holds for the first column length divided by $`r`$ and for $`ds/d\log t`$ on these rays. Corrections of order $`e^{-3ds}`$ do not affect the second coefficient.

Consider the collinear zero-energy ejection whose terminal longitude is $`\eta`$ on the specified ordinary order, placing that terminal size at $`s=0`$. This ejection is unique by the ordered branch description in F. Along it define two solutions of the linear transverse equation, giving their **values** at the end the names $`f(\eta),g(\eta)`$. At $`s\to-\infty`$ normalize the solutions by

```math
    (e^{-\alpha s},e^{-\beta s})
     \quad\hbox{or}\quad
    (e^{-\alpha s},s e^{-\alpha s})
                                                                   \tag{X6}
```

respectively, with exponentially small **absolute** errors, including derivatives. Such normalization is possible and unique. The deviations of the linear equation from its constant matrix are $`O(e^{\gamma s})`$, with $`\gamma>\beta`$. The matrix construction below gives the solutions. Dependence on the ordinary terminal longitude is smooth, also at the Euler shape where the coefficients are constant.

**Location and sign of the first zero.** The first solution in (X6) is positive up to the two ends of the omitted interval of F, where it vanishes simply as a function of longitude. At either end $`g<0`$ for distinct roots and $`g>0`$ for a repeated root.

Here is the endpoint argument. Write $`c(t)`$ for the row of physical positions in mass coordinates on the line in the collinear ejection. For the first normal solution along it choose a perpendicular row variation $`z(t)`$ with

```math
 \ddot z=-zL,\quad
 c\cdot\dot z-\dot c\cdot z=0,\quad
 r_*\det\begin{pmatrix}c\\ z\end{pmatrix}/r^2=u_{\rm lin}.
```

It is the horizontal lift of the normal linearized equation. Explicitly, with $`c=r e`$ and unit row $`e`$, write $`z=r u_{\rm lin} e^\perp/r_*+a_0 c`$. The middle relation is $`\dot a_0=2u_{\rm lin}\langle\dot e,e^\perp\rangle/r_*`$. Integrate with zero constant at zero, which is possible by the outgoing longitudinal rate $`\gamma>\alpha`$. Differentiating the angular momentum relation gives the component of the first equation along $`c`$, and the normal equation gives the other component. Equivalently vary the reduced initial data on an ordinary section and lift by zero angular momentum. By reflection the first variations of size and clock vanish for a normal variation there. We get $`|z|=O(t^{2/3-\alpha})`$, in particular $`O(\sqrt t)`$, near zero.

Until a zero of this normal solution the stacked matrix with rows $`c,z`$ is invertible. Its symmetric logarithmic derivative satisfies the Riccati equation with $`L`$ computed along $`c`$, so the compact-support test in F passes by square completion. Conversely at a first zero $`s_1`$ in physical time subtract a constant multiple of $`c`$ from $`z`$ to make $`z(s_1)=0`$. Extend $`z`$ by zero after that time. The compact test cannot stay nonnegative on any strictly longer arc. Indeed use a cutoff $`\chi`$ from zero to one, linear in $`\log t`$ between $`\epsilon^2`$ and $`\epsilon`$ near zero. By integration by parts the form on $`\chi z`$ is $`\int \dot\chi^2 |z|^2=O(1/|\log\epsilon|)`$. These compactly supported piecewise smooth tests are admissible by approximation away from collision. Nonnegativity would force their form pairing with every smooth compact test to tend to zero, by Cauchy–Schwarz for that form. Yet on tests supported near $`s_1`$ the pairing is given by the nonzero one-sided $`\dot z(s_1)`$ applied to the test value. This is a contradiction. The test in F therefore stops exactly at the first zero. Simplicity follows from the scalar ordinary equation and strict change of longitude along each branch. Changing terminal longitude on the same branch shifts $`s`$ and renormalizes the first solution by a positive factor. The Wronskian of the two solutions starts negative in the distinct case and positive at the double root. Its sign at the first zero, where the first derivative is negative, gives the stated signs of $`g`$.

**Two-term passage estimate.** Let expanding zero-energy arcs start a long passage with data converging at a fixed sufficiently late size to an Euler-limit ray. Suppose they stay in a small Euler chart until a fixed log-size distance before their ends, with the last bounded sections converging, after size normalization, to the corresponding sections of a collinear ejection as above. Let $`S\to\infty`$ be the terminal size clock, $`\eta_S`$ the terminal longitude and $`u_S`$ the terminal signed height. Then for some $`a_S\to a`$, $`b_S\to b`$ of the limiting ray and some $`\epsilon>0`$,

```math
\begin{split}
 u_S&=e^{-\alpha S} f(\eta_S)a_S+
         e^{-\beta S}g(\eta_S)b_S+O(e^{-(\beta+\epsilon)S}),
                                      &&\alpha<\beta,\\
 u_S&=e^{-\alpha S}\{[S f(\eta_S)+g(\eta_S)]a_S+
                         f(\eta_S)b_S\}+O(e^{-(\alpha+\epsilon)S}),
                                      &&\alpha=\beta.
\end{split}                                                        \tag{X7}
```

The same formulas with $`f,g`$ replaced by the final derivatives of the normal solutions apply to the final derivative of height.

To prove (X7), use analytic coordinates straightening the local stable and unstable manifolds of the four-dimensional equation. Take unstable coordinate $`q`$, stable longitudinal coordinate $`p`$ and unchanged transverse pair $`w=(u,u_s)`$. These coordinates can be chosen compatibly with reflection, by subtracting the two analytic graphs in the longitudinal variables. The unstable manifold is collinear and the stable graph is even in $`w`$. In these coordinates the equations have the form

```math
 \begin{aligned}
 q'&=q(\gamma+O(|q|+|p|+|w|^2)),\\
 p'&=-(\gamma+1/3)p+O\big((|p|+|q|)|p|+|w|^2\big),\\
 w'&=[B(q)+C(q,p,w)]w,\qquad C=O(|p|+|w|^2).
 \end{aligned}                                                      \tag{X8}
```

The matrix $`B(0)`$ has the transverse roots. The last decomposition uses the integral of the derivative in $`w`$, so $`C`$ is analytic and even in $`w`$.

Shift the initial section to zero, put the end of the small chart at $`L`$, and prescribe $`(p(0),w(0),q(L)=\xi)`$ in small fixed balls. Integrating the stable components forward and the unstable one backward is a contraction in the supremum norm there, by exponential decay of the kernels. As in the direct analytic chart, the solution depends analytically on the mixed data on uniform smaller balls. Choose $`d<\alpha`$ close enough that $`3d>\beta`$ and choose $`\max(2d,\beta)<j<\gamma`$. On a sufficiently small chart, with $`\tau`$ denoting elapsed size-clock time,

```math
  |q|\le C_1 e^{-j(L-\tau)},\qquad |p|\le C_1 e^{-2d\tau},\qquad
                  |w|\le C_1 e^{-d\tau}.
```

Indeed use the scalar factor of $`q`$, the stable transverse kernel with a small perturbation, and then the quadratic forcing for $`p`$. Denote the solution with $`q=0`$ and the same initial stable data by $`p_0,w_0`$. Let $`\bar q(\tau-L)`$ be the unstable solution with $`\bar q(0)=\xi`$. Then, putting $`J=e^{-j(L-\tau)}`$,

```math
 \begin{aligned}
    |q-\bar q|&=O(J e^{-2d\tau}),\\
    |p-p_0|&=O(J e^{-2d\tau}),\qquad
    |w-w_0|=O(J e^{-d\tau}).
 \end{aligned}
```

The first bound follows by integrating the unstable scalar difference backward with forcing $`O(J e^{-2d\tau})`$ and decay rate larger than $`j`$. For the last two integrate the stable differences forward. In the $`p`$ equation the forcing from $`q`$ is $`O(J e^{-2d\tau})`$ and the coupling from $`w-w_0`$ costs $`O(e^{-d\tau})|w-w_0|`$. In the $`w`$ equation the forcing from $`q`$ is $`O(J e^{-d\tau})`$ and the coupling costs $`O(e^{-d\tau})|p-p_0|`$. Dividing by the claimed bounds leaves integrable exponential kernels, with the couplings absorbed by shrinking the data. These estimates hold on slightly smaller complex parameter balls as well.

For $`\sigma\le0`$ let $`D(\sigma)`$ solve

```math
        D'=B(\bar q)D-DB(0),\qquad D=\mathrm{Id}+O(e^{j\sigma}).
```

This follows by integrating the equation for $`D-\mathrm{Id}`$ from $`-\infty`$, using the constant conjugation kernel with growth at most a polynomial times $`e^{(\beta-\alpha)(\sigma-v)}`$ for $`v\le\sigma`$. The coefficient perturbation is $`O(|\xi|e^{j\sigma})`$. The weighted integral is a contraction for small $`|\xi|`$. This gives (X6) since $`j>\beta`$, with the appropriate initial basis of the normal constant equation. Put $`\widetilde w=D(\tau-L)^{-1}w`$. Then

```math
     \widetilde w'=B(0)\widetilde w+C(0,p_0,w_0)w_0+O(J e^{-3d\tau}).
```

Here $`B(q)-B(\bar q)=O(J e^{-2d\tau})`$ and the same error holds in $`C`$ by its parity and the difference bounds. At zero $`\widetilde w-w_0=O(e^{-jL})`$. Forward integration gives $`\widetilde w(L)=w_0(L)+O(e^{-(\beta+\epsilon)L})`$ for sufficiently small $`\epsilon>0`$, since $`j,3d>\beta`$. The stable solution has the expansion (X1) at this section, with its own coefficients. Restoring the fixed clock origin gives the coefficients $`a_S,b_S`$ in (X7).

Finally transport through the remaining bounded section of the orbit. Longitudinal errors there are $`O(e^{-2dL})`$ and the transverse transport error beyond its linear part is $`O(e^{-3dL})`$ by reflection. Longitude at the end of the unperturbed collinear section is a local smooth coordinate on the unstable curve, including at the equilibrium. Its derivative with respect to $`\xi`$ is nonzero by the unstable eigenvector and strict monotonicity on each outgoing branch. Consequently the actual longitude differs by $`O(e^{-2dL})`$, and using it in $`f,g`$ changes the formula only within its error. The size-clock shifts on the bounded section simply transport the two normalizations in (X6), including the linear shift of the logarithmic coefficient. If the limiting terminal point is itself near the Euler shape one can take this last section to have zero length. The estimates are uniform for mixed data on smaller balls. They also permit prescribing the exact terminal longitude instead of $`\xi`$, by the implicit function theorem since the longitudinal errors tend to zero in first derivatives in the data by the analytic estimates. This proves (X7).

## Applying the passage estimate to all escaping targets

Suppose a sequence defines a function having Euler-limit calibrated rays. Pass to a subsequence with convergent normalized target shape. For any fixed noncollinear initial placement the finite minimizing arcs converge on bounded time intervals to the calibrated ray. Moreover, rescale size by the target radius $`R`$ and physical time by $`R^{3/2}`$. The rescaled arcs converge in Gram coordinates to the minimizing ejection from zero to the limiting shape at radius one. Indeed their rescaled durations stay bounded above and away from zero by the compact endpoint bounds for (G.1). Equivalently use the rescaled kinetic lower bound and the potential lower bound along a bounded-action path of length in time $`T`$, whose radius is at most $`1+O(\sqrt T)`$ by Cauchy–Schwarz. Lower semicontinuity and uniqueness identify the limit.

In the original size, $`v=\sqrt r\,\dot r`$ is nondecreasing at zero energy, and positive on the portion in question once the starting ray is near its Euler limit. At early fixed positive rescaled times the limiting ejection must therefore have $`v\ge\sqrt{2U_*}`$, by comparison with arbitrarily late fixed times on the inner limit. A noncollinear ejection starts with the strictly smaller equilateral value. Hence the limiting ejection is collinear in the omitted interval of F. It has the indicated Euler ordering, and ends at an ordinary point of that closed interval.

The intervening long passage stays in any prescribed small Euler chart if the fixed initial size is large enough and the fixed final fraction of $`R`$ is small enough. To check this, suppose there were exits between sizes tending to infinity and vanishing as fractions of $`R`$. On the intervening region the bounds by inner and outer $`v`$ squeeze $`v`$ to $`\sqrt{2U_*}`$. Equivalently choose successively later initial sections on the limiting inner ray and earlier sections on the limiting outer ejection, and use monotonicity between them. On a fixed short translated time interval about a first exit, a limit in the regular chart must have constant $`v`$, hence zero shape velocity, hence be the Euler equilibrium. This contradicts exit through the boundary of a small ball. The same argument can be made on the incident side of the exit alone. This proves the required uniform assertion, with convergence on the remaining bounded end section by ordinary dependence. In particular (X7) applies with
$`S=(3/2)\log(R/r_*)`$. It uses the same terminal $`S,\eta_S,u_S`$ for every starting placement.

If the limiting longitude is in the relative interior of the omitted interval, $`f`$ is positive there. In (X7) division by $`e^{-\alpha S}f`$ for distinct roots, or by $`S e^{-\alpha S} f`$ at equality, shows that the limiting coefficient $`a`$ is the same at all starts. In particular destinations on a single Euler-limit ray, which approach the Euler shape itself, give a constant rule. The coefficient is the one for that ray by (W1), also when that ray starts at a singular Gram. For the latter assertion one can either apply (X7) to its tail or read off its height by (X1). The equilateral ray analogously gives the equilateral rule by (W3).

At either end of the omitted interval, define for distinct roots

```math
       k_S=\frac{e^{(\beta-\alpha)S} f(\eta_S)}{-g(\eta_S)},\qquad
       m_S=\frac{e^{\beta S}u_S}{-g(\eta_S)}\ \ge0 .
```

Then

```math
                         m_S=k_S a_S-b_S+o(1).                    \tag{X9}
```

Extract limits of $`k_S`$ in the extended real line. If $`|k_S|\to\infty`$ then $`a=\lim m_S/k_S`$ for every starting placement, so the rule is constant. If $`k_S\to k`$ finite, (X9) gives a common finite limit $`m`$ for $`m_S`$. The equation $`b=k a-m`$ excludes $`a=0`$ by $`b_H(0)>0`$. Thus this gives precisely a rule (X2).

At equality $`g>0`$ near the end. When $`S|f|\to0`$ the coefficient $`S f+g`$ stays away from zero and (X7) again gives constant $`a`$. Otherwise extract a subsequence with $`S|f|`$ bounded below and use

```math
           k_S=-S-g(\eta_S)/f(\eta_S),\qquad
           m_S=-e^{\alpha S}u_S/f(\eta_S).
```

Equation (X9) holds again because $`1/|f|=O(S)`$. A bounded $`k_S`$ now requires $`f<0`$, so $`m_S\ge0`$ in this case. The same alternatives apply. This proves exhaustion, including the double root.

## Every extra rule occurs

Fix $`k,m`$ in (X2), one noncollinear start $`H`$, and the corresponding Euler-limit ray of coefficients $`a,b`$ from (X3). Choose either end $`\eta_0`$ of the omitted interval. For increasing $`S`$ prescribe terminal longitudes close to it by the equations for $`k_S`$, using $`k_S=k+\epsilon_S`$, where $`\epsilon_S\downarrow0`$ slowly, for instance $`\epsilon_S=1/\sqrt S`$. These longitudes exist by the simple zero of $`f`$ and nonvanishing of $`g`$. At the repeated root solve $`f/g=-1/(S+k_S)`$, on the side with $`f<0`$.

At a fixed sufficiently late section of the chosen ray prescribe its stable data in (X8) and use the mixed construction for the required longitudes. This gives zero-energy shape solutions starting arbitrarily close to the chosen ray on that section and converging to it on each compact interval thereafter. They lift to physical solutions by the horizontal equation and the size clock. The starting section can itself be used as the initial placement, since only the existence of a calibrated limiting ray is needed. Here $`a_S,b_S`$ in (X7) are **exactly** the coefficients $`a,b`$ of the stable solution. Thus the resulting terminal heights are positive for all sufficiently large $`S`$, since

```math
                        m_S=m+\epsilon_S a+O((1+S)e^{-\epsilon S}).
```

For distinct roots the factor $`-g`$ is positive and at equality $`-f`$ is positive.

No earlier line-up occurs on these segments. In the long small chart the normal solution cannot cross zero and return while the first normal term stays dominant. More explicitly, the same estimate for $`\widetilde w-w_0`$ at any time $`\tau\le L`$ gives

```math
    \widetilde w(\tau)-w_0(\tau)
            =O\big(e^{-j(L-\tau)} e^{-(\beta+\epsilon)\tau}\big)
```

by the identical integral bound. The first component of $`w_0`$ is positive and eventually bounded below by a fixed positive multiple of its norm, since $`a>0`$ and the transverse rate is real. By starting sufficiently late this holds throughout the stable tail. The matrix $`D-\mathrm{Id}`$ is uniformly small in a sufficiently small chart. For initial bounded portions use compact convergence, and on the long remainder use the displayed estimate and $`a>0`$. This proves positivity throughout the small chart. On fixed remaining end sections, after division by $`a e^{-\alpha S}`$ in the distinct case or $`S a e^{-\alpha S}`$ at equality, the heights and derivatives converge to the first linear solution of (X6) along the limiting branch. That solution is positive before its terminal zero with strictly negative terminal derivative. Together with the positive terminal heights this proves the assertion.

These are minimizing arcs by Theorem G.1. Select a locally uniform limit of their normalized destination functions. The converging initial sections and (W1) show that it has the prescribed calibrated ray on its tail, hence the Euler central limit at every start by (W3). Equations (X7)–(X9) now force (X2) at every noncollinear placement. This realizes the extra function, and (W2) and the distinction of the rules show that it cannot be a ray limit.

## Topology

Use the open-at-infinity half plane $`(k,m)`$, $`m\ge0`$, with the following edge at infinity. As $`k^2+m^2\to\infty`$, normalize $`(k,m)`$ to a unit semicircle of directions. For directions with positive first component attach the constant rule $`a=\lim m/k`$. Identify all directions of nonpositive first component with the equilateral rule. These are the actual limits. Indeed at fixed positive definite $`H`$ the root of (X2) is where the strictly decreasing function $`b_H(a)/a`$ meets $`k-m/a`$. At a fixed positive test value $`a`$ the latter tends to $`+\infty`$ or $`-\infty`$ according to the side of the limiting ratio when the first component of the direction is positive. For a nonpositive first component it tends to $`-\infty`$ for every such test value. The same intersection argument gives continuity at all finite $`(k,m)`$. Theorem I, compactness of the functions and (W2) thus give continuity into the normalized functions. The half plane with the semicircle of directions adjoined is a closed half disk, and collapsing a single closed boundary subarc to a point gives a closed disk. For example map it first onto a round disk, and extend a nondecreasing angle map collapsing that arc by interpolating with the identity on smaller concentric circles, with strictly positive identity weight on every interior circle. The resulting quotient is homeomorphic to the function boundary by the continuous bijection from a compact space. The ray limits are precisely the image of the semicircular edge. This completes Theorem X. $`\square`$
