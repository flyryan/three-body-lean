# Orbits that return in a fixed frame

[Subject index](README.md#periodic-motion-and-lineups) · [Reader’s guide](../PeriodicMotion.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_rotation_response.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AW · Prescribed lineups from one fixed triangle](exact_words_check.md)
* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)
* [BB · Six possible directions after a near miss](six_exits.md)

</details>

## The winding which is lost on passing to shape

A triangle tracing a loop of shapes may finish rotated. Even if it closes, its sides may have made the wrong number of full turns. We address both issues. We use the construction at zero angular momentum of Theorem BA, the physical lift of Theorem BB and a signed variation of a connecting orbit. The result concerns the **unreduced** question in the [introduction of Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=1). See also [Montgomery, *Is Every Braid Realized?*](https://www.cambridge.org/core/books/abs/four-open-questions-for-the-nbody-problem/is-every-braid-realized/89FAA25E7B8DF3CAC26B44510C260E18) for the general setting. This is a proposed computer-assisted theorem. The estimates below do not constitute independent review or establish priority.

**Proposed theorem BC.** Fix planar Newtonian gravity, positive equal or sufficiently nearly equal masses, center at rest, and any negative energy. Fix either sign of angular momentum and any positive upper bound on its magnitude.

* Every free homotopy class of loops of **ordered** distinct configurations has a collision-free periodic representative with angular momentum of the specified sign strictly below that bound. All three positions and velocities return in a nonrotating frame.
* For equal masses the analogous assertion holds in the **unordered** space. Positions and velocities return with the prescribed permutation of labels. Repeating the passage a number of times equal to the order of the permutation restores every label.

In the first case these are the conjugacy classes of pure three-strand braids. In the second they are the conjugacy classes of all three-strand braids. In each case one can require least period in the indicated space. Each class has infinitely many such solutions. One compact set away from collisions suffices for all classes, with the energy, masses, gravitational constant, sign and upper bound fixed. In fact the angular momenta for these solutions may be restricted to one closed interval away from zero, chosen inside the specified range. **The value inside the interval may vary from orbit to orbit.** The assertion for a prescribed single momentum in Theorem BA concerns a return modulo rotations.

There is a linear period bound. Choose a positive equilateral reference configuration and a path from it to its permutation representing the desired braid. Let $`m`$ be the length of a reduced list of transverse equator crossings for the path of shapes, and let $`\Delta`$ be the continuous change of argument in radians of $`q_3-q_1`$. There is a representative of period at most $`C(1+m+|\Delta|)`$. The constant is common to all these data but is not estimated numerically.

Here are the topological details we will use. In complex coordinates the ordered space is parametrized exactly by

```math
        \left(q_1,\ q_3-q_1,\ \frac{q_2-q_1}{q_3-q_1}\right)
         \in\mathbb C\times\mathbb C^*\times(\mathbb C\setminus\{0,1\}).
                                                                    \tag{BC1}
```

The third coordinate is oriented shape. Thus with the endpoints fixed, the shape path up to homotopy and the lifted change of argument in the second coordinate determine the homotopy class. Given a loop in the unordered space, choose a base path to the reference configuration and lift the based loop to the ordered space. Its endpoint is a permutation of the start, say $`\pi`$. For labeled loops simply take $`\pi=1`$. These operations only choose a representative of the free class. Translation along the path can impose the center condition. The shape runs between poles, and by the hemisphere argument of Theorem BA a crossing list with adjacent cancellations suffices also for these open paths. Its length is even or odd according to the parity of $`\pi`$. A path lying entirely inside a hemisphere contributes no letters.

We give the rotation test first. The second part of the proof explains why this test controls periodic motions, although the calculation itself follows an orbit at zero energy running between two rest points of the rescaled equations.

## A nonzero derivative of the asymptotic orientation

Set $`G=1/6`$ and the masses to one for this calculation. In (BA1) allow signed momentum $`j`$, writing $`\beta=j/\sqrt r`$. To avoid confusion the three *vectors* $`\beta_i`$ in (BA1) keep their indices. Add $`-2\beta n\times w`$ to $`w'`$, add $`\beta^2/2`$ to $`v'`$, and add $`\beta^2`$ on the left of the energy constraint. Also

```math
             \beta'=-v\beta/2.                                    \tag{BC2}
```

These are the equations from the kinetic metric and reduction of (AW2), allowing arbitrary energy. They make sense with $`hr=0`$ and $`\beta`$ independent. In this boundary system the incoming equilateral point $`R_+`$ has one more growing mode of rate $`1/2`$, and the outgoing Euler point $`A_2`$ one more decaying mode of rate $`2\gamma`$. Here $`k=(1+\sqrt{13})/4`$ and $`\gamma=\sqrt{2U}/4`$ are as in Theorem BA.

Normalize the initial physical orientation at the incoming infinite end by $`Y_0=\mathrm{Id}/\sqrt2`$. Choose the incoming asymptotic amplitudes

```math
 \lim_{\tau\to-\infty} e^{-k\tau}(n_1,n_2)=
       \epsilon(1,c_1),\qquad
 \lim_{\tau\to-\infty} e^{-\tau/2}\beta=\mu,\qquad \epsilon=2^{-15}.
                                                                    \tag{BC3}
```

For $`\mu`$ small there is a unique $`c_1=c_*(\mu)`$ locally near the connection of Theorem BA which leads to $`A_2`$. This follows from the transverse graph test there and the implicit function theorem. Define $`\Theta(\mu)`$ to be the change of argument of the directed gap $`q_3-q_1`$ from the past to the future end on this branch. The angle is lifted continuously. It is well defined since the normalized gap stays away from zero and the frame velocity is integrable at both ends. The limits depend smoothly on the parameters by exponential estimates on the local invariant manifolds. An additive choice of full turns will play no role in the derivative.

**Rotation lemma.** With the normalization (BC3),

```math
                      -27370 <\Theta'(0)<-27327.                 \tag{BC4}
```

The size is sensitive to the choice of incoming coordinates. We need the nonvanishing and its sign.

### Initial chart for the check

Use the physical columns $`Y,P`$, the scalar $`v`$ and three inverse lengths $`d_i`$ as in (BB3), with $`b_i`$ there the fixed columns producing the gaps. The same equations hold with nonzero spin on the zero-energy surface. Indeed $`\beta=\sum_i\det(Y_i,P_i)`$, now with $`i`$ running over the two Jacobi columns. In the following formulas $`\wedge`$ denotes this sum of determinants for any two matrices with two physical columns. Set $`g=\|Y\|^2-1`$. In the **initial power series only** make the polynomial extension off the physical constraints

```math
 \begin{split}
 Y'&=P-(v+g)Y,\qquad
 P'=-\sum_i d_i^3 (Yb_i)b_i^t/6+vP/2-gY/2,\\ v'&=\sum_i d_i/6-v^2/2+g/2,\qquad
 d_i'=-d_i^3 (Yb_i)^t Y'b_i .
 \end{split}                                                     \tag{BC5}
```

Here $`\|Y\|^2`$ is extended bilinearly. The correction terms vanish on physical states. They remove a redundant expanding direction from the coefficient calculation.

For clarity, the physical graph is analytic in the amplitudes of (BC3). On the analytic unstable manifold in the reduced variables let $`x`$ be the two growing angular coordinates in linear projection and use $`\beta`$ as the third. The homographic solutions $`x=0`$ with purely radial and rotational motion give an invariant axis. Thus $`x'=kx+O((|x|+|\beta|)|x|)`$ and $`\beta'=\beta/2+O((|x|+|\beta|)|\beta|)`$. Backwards these coordinates decay at rates at least $`k-\delta,1/2-\delta`$ on a small complex neighborhood for arbitrarily small $`\delta>0`$. Variation of constants gives the two analytic limits in (BC3), tangent to identity. For the first, $`n_{1,2}-x`$ is $`O((|x|+|\beta|)|x|)`$ by the axis and the linear projection. As in the physical lift of Theorem BB the rotation equation has a normally convergent integral, with the additional angular rate $`\beta`$. This proves the claim locally, with an arbitrary pair of small first amplitudes in place of $`\epsilon(1,c_1)`$.

At the equilibrium $`(Y_0,-Y_0,-1,1,1,1)`$ the first coefficients for a pair $`(p,q)`$ of angular amplitudes are

```math
 L=\frac{1}{2\sqrt2}\begin{pmatrix}p&q\\q&-p\end{pmatrix},
 \quad \delta Y=L,\quad \delta P=(k-1)L,\quad
 \delta v=0,\quad \delta d_i=-\beta_i\cdot(p,q,0)/2 .
```

For the third amplitude they are $`2J_0Y_0,-J_0Y_0,0,0,0,0`$ with $`J_0`$ a positive quarter turn of the physical plane. The linear solves for a monomial of degree $`(a,b,c)`$ use frequency $`(a+b)k+c/2`$. In particular there is no resonance of twice the third rate with a redundant mode. To check this, the three errors $`d_i^{-2}-|Yb_i|^2`$ have derivative zero. On their zero set put $`Q=\|P\|^2-2V`$ and $`D=\langle Y,P\rangle-v`$. At the rest point the linearized equations for $`(g,Q,D)`$ have matrix

```math
                    \begin{pmatrix}0&0&2\\0&-1&0\\0&1&1/2\end{pmatrix}.
```

The physical modes are the two angular pairs, the spin and the neutral rotation. None of the positive rates $`1/2,k`$ occurs as a sum of two or more positive rates.

The initial series and its proof of continuation use (BA10) with the decay in the denominator replaced by $`(N+1)/2`$, the slowest possible decay of the omitted monomials. On the radius $`1/32`$ the polynomial field bound is less than $`.195`$. On the neighborhood of radius $`1/1000`$ the derivative bound is less than $`9.24`$. The series and its error stay inside this neighborhood on the radius $`\epsilon`$. All amplitudes of the test have modulus at most $`\epsilon`$.

### Two coupled input directions

Use the following **exact** decimals, with all shown digits retained.

```math
 \begin{split}
 c_0&=0.05146368965164890923392683747620289934863768675280278932027378853014172,\\ L_0&=-1028.316523498921186488329234038904765464410079506638699,\\ d&=3\cdot10^{-45},\qquad h_0=10^{-45},\\ c_1&=c_0+d\xi+L_0 h_0\eta,\qquad \mu=h_0\eta,\qquad |\xi|,|\eta|\le1 .
 \end{split}                                                     \tag{BC6}
```

These are proposal constants. No accuracy assumption about their origin is needed. The second input changes spin and direction together. Near the outgoing Euler state an uncompensated change excites a very large growing longitudinal mode.

Start with the center and both linear columns in $`(\xi,\eta)`$. For a monomial of total degree $`q`$ the discarded terms at the input cost at most

```math
  \binom q2 \epsilon^q\left(d+(|L_0|+\epsilon^{-1})h_0\right)^2
```

times the coefficient bound, since each factor after division by $`\epsilon`$ has constant plus variation at most one. Add the initial series tail and rounding. Integrate (BC5) with all $`g`$ corrections omitted, including in the evaluation of $`Y'`$ in the last equation. Use the signed transport (BA11) with both complex columns, adding both magnitudes in the input to each step and both rounding errors. The grids are those of Theorem BA with the step caps multiplied by the factors below. The predictor and transport degrees are $`n,m`$.

| Fractional bits | Initial $`N`$ | $`n`$ | $`m`$ | Factor |
|---:|---:|---:|---:|---:|
| 384 | 30 | 78 | 40 | $`2/3`$ |
| 428 | 32 | 86 | 43 | $`1/2`$ |

At the terminal cut 44, compute the sphere coordinates from $`Y`$ using the quadratic formula of Theorem BA and $`w=Dn(Y)P-2vn`$. Use the same variables $`(u,m,z,D)`$ of its terminal graph, adjoining $`\beta`$. In products of two affine enclosures keep the center and the two linear terms. Bound the error by each center magnitude times the other error and the product of total deviation bounds. A total deviation includes both linear columns and the error. Each row has the form

```math
            C+d\,A\xi+h_0 B\eta+\mathcal E,\qquad |\mathcal E|\le e.
```

For $`|\xi|\le1/2`$ at $`\eta=0`$ the errors in the two derivatives after dividing by $`d,h_0`$ are at most $`2e/d,e/h_0`$ respectively by Cauchy's estimate. Also form the scalar row $`Y_c\wedge Y`$ where $`Y_c`$ is the **numerical** terminal center. This measures an infinitesimal rotation relative to a fixed reference. We account for replacing $`Y_c`$ by the actual terminal frame below.

### The moving stable graph and the angular tail

The terminal chart has $`x>.99,\ v>1`$. In the real norm of Theorem BA add $`|\beta|`$ to the list whose maximum is taken. On the cube of radius $`1/800`$ interval differentiation gives upper row sums for the nonlinear parts of $`u,m,D,\beta`$ respectively of

```math
                  .0344,\quad .0344,\quad .0296,\quad .00049.
```

The $`z`$ row has zero nonlinear part. The added terms in the two acceleration coordinates $`y'',z''`$ are $`-2\beta(zx'-xz')`$ and $`-2\beta(xy'-yx')`$. The speed $`v`$ uses the additional subtraction of $`\beta^2`$ under its square root. The linear part of the spin equation is $`-2\gamma\beta`$. Thus the contraction of the bounded forward problem is below $`.11`$ by the four denominators $`a,b,\gamma,2\gamma`$ of the terminal rates in Theorem BA. With the norm weighted by $`e^{\tau/8}`$ from the cut the contraction is below $`.21`$. Indeed even subtracting $`1/8`$ from all four denominators suffices. In particular $`u=H(s)`$ for $`s=(m,z,D,\beta)`$ satisfies

```math
        \|DH\|<1/8,\qquad H(0,z,D,0)=0
```

on the stable half ball. The second identity is the zero-spin isosceles symmetry. The weighted contraction shows that a stable variation of initial size $`S`$ in $`s`$ gives a variation of the entire trajectory in these coordinates bounded by $`S e^{-\tau/8}/.79`$. This follows by differentiating the contraction, or by first bounding differences in the weighted norm.

Here are explicit tests using the rows of (BC6). Set

```math
 M_i=|C_i|+d|A_i|/2+e_i,\quad
 C_i'=|A_i|+2e_i/d,\qquad B_i'=|B_i|+e_i/h_0 .
```

For vectors of nonnegative upper bounds on $`s`$ use $`N(s)=\max(s_m,s_z+s_D,s_\beta)`$. Each grid verifies

```math
 \begin{split}
  N(M)&<1/1600,\\ -d A_u/2-|C_u|-e_u-M_m/8 &>3\cdot10^{-26},\\ L=-A_u-2e_u/d-N(C')/8 &>3\cdot10^{19}.
 \end{split}
```

In the second line $`\eta=0`$, hence $`\beta=0`$ exactly. These tests give opposite signs and a strictly negative direction derivative of $`u-H(s)`$ at the crossing. The interval belongs to the direction interval of Theorem BA, so the zero is that same connection. Implicit differentiation gives

```math
 \begin{split}
 |c_*'(0)-L_0|&\le \delta=(B_u'+N(B')/8)/L<10^{-19},\\ \|\partial_\mu s\|&\le S=N(B')+\delta N(C')<2.
 \end{split}
```

All the tests are on inequalities with rational endpoints. In particular the apparent precision of $`L_0`$ in (BC6) is not used to infer this cancellation.

For the angle row the bound on the error of the compensated linear entry $`B`$ as an estimate of $`\lambda=Y\wedge\partial_\mu Y`$ at the cut is

```math
 e/h_0+\delta C' +
 \left(\sum_{i\in Y}(d|A_i|+h_0|B_i|+e_i)\right)
 \left(\sum_{i\in Y}(B_i'+\delta C_i')\right).
```

The sums here are over the four physical components only. They bound the cost of replacing the numerical frame with the actual one. The resulting interval is inside $`(-27349,-27348)`$.

Finally differentiate $`\beta=Y\wedge Y'`$ along the family. The curvature identity is

```math
    \lambda'=\partial_\mu\beta+2Y'\wedge\partial_\mu Y
       =\partial_\mu\beta+\tfrac12 n\cdot(w\times\partial_\mu n).
```

For the second equality one may rotate the physical frame and use a unitary change of Jacobi coordinates to put the complex pair at $`(1,0)`$, or expand the quadratic shape map using the two tangency conditions. On the base tail $`|w|<4/1400`$ from Theorem BB, and $`|\partial_\mu n|\le 3S e^{-\tau/8}/.79`$ from $`x=\sqrt{1-y^2-z^2}`$. The remaining error is bounded by

```math
             8(1.01) S/.79<21 .
```

At the outgoing end the shape variation vanishes and $`Y`$ varies by rotation only. Its limiting $`\lambda`$ is exactly the phase derivative, since the incoming frame was fixed. This proves (BC4). $`\square`$

For reproduction see [the physical calculation](../../checks/src/rotation_response.py), [initial coefficient solver](../../checks/src/pole_series.hpp), [signed transport](../../checks/src/global_variations.hpp) and [verifier](../../checks/research/verify_rotation_response.py).

    python3 checks/research/verify_rotation_response.py --refine

The verifier also checks the curvature identity and the constraint linearization symbolically and rejects changes in orientation, the root sign and the error sizes. Both grids use the same interval backend.

## An empty reduced word with adjustable physical rotation

We now pass from the orbit of the rotation lemma to a family of **ordinary** returns at the prescribed negative energy. Use the two disks at the positive equilateral maximum in Theorem BA. In part 2 of its passage lemma choose the same $`R_+\to A_2`$ connection on both sides, the second in reversed time. We call this a neutral passage since the reduced list is empty. The physical change of argument need not vanish.

The following more precise facts about the passage are needed. Write $`\nu`$ for the focus frequency in log radius as in (BA4), and set

```math
             L_n=2\pi n/\nu,\qquad j=\rho e^{-L_n/2}.             \tag{BC7}
```

There is a fixed $`\rho_0>0`$ such that for $`|\rho|\le\rho_0`$ and all sufficiently large $`n`$ there are smooth passages of type (BA9), with both outputs tending to zero in $`C^1`$ on fixed small parameter balls, including the derivative in $`\rho`$. Closing a single passage by the contraction in Theorem BA gives a reduced periodic motion. Denote its total **lifted** change of argument of $`q_3-q_1`$ by $`F_n(\rho)`$. Then

```math
       F_n\to F\text{ in }C^1,\qquad F(0)=0,\qquad F'(0)<0 .    \tag{BC8}
```

These assertions hold also for sufficiently near equal masses, using the actual nearby frequency in (BC7). We prove them in detail because continuation for a fixed, finite orbit alone gives no uniform estimate on this scale of $`j`$.

### Passage with two different radial scales

Use local log radius on each end as in (BA2). Near $`R_+`$ take a fixed entry radius $`r_*`$ and length $`l_R`$. At log distance $`u`$ from entry,

```math
        r=r_*e^{-u},\qquad
        \beta=(\rho/\sqrt{r_*})e^{(l_R-L_n)/2}e^{(u-l_R)/2}.
```

On the section near $`A_2`$ let the fixed exit radius be $`r_0`$ and take length $`l`$. Then

```math
        r=r_0 e^{u-l},\qquad
        \beta=(\rho/\sqrt{r_0})e^{(l-L_n)/2}e^{-u/2}.              \tag{BC9}
```

Take the negative of $`\rho`$ in reversed time. We use bounded ranges for the offsets of the lengths from $`L_n`$. Their centers are supplied by the zero-spin match of Theorem BA. The entry and exit cut choices may differ between the poles and the Euler region. The logarithmic length difference $`l_R-l`$ across the intervening compact transport stays bounded.

The vector fields on the two long passages again vanish in the angular variables on the homographic axis for every prescribed radial and spin profile. Their angular derivatives differ from their limiting linear matrices by $`O(|W|+r+|\beta|)`$, where $`W`$ is the local angular displacement and speed. The additional terms and their derivatives have the exponential bounds at the ends used in (BA2)–(BA3). Use offsets, $`\rho`$ and disk parameters as independent variables, **holding $`L_n`$ fixed**. For instance the derivative of the incoming spin profile at fixed left distance with respect to $`l_R-L_n`$ is zero, whereas at fixed right distance it is half the profile. Thus the estimates of (BA3) and the proof of convergence with derivatives at fixed end distances still apply. The limiting problems now retain the appropriate spin profile. Derivatives of those profiles must be retained as well. At the left end of the incoming passage the limiting crossing on the disk is unchanged. At its right end the limit is a curve in the extended unstable manifold with $`\beta`$ prescribed on the exit cut.

Transport on the intervening compact arc is smooth also at $`r=0`$ by (BC2) and the other rescaled equations. The change of parameters to $`(l-L_n,x)`$ on the Euler entry section, with $`x`$ the unstable longitudinal coordinate, is invertible for small $`\rho`$ by the same two-by-two derivative check as in (BA2). At $`\rho=0`$ its limiting diagonal entries are one and a nonzero transverse derivative, with the length-to-$`x`$ entry zero. It remains invertible on the fixed neighborhoods after shrinking them. Thus, on either side, solving the limiting Euler passage at its entry selects a connection in the extended boundary system. It belongs to the stable manifold of $`A_2`$ since its forward limit in that system is the equilibrium, including $`\beta\to0`$. This is the branch of the rotation lemma by local uniqueness. To obtain these end limits before the final match, one uses the half-line integral equations of (BA2) with fixed exit data for the incoming passage and the decaying spin profile for the Euler passage. The transverse equation selects the free incoming direction. At the other end of the Euler passage the spin profile disappears. Here the limiting exit family is the same collinear unstable family as at zero momentum.

For clarity about the scaling of the parameter in (BC3), place the time origin on each limiting boundary orbit by specifying its first angular amplitude $`\epsilon`$. The nonzero first amplitude at the reference orbit makes this possible by a smooth time translation. If the Euler entry is at $`\tau_e`$, (BC2) gives

```math
   \mu=\beta(\tau_e)e^{-\tau_e/2}
             \exp\left(\tfrac12\int_{-\infty}^{\tau_e}(v+1)\,d\tau\right).
                                                                    \tag{BC10}
```

The factor multiplying the entry $`\beta`$ is smooth and strictly positive. This establishes that the derivatives of the two limiting $`\mu`$'s with respect to $`\rho`$ at zero have opposite signs, positive for the forward leg and negative for the reversed one. A change of the entry cut or a varying length offset does not change the signs, since the entry value is proportional to $`\rho`$.

### Normal matching with the spin forcing

The angular normal equation on the Euler ends now has a source. In the notation of (BA4) the extra term on the right of the equation for $`\alpha''`$ is $`-\beta(n\times w)_3`$. The first-order system in $`b_*`$ therefore has an additive term bounded with its parameter derivatives by $`C|\rho|e^{-u/2}`$ for the functions, and by $`Ce^{-u/2}`$ for their first derivatives. The two sides use the forward normal coordinates as before. Changes in the homogeneous coefficients satisfy the bounds for $`E(u)`$ in (BA4).

Remove the constant propagator on the first half. The transformed forcing is bounded by $`Ce^{-u/4}`$, also after differentiation. Its integral converges, giving a modified incident vector $`u_+`$ or $`u_-`$ in (BA5). These vectors stay nonzero by continuity. On the second half the forward propagator from $`u`$ to $`l`$ is bounded by $`C e^{-(l-u)/4}`$ because the perturbation of its coefficients has bounded integral. Derivatives in the offsets and disk parameters have the same bound by variation of constants. Thus the second-half source costs only $`O(e^{-l/8})`$ after multiplying the output by $`e^{l/4}`$, with the same bound for the differentiated estimate. The motion of the midpoint contributes a term of that size or smaller. The identical estimates hold on the reversed side with length $`m_1`$. The exit matrices in (BA5) are unchanged in the limit. On finite transport to the maximum of the Euler orbit an additional forcing of order $`j`$ vanishes after the normal rescaling.

The limiting longitudinal equations are unchanged. In the two normal equations cancel the common scalar $`e^{-L_n/4}`$ and use $`\nu L_n=2\pi n`$. The result converges in $`C^1`$ in the offsets, the free longitudinal data and the additional parameters. At $`\rho=0`$ it has precisely the transverse match established using (BA6)–(BA7). The implicit function theorem gives a branch over a fixed neighborhood of zero in $`\rho`$ with converging first derivatives. This proves the asserted uniform version of (BA9) by taking the left limits on the two original disks. The passages stay ordinary, since all the limiting portions have normalized gaps bounded below and the radii of actual passages are positive. Their reduced class cannot change on this parameter interval. This last statement needs no count of nearly tangent syzygies at nonzero spin.

### Reconstruction and dependence on the masses

For the single closed passage the reduced section state tends to the radial maximum in $`C^1`$. Hence the initial and final radial portions of fixed positive size give zero rotation in the limit. The same holds for the central Euler portion of fixed positive size. On the long ends the instantaneous angular speed of the directed gap in the rescaled time is a smooth function of the normalized frame and its derivative, since the gap is bounded away from zero there. It is bounded by $`C(|w|+|\beta|)`$ and can equally be expressed using shape, its derivative and $`\beta`$ in a local slice for rotation. In log radius these bounds include a bounded factor $`1/|v|`$. Bounds of the form (BA3) and (BC9) apply to the integrand and its derivatives, taking derivatives at fixed distance from the nearer end. Split at the midpoint, whose moving boundary term tends to zero. Truncation to fixed end distances followed by exponential tail bounds gives convergence of the **real, unwrapped** integrals in $`C^1`$. On the compact face transports this follows from smooth dependence. Thus

```math
                F(\rho)=\Theta(\mu_+(\rho))-\Theta(\mu_-(\rho)).
```

The two limiting zero-spin paths are identical, with the second traversed backwards. This gives $`F(0)=0`$ as a real number. Equations (BC4) and (BC10) give the strict derivative in (BC8).

For nearby masses one uses the mass-orthonormal columns and the new shape potential. The meridian, four-letter and matching intersections at equal masses are transverse. The equilateral and Euler rest points and their stable and unstable spaces vary smoothly, with the Euler point kept at the same middle label. The unit normal to the equator and its velocity still give the normal two-dimensional subsystem at zero spin, since reflection preserves the equations. The limiting longitudinal and normal splittings and the two positive decay rates of the incoming passage persist. In the normal equation the constant real part in log radius is still $`-1/4`$, and the frequency $`\nu`$ stays positive. One can choose the same small neighborhoods and exponential rates in the preceding estimates. The half-line equations and the matching equations therefore depend continuously with their first derivatives in the passage variables on the masses. Here take the translated lengths using each system's own $`\nu`$, without differentiating $`L_n`$ in the masses. Equivalently, define the incoming parameter by the spin on a fixed transverse cut, using (BC10) only at equal masses to check the derivative. This avoids a simultaneous eigenbasis convention at a double equilateral rate. The limiting rotation derivative stays strictly negative and the zero-spin cancellation is exact. The transverse match on a fixed translate persists, since after factoring and translating the limiting equations are small $`C^1`$ perturbations of the equal-mass equations. This proves (BC8) on a neighborhood of equal masses.

## Keeping the sign of the angular momentum under control

If both signs of angular momentum are allowed, (BC8) already gives rotations of both signs on a small interval. To use only one sign we need a second, fixed passage.

**A second empty path.** At zero angular momentum, in the positive hemisphere, take the four-letter prefix $`P=3213`$ with **even** final run of 2's in part 1 of the passage lemma of Theorem BA. Use part 2 with identical incident connections to return to the original section. This gives an ordinary map of the form (BA9), realizing $`P`$ after cancellations, without the first two steps of the single-letter construction. Its cyclic rotation approaches $`\theta`$ of (BB1) modulo $`360^\circ`$ as the passages are chosen successively late. Indeed the directed outer pair of the Euler segment is $`13`$. The entering connection turns it by $`\theta`$, the radial Euler segment keeps it fixed, and the isosceles exit also keeps it fixed by zero spin and the isosceles symmetry. The final two-sided match has mutually cancelling limiting rotations. In this calculation the initial and final orientations of the positive equilateral frame can be measured by either gap $`13`$ or gap $`12`$.

Append a realization of $`P^{-1}=3123`$ with **four single-letter blocks** of (BA8). To compute its limiting rotation use the direction of $`q_2-q_1`$ as reference. At an equilateral shape of sign $`s`$ the directed outer gaps of the Euler orders with middle labels $`1,2,3`$ have angles relative to this reference of $`s\phi_1,s\phi_2,s\phi_3`$, where

```math
                    (\phi_1,\phi_2,\phi_3)=(120,60,0)^\circ .
```

The gaps are directed from smaller to larger outer index. In a single block for $`j`$, the two four-letter incident prefixes are reverses, related by an odd permutation and a physical reflection to keep the pole fixed. Choose them this way. Their turns of the respective outer gaps are opposite. The first excursion ends at the same pole, the second at the opposite pole with outer pair of middle label $`j`$. Thus the change of the reference angle is $`2s\phi_j`$ modulo a full turn. An index swap reversing a directed gap at **both** ends has no effect on its change of angle. The last matching excursion again contributes zero in the limit. For $`3123`$ from the positive pole this gives $`2(0-120+60-0)=-120`$ degrees.

Consequently the five blocks together have empty reduced list and cyclic rotation approaching $`\theta-120^\circ`$ modulo a full turn. This is strictly separated from zero modulo a full turn by (BB1). The limiting statements have the following precise meaning. For a fixed finite number of blocks, choose the stages of the passage lemma sufficiently late in their order of construction. On each individual encounter the integral convergence follows from (BA3) applied to the frame speed, just as in (BC8). A fixed earlier stage is followed up to a small cut with arbitrarily small error by taking subsequent stages sufficiently late. The angular integral on the discarded tails is arbitrarily small by exponential convergence. The matched cyclic endpoints tend to the radial maxima because the images in (BA9) can be made arbitrarily small. These facts approximate the asserted sum of angles to any given tolerance. They do not require taking an infinite number of excursions on one trajectory.

Fix such finite stages with cyclic rotation $`B(0)\ne0`$ as a real number. Time reversal yields the opposite real value at zero spin. We may use both directions of the five-block path. To see directly that the reversed passages have the same contracting description, take coordinates on each section in which velocity reversal at zero spin exchanges $`a,b`$. This is possible since it interchanges the transverse stable and unstable slices. For example, take a submersion vanishing on one slice and its composition with reversal as the other coordinate. Equivalently, linearize the finite symmetry group at the radial maximum by an invariant metric, then subtract the graphs of the two transverse slices in the resulting complementary spaces. The latter construction also makes the permuting symmetries at equal masses linear on the coordinates, preserving each factor under a permutation of the poles and acting by isometries in suitable norms. Indeed graphs of the two slices transform equivariantly, so subtracting both has this property and has identity derivative. Choose section coordinates compatibly at the two poles. Reversal carries (BA9) to equations of the same form with inputs and outputs in reverse order. All these finite passages continue for small signed momentum by their ordinary transversality. They have bounded first derivatives in $`j`$. For nearby masses use the same finite choices continued from equal masses, retaining the nonzero rotation of the chosen sign. Call the chosen five-block path the compensating path.

### Choosing an interval of angular momenta

Write $`\sigma=1`$ or $`-1`$ for the prescribed sign. Take $`\rho=\sigma t`$, with $`t`$ now a **parameter**, and choose the compensating path with $`\sigma B(0)>0`$. For small $`t>0`$, $`\sigma F(\sigma t)`$ is negative with derivative bounded above by a negative constant by (BC8). The function $`B(j)`$ is the lifted rotation of the reduced periodic solution obtained by using the five fixed blocks cyclically.

We also require a way to recognize the long neutral passage from the orbit itself. All the fixed blocks, including the single-letter choices for arbitrary words, have uniformly bounded numbers of contacts. At zero spin these crossings are transverse, and the bound persists on small parameter balls for small $`j`$. Choose a finite portion of the incident $`R_+\to A_2`$ connection with more transverse crossings than this common bound. It exists by the stable focus and noncollinearity. For instance in (BA4) on the limiting end the angular rate stays away from zero as the coefficients approach their limits. This finite portion persists on the incoming side of every sufficiently late neutral passage on a sufficiently small fixed $`\rho`$ interval by the end convergence. The property also persists for near equal masses. Thus a neutral passage has strictly more syzygies than any of the fixed individual blocks. If needed shrink the signed interval before making the choices below.

Choose $`0<t_1<t_2`$ and a positive rational $`\alpha`$ with

```math
        \sigma[F(\sigma t_1)+\alpha B(0)]>0,\qquad
        \sigma[F(\sigma t_2)+\alpha B(0)]<0 .
```

This is possible by strict decrease. Take a **fixed** $`n`$ sufficiently large in (BC7). The prescribed upper bound on $`|j|`$ holds on $`[t_1,t_2]`$. By (BC8) and smoothness of the fixed compensating path the same two strict signs hold for

```math
          \sigma\,[F_n(\sigma t)+\alpha B(j)],\qquad
                            j=\sigma t e^{-L_n/2}.               \tag{BC11}
```

Its derivative is strictly negative throughout the interval, increasing $`n`$ if necessary. The angular momentum now has one specified sign and ranges over a closed interval disjoint from zero. We have kept every choice so far independent of the braid to be realized.

## Closing the physical orbit

Take any reference path as in (BC1) and its reduced list $`W`$. Start at the positive section. Use in succession

1. $`K`$ copies of the neutral passage,
2. $`H`$ copies of the five-block compensating path,
3. the single-letter blocks for $`W`$.

Require $`K`$ to be a positive multiple of the denominator of $`\alpha`$ and set $`H=\alpha K`$. The last pole is the pole prescribed by $`\pi`$. Close the reduced states by identifying the final section with the initial one by $`\pi^{-1}`$. For a pure braid this identification is the identity. For a permutation use equal masses and the equivariant coordinates above. The same contraction on the product as in (BA9) works across the join because the permutation respects the factors and their norms. The closed reduced states depend smoothly on $`t`$ by the implicit function theorem. All chosen blocks are ordinary first returns between the indicated section neighborhoods, using the separation in Theorem BA also for the long neutral passages. The neighborhoods may be chosen invariant as a union under all the permutations when the masses agree.

Use a nonrotating physical reconstruction, choosing the direction of the initial gap $`13`$ to be the reference direction. Denote the resulting initial configuration by $`q(t)`$, and the unwrapped change of argument of $`q_3-q_1`$ along the reconstructed orbit by $`A(t)`$. For each starting configuration use a short initially unrotated connector from the reference equilateral configuration to $`q(t)`$, inside the same hemisphere. It can be chosen with gap $`13`$ of constant argument. Let $`\delta_\pi(t)`$ be the change of argument of gap $`13`$ on the **permuted** connector, with $`\delta_1=0`$. Its magnitude and first derivative are bounded uniformly, since the endpoints stay near the reference section and the starting-state derivative is uniformly bounded by the contraction. The required equation is

```math
                         A(t)-\delta_\pi(t)=\Delta.              \tag{BC12}
```

In fact the reduced endpoint is the permutation of the starting state, modulo rotation. Equation (BC12) gives the correct argument at the endpoint and hence determines that rotation exactly. It gives the correct velocities too, since the reconstructed state is determined up to one common rotation. The reference connector and the reverse of its permutation now turn the trajectory into a path with the specified exact endpoints, shape class and lifted angle. The connector lies entirely within a hemisphere, as does its permutation. By (BC1) the path has the required homotopy class. Projecting away the connectors gives the required free class.

Here is the quantitative estimate for (BC12). With constants depending on the fixed choice of passages, uniformly in $`K,H,W,t`$,

```math
     A(t)-\delta_\pi(t)
                = K F_n(\sigma t)+H B(j)+O(1+m),                \tag{BC13}
```

including one derivative in $`t`$. Each individual passage contributes a smooth real integral on a compact domain. Its first two derivatives are bounded on that domain, since at this step **all** stages are finite and fixed. Iteration of the simultaneous assignment (BA9) has a common contraction factor $`q<1`$ in the maximum norm. The values at a site inside a repeated block differ from those for its periodic repetition by at most $`C q^d`$, where $`d`$ counts assignments to the nearer edge, since the first $`d`$ iterates starting from zero coincide. The corresponding derivative error is bounded by $`C'(1+d)q^{d-1}`$. For example the derivatives of the iterates are bounded by a geometric series, and the next derivative error is at most $`q`$ times the preceding one plus a constant times the preceding value error, by the uniform second derivative bound. These estimates sum to a constant over each repeated run. The $`m`$ remaining passages have bounded values and first derivatives. This proves (BC13), including the possible permuting join.

The two signs of (BC11) now give a solution of (BC12) by continuity for every sufficiently large admissible $`K`$. It suffices to take a multiple between $`C_1(1+m+|\Delta|)`$ and $`C_2(1+m+|\Delta|)`$ for suitable constants. In fact the derivative of the left side is nonzero at the solution for sufficiently large $`K`$, by the derivative version of (BC13). The return is uniformly hyperbolic after fixing angular momentum and reducing rotations, by the argument following (BA9) applied to these same finite maps. For a permutation one may repeat through its order. The angular transversality refers to varying angular momentum along the reduced periodic branch. The full autonomous flow has symmetry directions.

Each passage has physical duration between fixed positive constants and the finite union of compact passage families stays away from collisions. Restoring the circle of rotations preserves compactness. Every constructed period contains exactly **one** nonempty cyclic run of the long neutral passages and also a nonempty run of other passages. The distinction is visible from the number of line-ups between consecutive visits to the section neighborhoods. A shorter period in the specified space would permute these visits cyclically, preserving their types. For an unordered return this uses invariance of the section union and of the lineup count under permutations. A proper cyclic shift cannot preserve the single start of the neutral run. Nor can a shorter positive period fix that visit as a point of the time circle. This proves the least-period assertion. Letting the admissible $`K`$ tend to infinity gives unbounded least periods, hence infinitely many distinct solutions for every class.

A change of units permits any common mass, $`G>0`$ and negative centered energy. The choice of the upper bound on angular momentum can be made after this change, by choosing $`n`$ in (BC7). This completes the argument. $`\square`$
