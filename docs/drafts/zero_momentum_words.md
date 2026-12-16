# Repeating orbits at zero angular momentum

[Subject index](README.md#periodic-motion-and-lineups) · [Reader’s guide](../PeriodicMotion.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_zero_spin.py)

**Research draft.** The full argument has not been verified in Lean.

## The assertion and its scope

Take three labeled point masses moving in a plane under Newtonian gravitation. Fix negative center-of-mass energy. Identify configurations differing by translations and proper rotations, retaining the labels. A *relative periodic orbit* returns with positions and velocities rotated by the same angle in the center-of-mass frame. The period in this statement may be a multiple of a shorter one.

**Proposed theorem BA (computer-assisted).** For equal or sufficiently nearly equal positive masses and **exactly zero angular momentum**, every reduced free homotopy class contains a collision-free relative periodic orbit. The empty class is included. One compact subset of the ordinary reduced energy surface suffices for all the orbits, at fixed masses, energy and gravitational constant. In fact the construction persists in a common neighborhood of zero angular momentum.

This is a proposed answer to [Moeckel and Montgomery, Section 3, Question 1](https://arxiv.org/pdf/1412.2263#page=16). Their [Theorem 1](https://arxiv.org/pdf/1412.2263#page=1) treats sufficiently small **nonzero** angular momenta. Here the orbits at zero angular momentum have extra crossings whose labels cancel in pairs. We do not assert exact realization of every unshortened list at zero angular momentum. We make no priority claim. The proof includes a finite interval calculation and analytic passage arguments. The latter require mathematical review independently of the software.

Here is the topological convention. Shape is a point on the oriented sphere with the three binary shapes deleted. Size is a positive real factor. The equator consists of line-ups, with three arcs labeled by the body in the middle. A transverse crossing is called a syzygy. Record these labels in time order. Consecutive identical labels cancel in pairs, also at the join of a cyclic list. A choice of starting hemisphere and an even cyclic list describe a class. In fact each hemisphere is contractible, each arc is an interval and one can move each contact along its arc, then deform the intervening paths in their hemispheres. A consecutive pair across the same arc can be pushed back through it. Every loop has a transverse representative, including one entirely within a hemisphere for the trivial class. This is the [syzygy description](https://arxiv.org/pdf/1412.2263#page=2). Preserving the initial hemisphere when deleting pairs is important.

The main issue is how to return from a near collision without using angular momentum. We use a connecting orbit on the collision manifold with incoming equilateral shape, outgoing Euler shape and the initial crossing list $`3213`$. Its subsequent crossings all have middle body 2. Relabeling produces a useful family of four-letter prefixes. An excursion using one such prefix can end at a *new* triple collision in a limiting construction. Repeating that procedure alone would not close a periodic orbit. We use a separate two-ended match to close each block of excursions in the ordinary phase space. The block has the effect of just one prescribed letter after cancellations.

## Equations and rest points

By choice of units we can start with masses one, $`G=1/6`$, and arbitrary energy $`h<0`$. In the plane use the mass-orthonormal Jacobi vectors

```math
       X_1=(q_2-q_1)/\sqrt2,\qquad
       X_2=\sqrt{2/3}\,(q_3-(q_1+q_2)/2).
```

Write $`r^2=|X_1|^2+|X_2|^2`$, and use the unit shape sphere

```math
       n=(|X_1|^2-|X_2|^2,\ 2 X_1\cdot X_2,\ 2\det(X_1,X_2))/r^2 .
```

Write $`p=(0,0,1)`$ and in pair order $`12,13,23`$ put

```math
 \beta_i=(1,0,0),\ (-1/2,\sqrt3/2,0),\ (-1/2,-\sqrt3/2,0)
       \quad\text{respectively}.
```

In this list the index $`i`$ refers to a pair. With $`d_i=r/|q_l-q_m|=(1+\beta_i\cdot n)^{-1/2}`$ for the corresponding pair $`lm`$, the positive potential is $`V/r`$, $`V=\sum_i d_i/6`$. The base kinetic energy of the zero-spin reduction is $`\dot r^2/2+r^2|\dot n|^2/8`$, by orthogonal projection off the rotation direction. In time $`dt=r^{3/2}d\tau`$, primes denoting $`\tau`$ derivatives, set $`w=n'`$, $`v=r'/r`$. The reduced equations are

```math
 \begin{split}
 r'&=rv,\qquad n'=w,\qquad
 g=-\tfrac13\sum_i d_i^3\beta_i,\\ w'&=g-(n\cdot g+|w|^2)n-vw/2,\qquad
 v'=|w|^2/8+hr,\qquad
 d_i'=-d_i^3\beta_i\cdot w/2,\\ v^2+|w|^2/4&=2V+2hr,\qquad |n|^2=1,\quad n\cdot w=0 .
 \end{split}                                                     \tag{BA1}
```

For example the tangential acceleration on the sphere has forcing $`4\nabla_{\!S}V`$ and damping $`-vw/2`$. The normal term enforces the unit sphere. The equations extend smoothly to the invariant face $`r=0`$ away from binary shapes. On the fixed-energy space the interior dimension is five and the face dimension four. A solution on this face describes a limit of scaled states. No Newtonian continuation rule at a triple collision is used.

On the face, write $`R_s,Q_s`$ for the equilibria $`n=sp`$, $`s=\pm1`$, $`w=0`$ with $`v=-1,+1`$, respectively. Write $`A_i,B_i`$ for the two equilibria at the Euler order with **middle label** $`i`$, positive and negative radial speed respectively. Here $`n`$ is the $`\beta`$ of the outer pair. Put $`U=5/(6\sqrt2)`$, the value of $`V`$ there. The speeds are $`\pm\sqrt{2U}`$. The interior radial homotheties run from $`Q_s`$ to $`R_s`$ and from $`A_i`$ to $`B_i`$.

At an equilateral equilibrium the shape equation in a tangent direction is $`\eta''+v\eta'/2=3\eta/4`$. There are two stable and two unstable angular directions, and the radial direction is stable at $`R_s`$ and unstable at $`Q_s`$. At $`A_i`$ the longitudinal equation along the equator has positive stiffness on the right, $`29\sqrt2/12`$, and the normal equation has negative stiffness $`-7\sqrt2/12`$. These follow by differentiating (BA1) at $`(1,0,0)`$ and applying permutations. On the face $`A_i`$ has one unstable direction and three stable ones, two forming a focus. Reversing time and negating the velocities interchanges $`A_i,B_i`$ and $`R_s,Q_s`$.

We need the following two types of **transverse** orbit on the face. Transverse means that the unstable manifold of the initial rest point and the stable manifold of the final one span the tangent space at their common points. Their dimensions are two and three, with one common flow direction.

* From $`Q_s`$ to $`A_j`$ there is an isosceles orbit with only label $`j`$.
* For any permutation $`(i,j,k)`$ of the three labels there is an orbit from $`R_s`$ to $`A_j`$ whose list starts $`i\,j\,k\,i`$ and thereafter uses only $`j`$.

Both avoid all binary shapes. The sign of the starting radial speed differs in these two assertions. Time reversal also gives the corresponding orbits starting at $`B_j`$. For the classical same-sign connections and the spiral geometry near the Euler homothety see [Moeckel, Propositions 2 and 3](https://www-users.cse.umn.edu/~rmoeckel/research/SymDyn5.pdf#page=17) and [Moeckel and Montgomery, Section 2](https://arxiv.org/pdf/1412.2263#page=9).

### The isosceles connection

For $`j=3`$, take $`n=(\cos2\theta,0,\sin2\theta)`$. Leave $`Q_+`$ towards smaller $`\theta`$ from $`\pi/4`$. On this unstable branch $`v>1`$, since $`v'=|w|^2/8`$ on the face. It cannot pass either equilateral point. It remains in $`|\theta|<\pi/4`$ and converges to $`A_3`$. Indeed the state is bounded there, and an invariant limit set of constant $`v`$ must consist of equilibria by (BA1). The only possible one is $`A_3`$, as also follows by differentiating $`V`$ along the meridian. All contacts have label 3.

For the transverse variation $`b=\delta n_2`$ put $`x=\cos2\theta`$. Reflection decouples this variation. Its equation is

```math
 b''+vb'/2=J b,\qquad
 J=4(V_{22}-xV_x-2V+v^2),
\quad
 V=\frac{(1+x)^{-1/2}+2\sqrt2(2-x)^{-1/2}}{6},
 \quad V_{22}=\frac{3\sqrt2}{4}(2-x)^{-5/2}.
```

Here $`V_{22}`$ is the second ambient derivative, using $`1+\beta_i\cdot n`$ as in (BA1). The check below gives $`J>0.74`$ by taking $`v^2\ge1`$ on 128 equal interval cells of $`[0,1]`$. The second unstable direction at $`Q_+`$ gives a variation with $`b,b'>0`$ sufficiently far back, after choosing its sign. The equation preserves those signs. This variation cannot tend to zero. It lies outside the tangent of the stable manifold of $`A_3`$, proving transversality.

### The connection with four initial letters

We specify the computer-assisted part in detail below. For now take the following conclusion. From $`R_+`$ an ordinary face orbit runs to $`A_2`$ with list $`3213`$ followed by 2's, with a transverse intersection. Its normalized gaps all exceed $`0.022`$. Rotation of axes, permutation of bodies and reflection give the full second assertion. A permutation can reverse the pole, so use the physical reflection independently to obtain either initial hemisphere.

As a separate consequence, the second orbit lifts to a genuine two-sided, zero-energy, zero-spin parabolic motion. Solve $`r'=rv`$ from any positive size. The face equations are exactly the zero-energy shape and speed equations also at positive size. As $`\tau`$ runs to either infinite end, $`r`$ grows exponentially and the physical clock is unbounded. Speeds tend to zero by energy and the uniform normalized gap bound. This solution comes from infinity with equilateral limiting shape and goes to infinity with Euler limiting shape. The oscillations in the approach to the Euler shape give infinitely many ordinary syzygies.

## Two ways to match near a radial Euler orbit

Here we give the analytic part of the construction. All sections below are in the reduced, fixed-energy space. A *disk* means a two-dimensional smooth disk in a four-dimensional section. A transverse intersection of such a disk with the stable manifold of $`R_s`$ is understood on the section. The point of intersection has a forward path converging to $`R_s`$. Take this path to be ordinary until the terminal collision.

**Passage lemma.** Start with such a disk, and choose a transverse $`R_s\to A_j`$ face orbit as above.

1. Choose a transverse $`Q_t\to A_j`$ face orbit of the first type, $`t=\pm1`$. There are transverse intersections on the original disk with the stable manifold of $`R_t`$ arbitrarily close to the original point. The new syzygies, beyond those of the original approach, consist of the four-letter prefix of $`R_s\to A_j`$ and a string of $`j`$'s. The string length has the parity specified by the two hemispheres.
2. Alternatively, specify a second disk in **reversed** time, crossing the stable manifold of $`R_t`$ in that time convention. Choose a transverse $`R_t\to A_j`$ face orbit of the second type on this side. There are ordinary connecting orbits from the first disk to the second in physical forward time. The points at both ends tend to the chosen crossings on their respective disks. Between the two prefixes of approach, with the second read backwards, the added list consists of the first face prefix, a string of $`j`$'s, and the reverse of the second face prefix.

The choices can be made smoothly for disks in a sufficiently small compact parameter family, and the convergences of the selected points hold in $`C^1`$ in the parameters. We require transverse crossings throughout the family, with the ordinary histories fixed up to small changes. We count syzygies only on ordinary trajectories. To use prefixes with a prescribed length it suffices to cut off a face orbit after its initial four letters and in a neighborhood in which all further contacts are of the indicated Euler type.

We give the proof in three steps. The distinction between the two parts is on the second side of the Euler match. In part 1 the second side comes directly from a stable manifold. In part 2 it reaches the Euler region by the same long passage as the first side, run in reverse. The logarithms of the two small sizes can be chosen independently before matching.

### Entering the Euler region

On an end near an equilibrium, solve the energy equation for the indicated sign of $`v`$ and use the increase of $`\log r`$ or $`-\log r`$ as the independent variable $`u`$. It is regular since $`|v|`$ stays bounded below. For an interval of length $`l`$ near an incoming point use $`r=r_*e^{-u}`$ and near an outgoing one $`r=r_*e^{u-l}`$. Split the angular perturbations $`W=(x,y)`$ according to the unstable and stable subspaces of the angular linearization in the direction of this passage. The equations have the form

```math
 x_u=C_+x+f(r,W),\qquad y_u=C_-y+g_1(r,W),
 \qquad y(0)=H_l(x(0)),\quad x(l)=X .                     \tag{BA2}
```

The spectra of $`C_+`$ and $`C_-`$ lie strictly in the right and left half-planes. The nonlinear terms vanish at $`W=0`$ and have small angular derivatives in small neighborhoods. The graphs $`H_l`$ have bounded derivatives and small values, converge in $`C^1`$, and have $`\partial_l H_l\to0`$. The graph may have additional parameters, included in the $`C^1`$ convergence.

We recall estimates for this elementary boundary problem to make the uniformity precise. Write the $`x`$ equation as an integral from $`l`$ backwards, the $`y`$ equation from zero forwards. Choose $`0<c<1/2`$ so the two propagators are bounded by $`K e^{-2c|u-t|}`$ on the respective integration ranges. In the sup norm give $`x`$ a sufficiently large constant weight that the term $`e^{C_- u}H_l(x(0))`$ has small Lipschitz constant, then shrink the neighborhoods to make the two integral terms small. The same choices, with adjusted constants, work after dividing by $`e^{-cu}+e^{-c(l-u)}`$, by convolution with the exponential kernels. One may cut off the nonlinearities outside the small neighborhoods, preserving the small derivative bounds, and extend the boundary graphs with uniformly bounded derivative. For small boundary values the resulting contraction solution stays inside. Differentiating the integral equations gives the same linear contraction for the unknown derivatives. Derivatives of the moving upper end contribute terms bounded by $`C e^{-2c(l-u)}`$, and $`\partial_l r`$ is zero or $`-r_*e^{u-l}`$. Thus

```math
       |W|+|W_X|+|W_l|+|W_{\rm par}|
                 \le C(e^{-cu}+e^{-c(l-u)}).                      \tag{BA3}
```

Here $`W_l`$ is taken at fixed $`u`$. At either end, on bounded intervals with distance to that end fixed, the solutions converge with their derivatives in $`X`$ and the extra parameters. The derivative in $`l`$ at fixed end distance tends to zero. Indeed on these intervals the integral equations converge to the corresponding half-line problems with the opposite end sent to infinity. Bounded solutions of the limiting problems are unique by the same contraction. One can pass to a subsequential limit by equicontinuity on each fixed interval, with the integral tails bounded by the exponential kernels. The differentiated problems have the same uniqueness. For the right end first change variables to $`l-u`$. In each limiting problem the derivative in $`l`$ at fixed end distance solves the homogeneous linearized problem with zero boundary data, giving the last assertion. The left limit is on the local stable manifold and the right limit on the local unstable manifold, with the appropriate limiting radial dependence.

For use with a transverse disk, straighten the stable graph at the incoming equilibrium by subtracting it in $`x`$. This is tangent to the identity at the rest point and preserves the radial axis. Along $`x=0`$ the $`x`$ variational equation is expanding and independent of the $`y`$ variation. Hence one can take the section $`r=r_*`$ sufficiently far into the approach so that the transported disk is a graph over the unstable coordinates with bounded slope. More explicitly, the $`x`$ projection of the tangent on the crossing is invertible by transversality. In the triangular equations the inverse $`x`$ propagator decays exponentially, as does the forward $`y`$ propagator. The off-diagonal term driving $`y`$ from $`x`$ tends to zero. Variation of constants therefore makes the slope tend to zero. Shrink the disks about their crossings as needed. The same argument on the face gives a bounded slope for a curve transverse to the Euler stable manifold, on a late small entry section. One can take the section to be a level of a stable coordinate with nonzero flow derivative. In straightened coordinates the flow at the crossing has zero unstable component. For a sequence of late sections use the direction of the stable flow there as section normal, so that projection along the flow on the stable coordinates stays bounded.

Apply (BA2) first at $`R_s`$. At a small exit on the chosen face orbit fix one component of the final unstable coordinates transverse to the flow, leaving the other component free. The length $`l_R`$ and that free component parametrize a surface with exit size $`r_*e^{-l_R}`$. The exit curves tend in $`C^1`$ to the corresponding curve of the face unstable manifold, independently of the initial disk. The initial point tends to the original disk crossing. Transport to a small entry section near $`A_j`$ along a compact ordinary part of the specified connection. The size is multiplied by a smooth positive factor, by $`r'=rv`$. On the entry section the limiting curve is transverse to the stable manifold of $`A_j`$ on the face. Consequently the surface may be parametrized by $`l`$, the remaining logarithmic growth of size to a fixed $`r_*`$ near $`A_j`$, and by the one unstable angular coordinate $`x`$ at entry. Indeed $`l=l_R+O(1)`$ with derivative in $`l_R`$ tending to one, the derivative of $`x`$ in $`l_R`$ tends to zero, and its derivative in the free exit coordinate has a nonzero limit. The inverse function theorem gives graphs $`H_l`$ as in (BA2), including their parameter dependence. At $`A_j`$ the unstable coordinate can be straightened against the face stable graph when making this change. All finite transports used here are local diffeomorphisms between transverse sections.

For the second side of part 2 make exactly this construction in reversed time with $`B_j`$ in the role of $`A_j`$. For part 1 use the positive-size side of $`W^s(R_t)`$ near the reverse of the $`Q_t\to A_j`$ connection, that is, along $`B_j\to R_t`$. This manifold intersects the face transversely, since it contains a radial tangent at $`R_t`$ and the face is invariant. Transport backwards to an entry near $`B_j`$ in reversed time. The limiting section curve is transverse to its reversed stable manifold by the isosceles calculation. Smoothness in the small size supplies the graphs without an initial long passage. Write $`m`$ for the logarithmic growth on this second side. In all cases, after choosing small fixed sections, the limiting entry is a noncollinear orbit in the sense that it is not identically collinear. A state with both area and area derivative zero would remain collinear by uniqueness.

### The two spirals

Apply (BA2) to each of the resulting Euler passages, with one free exiting longitudinal coordinate on each. The invariant collinear subset has two normal coordinates. Put

```math
 \gamma=\sqrt{2U}/4,\quad
 \omega^2=7\sqrt2/12-\gamma^2,\quad
 \nu=\omega/\sqrt{2U},\qquad
 b_*=\big(\alpha,(\alpha'+v\alpha/4)/\omega\big),
 \quad \alpha=n_3/2 .
```

Use the **forward** prime and $`v`$ on both sides. In the logarithmic growth variable the equations for $`b_*`$ along a passage are linear homogeneous with coefficients evaluated along the solution. Indeed (BA1) gives
$`\alpha''+v\alpha'/2+(n\cdot g+|w|^2)\alpha=0`$.
Writing $`J_0`$ for positive quarter turn, the equations in the two directions are

```math
      (b_*)_u=(C_\pm+E(u))b_*,\qquad
      C_\pm=-\mathrm{Id}/4\mp\nu J_0 .                          \tag{BA4}
```

The plus subscript denotes the outgoing $`A_j`$ passage, the minus the reversed $`B_j`$ passage. The smooth perturbation and its first derivatives in the exit coordinate, length and parameters are bounded by $`C(e^{-cu}+e^{-c(l-u)})`$ by (BA3), with $`m`$ in place of $`l`$ on the second side.

Writing $`\mathcal R`$ for ordinary rotation, the first exit therefore has

```math
 b_* = e^{-l/4}\left(M_+(X)\mathcal R(-\nu l)u_+ + o(1)\right).   \tag{BA5}
```

The other side has $`m,M_-,+\nu m,u_-`$ respectively. The $`u_\pm`$ are nonzero vectors and $`M_\pm`$ are invertible. The small errors include first derivatives. To see this on the first half, remove $`e^{C_\pm u}`$ on the left in the fundamental matrix. Its conjugation of $`E`$ has the same norm as $`E`$, since the scalar factors cancel. The conjugated equations on $`[0,l/2]`$ have integrable coefficient bounds $`C'e^{-cu}`$, including for their derivatives. Their fundamental matrices and inverses converge by the end limits and Gronwall's inequality. Applied to the nonzero incoming normal vector this supplies $`u_\pm`$, independent of $`X`$. On the second half use the distance from the right end and solve backwards, then invert, obtaining the exit matrix. Derivatives of the moving midpoint after removal of free transport tend to zero by exponential decay. This proves (BA5) also in the additional parameters. If different disks are used, the limiting face entries are unchanged on the chosen branches.

Continue each side to the section $`v=0`$ near the maximum of the Euler radial homothety. It has $`v'=hr<0`$ there. The limiting curves in the collinear variables, as functions of the exiting longitudinal coordinates, meet transversely at the homothety. In fact a common longitudinal variation would be bounded at the two ends and would satisfy

```math
            (r^2\dot\eta)^{\displaystyle\cdot}
                         = V_{\rm line}''\,\eta/r,\qquad
                   V_{\rm line}''=29\sqrt2/12>0
```

in the unit-speed angle on the collinear subset. The boundary term $`r^2\eta\dot\eta`$ vanishes by boundedness of the angular variables and their scaled velocities. Multiplication by $`\eta`$ and integration give $`\eta=0`$. The radial flow direction has been removed by the section. Thus two longitudinal equations solve uniquely for the two exiting longitudinal coordinates for sufficiently large $`l,m`$. The solutions tend to zero with first derivatives by (BA3) and the implicit function theorem. Finite transports preserve the collinear subset, act on its normal bundle by invertible linear maps, and have uniformly small higher order errors after the scaling in (BA5). We can absorb them into $`M_\pm`$, now evaluated at the radial limit. The two remaining equations equate the normal vectors (BA5), up to their stated errors.

### Transversality after the long passages

It is useful to check quantitatively that the two spirals do not just touch. The radial orbit, with time origin at the maximum, has

```math
 r=\frac{U}{|h|}\mathop{\mathrm{sech}}\nolimits^2(2\gamma\tau),\qquad
 v=-4\gamma\tanh(2\gamma\tau).
```

The linear normal equation for $`f=r^{1/4}\alpha`$ becomes

```math
 f''+q^2 f=0,\qquad
 q^2=\omega^2+3\gamma^2\mathop{\mathrm{sech}}\nolimits^2(2\gamma\tau).          \tag{BA6}
```

The logarithmic norm change of $`(\sqrt q f,f'/\sqrt q)`$ in absolute derivative is bounded by $`|q'|/(2q)`$, whose integral is $`\log(q(0)/\omega)`$. This bounds both expansion and inverse expansion. In particular, for $`H=M_+^{-1}M_-`$,

```math
          \det H>0,\qquad \mathop{\mathrm{cond}}\nolimits_2 H
                        \le 1+3\gamma^2/\omega^2 .                 \tag{BA7}
```

For the identification, $`r^{1/4}b_*=(f,f'/\omega)`$. Truncate each limiting exit factor in (BA5) at a fixed large log distance from the exit. It is the radial normal transport from that cut to the common section, up to a rotation and scalar from free transport. The composition cancels the shared choice of normal coordinates. The hitting-time derivative contributes zero on the radial reference, where the normal vector is identically zero. Letting the cuts recede gives the transfer in (BA6) or its inverse up to those rotations and scalars. At each far end $`q\to\omega`$ so the norm conversions tend to scalar ones. Orientation is preserved in the common forward normal coordinates. This yields (BA7).

Remove the small errors for a moment and multiply the normal equations by $`M_+^{-1}`$. Equality of lengths is equivalent to

```math
          l=m+4\log\frac{|u_+|}{|H\mathcal R(\nu m)u_-|}.
```

For singular-value ratio $`d`$ the absolute angular derivative of $`\log|H\mathcal R(\phi)u_-|`$ is at most $`(d-1/d)/2`$, by diagonalizing $`H^t H`$. By (BA7) the correction has derivative in $`m`$ bounded in absolute value by $`3\gamma/\omega<1`$, since $`\omega^2/\gamma^2=51/5`$. Thus $`l`$ is strictly increasing with $`m`$. The argument of $`\mathcal R(-\nu l)u_+`$ decreases and the argument of $`H\mathcal R(\nu m)u_-`$ increases with positive derivative. Their lifted difference is unbounded below. There is a transverse match, repeated by adding $`2\pi/\nu`$ to both lengths. The radial equation has nonzero derivative in $`l`$, and the angular match has nonzero derivative along the radial solution.

Translate a fixed small neighborhood of one such match by these common increments and remove the common positive decaying factor from the two equations. The full equations converge in $`C^1`$ to the transverse leading system there. The implicit function theorem supplies genuine solutions on every sufficiently late translate. All length differences stay bounded. Over a small compact family of initial disks the same branch exists, with uniformly bounded parameter derivatives, by the uniform estimates. Together with the longitudinal solve this gives transverse section intersections and $`C^1`$ convergence of the selected end points to the given disk crossings. In part 1, inverting the section maps gives transversality to $`W^s(R_t)`$ on the original disk.

All chosen arcs stay at positive size. The compact parts of the face orbits avoid binaries. In sufficiently small rest neighborhoods only the indicated Euler label, or no label at a pole, can occur. At zero spin every contact on an orbit not identically collinear is transverse by the homogeneous equation for $`\alpha`$ and uniqueness. The contacts on fixed compact parts persist. The sign of the terminal hemisphere fixes the remaining parity. These observations prove the passage lemma. $`\square`$

## Assembling a block for a single letter

Choose the two sections $`v=0`$ in small ordinary neighborhoods of the maxima of the equilateral homotheties $`Q_s\to R_s`$. At each such maximum $`W^u(Q_s)`$ and $`W^s(R_s)`$ intersect transversely on the section. The proof is the same positive integral as for the longitudinal variation, now with a two-component variation and the positive definite Hessian of $`V`$ at the equilateral shape. In the unit-sphere variables the linearized equation is $`(r^2\dot\eta)^{\displaystyle\cdot}=(3/4)\eta/r`$. Choose local coordinates $`(a,b)\in\mathbb R^2\times\mathbb R^2`$ such that

```math
                   W^s(R_s): b=0,\qquad W^u(Q_s): a=0 .
```

For a prescribed $`a`$ the first disk is the slice with that coordinate fixed. A final disk with $`b'`$ prescribed in the target section is transverse to $`W^u(Q_t)`$, hence is a disk of the required kind after time reversal. We take both prescribed coordinates in fixed small closed balls, using slightly larger open balls for the smooth constructions. The initial and final radial approaches on the two limiting disks stay in the respective hemispheres, by shrinking the balls and using the local stable graphs.

Let $`i,j,k`$ be distinct and prescribe the reduced letter $`j`$, starting in hemisphere $`s`$. Put $`P=i\,j\,k\,i`$. Its reverse $`P^{-1}=i\,k\,j\,i`$ is itself one of our prefixes, with Euler label $`k`$. Use the passage lemma as follows.

1. On the first disk use part 1 with $`P^{-1}`$ and return to the same incoming pole $`R_s`$. This supplies a transverse disk crossing whose approach has list $`P^{-1}k^{2d}`$.
2. On this same disk, near the new crossing, use part 1 with $`P`$ and end at the opposite incoming pole $`R_{-s}`$. The list now has the additional part $`Pj^{2e+1}`$. The initial point can still be made arbitrarily close to $`(a,0)`$.
3. Use part 2 with the resulting crossing and the reversed final disk in hemisphere $`-s`$. Choose the **same** face prefix $`D`$ on both sides, with Euler label $`l`$. The additional list is $`Dl^{2f}D^{-1}`$. The final point can be made arbitrarily close to $`(0,b')`$.

Here $`d,e,f`$ are nonnegative integers, which need not be specified in advance. A finite stage is chosen and held fixed before applying the next stage. In particular the second stage begins on a disk with a genuine transverse crossing, and in the final stage the two incident small radii are independently adjustable. We never need an orbit to depart from an actual collision.

The net list is

```math
           P^{-1}k^{2d}\ Pj^{2e+1}\ Dl^{2f}D^{-1}
                   \quad\longrightarrow\quad j.                   \tag{BA8}
```

The reduction deletes adjacent identical letters. To make a block representing the empty list use step 3 alone with the initial and final disks in the same hemisphere. In particular the trivial class also has an ordinary representative at zero momentum.

For each of these finitely many choices we have a smooth ordinary passage with endpoint equations

```math
                b=F_{s,j}(a,b'),\qquad a'=G_{s,j}(a,b') .         \tag{BA9}
```

Both maps can be made as small as desired in $`C^1`$. For precision concerning uniform domains, start with closed parameter balls on which the first homothetic crossings are transverse. On this compact family the limiting entry, exit and normal matching data in the passage lemma are common, since the face orbits are fixed. The first stage gives smooth transverse intersections over the entire balls on a sufficiently late common translate. Fix this translate. The new family of crossings is compact and transverse, so its neighborhoods in the **disk variables** may be taken uniformly small. The parameters still range over the original balls. Apply the same argument at stages 2 and 3. The $`C^1`$ errors of the actual starting point relative to the preceding crossing, pulled back to the initial disks, can be made successively smaller than any prescribed allowances. Smooth transports through each earlier fixed stage have bounded derivatives on the selected compact sets. The analogous statement on the final disks follows from the two-sided match. This proves the assertion on the same prescribed balls. Transversality at the final match also means that fixing $`a`$ and varying $`b`$ gives an invertible derivative of the resulting $`b'`$ in $`b`$.

There is no other visit to the two selected section neighborhoods in the middle of a block, with the neighborhoods small and the passages sufficiently late. Here is one way to choose them. Exclude all radii smaller than half the equilateral maximum from the neighborhoods. At the equilateral ends use short transverse flow boxes and then follow the reference approaches to a small radius. These portions do not return, by radial monotonicity and compactness. The compact face passages occur at radii tending to zero. At an Euler excursion the portions above a fixed small size converge to the radial Euler trajectory over that size range, whose shape is separated from the two poles. The remaining pieces lie at small size. The same separation continues to hold when a subsequent stage follows any earlier fixed stage to a sufficiently late cut. These tests give first returns between the chosen neighborhoods, with endpoints in their interiors when small inner parameter balls are used.

### Periodic and infinite records

Choose the maps to take values in less than half the parameter radius with derivative norm less than $`1/3`$ from the product maximum norm to each output. For a cyclic list of even length take alternating hemispheres. At each site prescribe $`a_i`$ and $`b_{i+1}`$ as the two inputs of (BA9) and set the two outputs equal to $`b_i`$ and $`a_{i+1}`$. This simultaneous assignment on the product of balls is a contraction in the maximum norm, independently of the length. Its fixed point joins the passages with equal reduced positions and velocities. The same argument works for one empty block without changing hemisphere. Restoring rotations gives a single return rotation of positions and velocities. This proves the class assertion at equal masses and zero momentum.

For a two-sided list the same contraction on bounded sequences gives a trajectory. The finitely many selected compact families of ordinary passages have a common positive lower and finite upper duration bound and stay uniformly away from all collisions. Thus every two-sided list gives a complete solution in the same compact region. Its section state varies continuously with the list. Indeed $`n`$ iterates at a site use only letters and signs out to distance $`n`$, and the error goes to zero uniformly. Conversely the section state determines the successive first returns in both directions. Each intervening reduced word recovers its block, including the empty block. This is a conjugacy with the shift with the indicated hemisphere rule.

These section returns are uniformly hyperbolic on the coded set. To see this, linearize the simultaneous assignment. Its derivative has norm at most $`1/3`$ on bounded sequences. The inverse of identity minus this derivative has an exponentially decaying response to an input at one site by the Neumann series, since each factor moves support by at most one site. By the invertibility in the last paragraph concerning (BA9), the linearized matching equations are equivalent by bounded pointwise row operations and adjacent reindexing to

```math
                         Z_{i+1}-A_i Z_i=f_i ,
```

where $`A_i`$ is the derivative of the return. In detail one solves the first equation of (BA9) for the variation of $`b'`$ and substitutes in the second. The needed inverses are uniformly bounded on the compact passage families. For an impulse $`f_{i-1}=u`$, the bounded response gives $`Z_i`$ decaying exponentially under forward propagation and $`Z_i-u`$ decaying exponentially under backward propagation. Their difference splits $`u`$ into stable and unstable components. An intersection would give a nonzero bounded homogeneous solution. The projections vary continuously by uniform convergence of the series, and the spaces are invariant by the characterization as bounded forward and backward vectors.

Finally, all these passages are between ordinary reduced sections. For nearby masses and angular momentum the reduced equations in their neighborhoods are smooth in the parameters, by ordinary reduction or direct choice of local rotation slices. At fixed negative energy the section coordinates continue smoothly since the radial equation for energy at the chosen maxima has nonzero radius derivative. Transversality to the terminal slices, compactness, and the implicit function theorem continue the finite family (BA9), including on smaller common closed parameter balls with the strict contraction and image bounds. The ordered crossings persist. Thus one neighborhood works for **all** lists including the empty one. Newtonian scaling, or the choice of units of mass, length and time, allows arbitrary $`G>0`$, common mass and negative energy. This proves Theorem BA subject to the face verification below.

### Separation from a vanishing reduced speed

There is a further uniform conclusion for the **nontrivial** classes. Use the compact subset of two-sided lists with letters from $`1,2,3`$ and no identical neighbors. It contains a periodic address for every nontrivial class. At zero momentum none of these trajectories has a brake point, a point where all centered velocities vanish. Otherwise by time reversal the orbit would retrace its path. Its visits to the two section neighborhoods would be paired by time reflection. Choose far separated paired visits around the brake time. Their intervening path has trivial reduced word by retracing, whereas it consists of a nonempty list of blocks with no cancellation between their reduced letters. This is impossible. The sections can be taken invariant under velocity reversal at zero spin, for instance by intersecting sufficiently small symmetric neighborhoods of the radial maxima with $`v=0`$. All coded returns lie in smaller such neighborhoods by the image bounds.

By compactness of this family including all times along its blocks, its centered kinetic energy therefore has a strictly positive lower bound. The reduced kinetic energy $`K-j^2/(2r^2)`$ has the same property for all sufficiently small angular momenta $`j`$ and mass perturbations by continuous dependence, including uniform convergence of the contractions. This supplies a common separation from the Hill boundary as well as from collisions. The proof does not quantify its size. In particular it gives no practical lower bound on the closest approach in these near-collision constructions.

## Verifying the incoming equilateral connection

The [verifier](../../checks/research/verify_zero_spin.py) and the [section and tail calculations](../../checks/src/zero_spin.py) use rational arithmetic and outward-rounded dyadic intervals. The executable for coefficient and residual checks uses GMP integers. The chosen shooting parameter can come from any source. Its approximation by Newton iteration does not enter the logical test. The following are the exact data and inequalities of the certificate.

### The incoming analytic surface

At $`R_+`$ the growing rate in $`\tau`$ is $`k=(1+\sqrt{13})/4`$. Use amplitudes $`(a_1,a_2)`$ on its unstable manifold in the face. Their evolution is $`a'=ka`$. Write the state $`P`$ in variables $`(n,w,v,d_1,d_2,d_3)`$, suppressing unused zero coordinates of the software. Normalize $`P(0)`$ to the rest point and the differential to

```math
    \delta n=(a_1,a_2,0),\quad
    \delta w=k\delta n,\quad\delta v=0,\qquad
    \delta d_i=-\beta_i\cdot\delta n/2 .
```

Writing $`f`$ for the polynomial field (BA1) at $`r=0`$, solve $`DP(a)ka=f(P(a))`$. For a monomial of degree $`q\ge2`$ the linear solve is with $`qk\,\mathrm{Id}-Df(P(0))`$ against the coefficient obtained from lower terms. The code uses interval elimination with pivots excluding zero. The parametrization lies on the physical constraints. One way to see this is to use the analytic unstable manifold theorem in the four-dimensional face first. In its tangent projection coordinates the field is $`kx+O(|x|^2)`$. The limit of $`e^{-ku}x(u)`$ as $`u\to-\infty`$ is analytic, tangent to the identity and conjugates the field to its linear part. Indeed on a small complex neighborhood the backward solution decays at least as $`C e^{(k-\epsilon)u}`$ with $`2\epsilon<k`$, by the integral equation. Thus the integral of the quadratic remainder defining the limit converges normally. The physical graph in these amplitudes obeys the same coefficient equations. Uniqueness also follows directly in the redundant field. Its other linear modes have rates at most $`k`$ in real part, as is seen by separating the errors $`\delta d_i+\beta_i\cdot\delta n/2`$ (constant), the $`v`$ component and the vertical $`n,w`$ pair. Hence there is no resonance at degrees $`q\ge2`$.

Let $`P_N`$ be the polynomial through order $`N`$. On the complex polydisk of radius $`\rho=1/32`$, bound $`|f(P_N)|_\infty`$ by $`B`$ using the absolute coefficient sums of $`P_N-P(0)`$ and polynomial operations. On the ball of radius $`1/1000`$ about $`P(0)`$ bound $`\|Df\|_\infty`$ by $`L`$ using the product rule. On $`|a|_\infty\le e=2^{-15}`$ the error of $`P_N`$ is bounded by

```math
               \Delta=\frac{B(e/\rho)^{N+1}}
                         {(1-e/\rho)((N+1)k-L)} .                 \tag{BA10}
```

Indeed all residual terms below degree $`N+1`$ vanish, and the remaining coefficients are bounded by Cauchy on each radial complex line. Along $`a e^{ku}`$ for $`u\le0`$ integrate the error equation from $`-\infty`$ in the norm weighted by $`e^{-(N+1)ku}`$. Its Lipschitz factor is $`L/((N+1)k)<1`$. The variation of $`P_N`$ plus $`\Delta`$ is below $`1/1000`$, as checked in the code. This also continues the graph to the indicated domain. The entire approach up to this cut has $`n_3>0`$.

Use

```math
 \begin{split}
    c&=75214266688974325681907887150181815223743184681/2^{160},\\ a_1&=e,\qquad a_2=e(c+5\cdot10^{-25}\xi),\qquad |\xi|\le1 .
 \end{split}
```

The parameter $`\xi`$ is complex for the error estimate. Retain an affine function of $`\xi`$ at the cut. In the factor $`(c+\delta\xi)^b`$, $`\delta=5\cdot10^{-25}`$, the discarded terms have sum at most $`b(b-1)\delta^2/2`$ since $`|c|+\delta<1`$. Include (BA10) and all outward rounding in the initial error.

### Finite transport

Integrate (BA1) from this cut through $`\tau=44`$. The successive right endpoints in thousandths of a time unit, and the reciprocal step caps, are

```math
\begin{array}{r|rrrrrrrr}
1000\,\tau&8200&10600&11000&11200&11270&11300&11307&11324\\ 1/\text{cap}&5&25&40&90&230&650&1500&3100\\[2pt]
1000\,\tau&11333&11357&11440&11630&12000&13700&17000&44000\\ 1/\text{cap}&1500&650&250&100&45&28&13&9 .
\end{array}
```

Take the smallest number of equal steps satisfying the cap on each part. The second mesh multiplies each cap by $`2/3`$. Here $`n`$ is the predictor degree and $`m`$ the degree for the linear transport.

| Fractional bits | $`N`$ | $`n`$ | $`m`$ | Cells | $`1/\max d_i`$ above | Minimum $`\vert w_3\vert `$ at contacts above |
|---:|---:|---:|---:|---:|---:|---:|
| 288 | 19 | 38 | 18 | 657 | .02274 | .001 |
| 320 | 21 | 46 | 23 | 987 | .02277 | .001 |

For reproducibility, the following describes the enclosure method in [the Taylor program](../../checks/src/global_taylor.cpp), [linear transport](../../checks/src/global_variations.hpp) and [the signed input routine](../../checks/src/lineup.hpp). Work on a unit step interval with field multiplied by the step length. For a real dyadic predictor $`P_n`$ bound $`|P_n'-f(P_n)|`$ by the sum of all coefficient errors in absolute value, including the full tail of the polynomial products. The derivative here is in unit step time. Put $`p=P_m`$ for its truncation. Compute a polynomial matrix $`D`$ with $`D(0)=\mathrm{Id}`$ and enclose $`|D'-Df(p)D|`$ by the same residual procedure applied column by column to the differential equations for variations. Let $`A`$ bound $`|Df(p)|`$ entrywise throughout the step by interval differentiation. Only the predictions are approximate.

For the complex incoming variation $`y`$ about $`P_n(0)`$ write the actual path as $`P_n+D y+u`$, $`u(0)=0`$. Given $`|y|\le Y`$, test a positive vector $`H`$ bounding the whole deviation $`|Dy+u|`$. Bound the nonlinear remainder

```math
 |f(P_n+z)-f(P_n)-Df(p)z|\le N(H),\qquad |z|\le H.
```

In a product node use the two linear terms in the previous remainders with multipliers bounded at $`p`$. Add $`b_1 h_2+b_2 h_1+h_1h_2`$, where $`b_i`$ bounds the difference between the values of child $`i`$ at $`P_n`$ and $`p`$, and $`h_i`$ the full increment at that child due to $`z`$. If $`r_0,r_1`$ are the predictor and matrix residual bounds, the componentwise check is

```math
     |D|_{\rm sum}Y+e^A\big(r_0+r_1Y+N(H)\big) < H .              \tag{BA11}
```

This follows by comparison for $`u'=Df(p)u+`$ the bounded sources, to the first possible exit. In (BA11) $`|D|_{\rm sum}`$ sums absolute coefficients. The nonnegative exponential acts on the source vector by positive Taylor summation with a checked geometric tail. At order $`k`$ use ratio $`\|A\|_\infty/(k+1)<1`$ when sufficiently small. Alternatively if $`z`$ dominates the last term and $`Az/(k+1)\le z/2`$, $`z`$ itself bounds the remaining tail.

Propagate the initial affine column by the **signed** matrices $`D(1)`$, and each independent previous error by its own signed product of these matrices before taking absolute values. Add the second term of (BA11) as a new error. Products rounded to the dyadic grid cost at most one unit in the last place per output for each affine column, and a further unit times the sum of all incoming independent error radii for the matrix products, rounded up. At a change of step cap the independent errors can be merged into one box. These inequalities hold for complex increments because the centers are real and all increment bounds use absolute values. Holomorphic dependence holds on the input disk by continuation of the polynomial equations. Coefficient verification, the step bounds and the final inequalities use exact integers or fractions. The two meshes share the checking code.

Through every cell enclose each coordinate by interval Horner evaluation of the real predictor on $`[0,1]`$, enlarging the resulting interval by the guard $`H`$ in that coordinate. This supplies the displayed lower bounds for the gaps. Group consecutive cells whose $`n_3`$ enclosure contains zero. For each group check opposite signs on the bracketing cells, one strict sign of $`w_3`$ throughout the group, and a common strictly smallest $`d_i`$ there. The latter is the outer pair. Both meshes give precisely

```math
                              3\,2\,1\,3\,2\,2\,2\,2\,2\,2\,2 .
```

In particular there is no ambiguous binary exchange.

### Certifying the infinite end

Rotate the sphere about its vertical axis to put $`A_2`$ at $`(1,0,0)`$. Use

```math
  y=-\sqrt3\, n_1/2-n_2/2,\quad z=n_3,\quad p_1=y',\quad t=z',
 \quad x=\sqrt{1-y^2-z^2},\qquad x'=-(yp_1+zt)/x.
```

Check $`x,v>0`$ at the end and recover $`v`$ by the energy equation. Put

```math
 a=\sqrt{29\sqrt2/12+\gamma^2}-\gamma,\qquad b=a+2\gamma,
 \quad u=\frac{p_1+b y}{a+b},\qquad m=\frac{a y-p_1}{a+b},
 \qquad D=\frac{t+\gamma z}{\omega}.
```

The linear rates of $`u,m`$ are $`a,-b`$. The $`(z,D)`$ block is rotation at frequency $`\omega`$ and decay $`\gamma`$. Use the maximum of $`|u|,|m|,\sqrt{z^2+D^2}`$ for real points. On the coordinate cube of radius $`\eta=1/800`$ bound the row sums of the derivative of the nonlinear part of (BA1) in these coordinates by interval differentiation. The first two sums are below $`.033`$, the third is exactly zero, and the fourth is below $`.0081`$. In particular the maximum of the three nonzero bounds divided respectively by $`a,b,\gamma`$ is $`q<.05`$.

For initial stable data $`s=(m,z,D)`$ of norm at most $`\eta/2`$, solve for a bounded forward solution by integrating the stable equations forward from those data and the unstable one backwards from infinity. On the closed ball of paths of norm at most $`\eta`$ the contraction factor is at most $`q`$, since the kernels integrate in norm to $`1/b,1/\gamma,1/a`$ and the nonlinear part of the rotating block has only one nonzero row. The image stays in the ball. The fixed point tends to zero, for the same iteration preserves paths tending to zero. The unstable initial coordinate is a smooth graph $`u=H(s)`$ with Lipschitz constant at most $`q/(1-q)`$ by the two integral equations. By isosceles invariance $`H(0,z,D)=0`$. Every contact on this tail has middle body 2, and all normalized gaps there exceed $`1/2`$, by the coordinate bounds.

The following common bounds enclose the affine representations $`C+L\xi+E(\xi)`$ from both meshes at 44. The last column bounds the analytic remainder on the full unit disk.

| Coordinate | $`\vert C\vert `$ below | $`\vert L\vert `$ below | $`\vert E\vert `$ below |
|:---|---:|---:|---:|
| $`u`$ | $`5\cdot10^{-8}`$ | $`1.6\cdot10^{-5}`$ | $`3\cdot10^{-9}`$ |
| $`m`$ | $`2\cdot10^{-15}`$ | $`5\cdot10^{-13}`$ | $`3\cdot10^{-9}`$ |
| $`z`$ | $`6.2\cdot10^{-5}`$ | $`5\cdot10^{-16}`$ | $`3\cdot10^{-13}`$ |
| $`D`$ | $`.0005`$ | $`10^{-15}`$ | $`5\cdot10^{-13}`$ |

In the first row $`L<-1.52\cdot10^{-5}`$. For $`-1/2\le\xi\le1/2`$ the stable data lie in the indicated half ball. The magnitude of $`H`$ is at most $`q|m|/(1-q)`$. Thus $`u-H(s)`$ is positive at $`-1/2`$ and negative at $`1/2`$, with margins exceeding $`7.4\cdot10^{-6}`$. Its derivative is below $`-1.51\cdot10^{-5}`$, since the derivative of each error is bounded by twice its last-column bound by Cauchy's estimate. The crossing is transverse. This curve is on the unstable manifold of $`R_+`$, and the graph is the stable manifold of $`A_2`$ on the face. This verifies precisely the missing connection and completes the proof. $`\square`$

To reproduce both enclosures and regenerate the optional shooting proposal, run

    python3 checks/research/verify_zero_spin.py --refine --propose

The verifier also checks the meridional bound, two-sided derivative and sign margins, wrong-orientation and shifted-center controls, and 2,304 finite checks of the word rule. These finite word checks are sanity tests. The assertion about arbitrarily long words follows from the disk matching argument.
