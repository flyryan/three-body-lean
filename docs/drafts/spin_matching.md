# Limits of close passes with small angular momentum

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../LineupSequences.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

This argument concerns limits of nearby orbits. It does not assign a continuation to an exact triple collision.

<details>
<summary>Definitions and results used below</summary>

* [B · Action, straight paths and the first lineup](collision_minimizers.md)
* [P · Returns near collision with unequal masses](unequal_returns.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)
* [AQ · Later collapses and accumulation of velocities](negative_atlas.md)

</details>

Ordinary Newtonian dynamics puts a strong restriction on a triple collision. After magnifying the shrinking configuration to unit size, the limiting triangle is equilateral or it is a balanced straight line. This section asks whether such a restriction also determines how the bodies can come out. The approximations used below are exact Newtonian motions. Their spin tends to zero, and their minimum size is positive.

## A matching theorem

Use centered, mass-orthonormal planar coordinates $`X`$ and $`r=|X|`$. Fix $`G>0`$, the three positive masses and **any real energy** $`h`$. Isolated binary collisions on a specified arc use the analytic continuation. For an incoming collapse or outgoing ejection, its limiting frame means the actual labeled matrix $`Y_*=\lim X/r`$ in fixed physical coordinates. This limit exists from the stable charts of AM, since the remaining rotation has integrable speed. A collapse is planar, and both arcs below are taken in that plane.

**Proposed theorem AU.** Choose an incoming collapse arc and an outgoing ejection arc, both at energy $`h`$, with the **same limiting frame**. Choose ordinary outer endpoints on these arcs, with no further total collision between. Then for every sufficiently small prescribed nonzero signed angular momentum $`j`$ there are trajectories of energy exactly $`h`$ approximating their concatenation. As $`j\to0`$,

* positions converge uniformly on the joined time interval and velocities converge in the mass-weighted $`L^2`$ norm, including through the collision time,
* on compact ordinary pieces separated from total collision the convergence is smooth,
* the central passage is free of any collision. Its minimum mass radius and its direction of rotation satisfy

```math
                r_{\min}\sim\frac{j^2}{2U_*},\qquad U_*=V(Y_*).
                                                               \tag{AU1}
```

After rescaling lengths by $`j^2`$ and physical times by $`|j|^3`$ about that minimum, the passage converges on every fixed compact interval to the rotating parabolic homographic motion with spin $`\mathop{\mathrm{sgn}}\nolimits j`$. In the limit the central turn accounts for a full signed revolution.

Here $`V`$ is the potential at unit size. The clock can be based at the original initial time. For the rescaled limit take each sign separately. The approximating initial positions and velocities tend to the prescribed incoming state. For a regular incoming launch at fixed placement one can keep the **initial positions exactly fixed**. This includes every direct launch from a noncollinear triangle at $`h\ge0`$ and every direct launch with a simple duration root at negative energy. For a collinear incoming motion the corresponding regularity test is a nonzero differential of its one longitudinal matching equation on the collinear velocity circle at fixed energy. This includes the Euler homothety away from a starting rest point.

Even after the central shape, its absolute orientation, energy and center motion are fixed, there is a two-parameter family of outgoing germs at an equilateral limit and a one-parameter family at a collinear limit. **Every one** of the indicated germs can be used. The assertion for a regular launch permits varying only the starting velocities with the specified spin and energy. For an arbitrary incoming orbit, the statement permits small changes of placement too. No classification of limits with *different* limiting frames is needed here.

### How finely the incoming data must be set

There is also a quantitative version. For an equilateral limit put $`d=2`$ and take the two free velocity coordinates at fixed position, energy and $`j`$ in the regular case. At a collinear limit put $`d=1`$ and use the longitudinal velocity coordinate, using just the rigid rotational addition for the spin and adjusting for the energy. The kinetic sphere at the ordinary starting point must have positive radius for these coordinates. More generally use the transverse initial disks constructed below. On an outgoing section of small fixed radius take $`d`$ growing shape coordinates $`\xi`$ as coordinates of the desired ejection. In the approximations prescribe these coordinates exactly on the outgoing section. For $`\xi`$ in a sufficiently small compact patch the matching initial coordinate $`p_j(\xi)`$ on the constructed branch satisfies

```math
  \begin{aligned}
       |\det D_\xi p_j(\xi)| &\sim C_\pm(\xi)|j|^\nu,\qquad
                                      0 < C_\pm(\xi)<\infty,\\ \text{equilateral:}\quad
         \nu&=\sqrt{1+8\lambda_1/\kappa}+\sqrt{1+8\lambda_2/\kappa},\\ \text{Euler:}\quad
         \nu&=\sqrt{9+16\lambda/U_*}.
  \end{aligned}                                                 \tag{AU2}
```

The convergence after division by $`|j|^\nu`$ is uniform, and $`C_\pm`$ are continuous. Use the two shape eigenvalues in (AD1), and the unused Euler force eigenvalue in Theorem B. This is the volume of a particular family of launches producing a prescribed range of outcomes. It makes no assertion that all possible close passages are in that family.

For equal masses at the equilateral shape, the two horizontal eigenvalues agree. On the matching patch $`|j|^{-\sqrt{13}}D_\xi p_j`$ itself has a continuous invertible limit. At Euler the analogous single factor is $`|j|^{-\nu}`$. Starting on a homothety, use the center $`p=0`$ to mean the incoming member of the rotating homographic family, and measure $`\xi`$ from the corresponding central shape. It follows that

```math
                       p=c\,|j|^\alpha,\qquad
       \alpha=\sqrt{13}\ \text{or}\ \sqrt{9+16\lambda/U_*}       \tag{AU3}
```

with any sufficiently small fixed vector or scalar $`c`$ selects a limiting outgoing germ depending locally one-to-one on $`c`$. At equilateral in (AU3) the masses are equal. The entire initial states approach one and the same collapse, even though their limiting outgoing motions differ. A choice of signs of $`j`$ is held fixed here.

This question is related to the collision-manifold picture in [Moeckel](https://iumj.s3-us-west-2.amazonaws.com/abstracts/32020_abs.pdf) and to near-collision linear equations. For Euler we use the explicit scalar-to-vector reconstruction of [Hu and Wu, Proposition 3.1 and Section 8](https://arxiv.org/pdf/2612.03814#page=12). We verify the needed identity below. Linear growth by itself would not establish the nonlinear matching of two specified motions.

## Equations and three parts of a passage

Let the two planar Jacobi columns be complex. Write $`d t=r^{3/2}d\tau`$, $`v=\sqrt r\,\dot r`$ and $`b=j/\sqrt r`$. Use an orthonormal complex basis starting at $`Y_*`$. Locally

```math
         X/r=e^{i\alpha}\frac{Y_*+zY_\perp}{\sqrt{1+|z|^2}},
         \qquad w=dz/d\tau,\qquad D=1+|z|^2 .
```

The shape metric is $`|dz|^2/D^2`$. With primes in $`\tau`$ the equations are

```math
 \begin{split}
    r'&=rv,\qquad b'=-vb/2,\qquad
    \alpha'=b-\mathop{\mathrm{Im}}\nolimits(\bar z w)/D,\\ v'&=(b^2+|w|^2/D^2)/2+hr,\qquad
             v^2+b^2+|w|^2/D^2=2V(z)+2hr,\\ w'&=2\bar z w^2/D+D^2\nabla_z V-(v/2+2i b)w .
 \end{split} \tag{AU4}
```

The real gradient is identified with a complex vector. For instance substitute the unit vector in the kinetic energy. The angular part splits into $`|\dot z|^2/D^2`$ and $`(\dot\alpha+\mathop{\mathrm{Im}}\nolimits(\bar z\dot z)/D)^2`$. Removing the cyclic momentum gives the curvature term from $`d(\mathop{\mathrm{Im}}\nolimits(\bar z\,dz)/D)=2\,dx\wedge dy/D^2`$ for $`z=x+iy`$. Conformal acceleration gives the $`2\bar z w^2/D`$ term. This also follows by differentiating the ratio of the two complex coordinates. In particular $`z=w=0`$ is invariant at any spin.

Use a small radius $`r_-`$ on the incoming arc and $`r_+`$ on the outgoing arc. Fix a small $`c_0>0`$, and for $`j\ne0`$ set $`r_c=j^2/c_0^2`$. There are three parts between those sections.

1. From $`r_-`$ down to $`r_c`$ take $`s=\log(r_-/r)`$, of length $`l_-=\log(r_-/r_c)`$. Solve for $`v<0`$ in (AU4).
2. Between the two crossings of $`r_c`$ rescale length by $`j^2`$ and time by $`|j|^3`$. Energy becomes $`hj^2`$, spin is $`\pm1`$. At zero scaled energy the central reference passage between these crossings is a compact part of the ordinary Kepler parabola

```math
            r_{\rm scaled}=\frac{1}{U_*(1+\cos\theta)},\qquad
                            |\dot\theta|=1/r_{\rm scaled}^2 .
```

Its two section crossings are transverse. It defines an analytic map of the four shape and shape-speed coordinates between the sections for all small $`hj^2`$, keeping track also of the change of orientation and the clock.
3. On the outgoing side work **backwards** from $`r_+`$ to $`r_c`$ in the same logarithmic coordinate with length $`l_+=\log(r_+/r_c)`$, reversing the velocity and spin. To differentiate an actual forward passage later, use the inverse with its original velocity convention.

For either long, inward-directed coordinate interval we have $`hr=hr_\pm e^{-s}`$ and $`|b|=c_0 e^{(s-l_\pm)/2}`$. These are uniformly small and localized at opposite ends. The equation on the four real coordinates $`(z,w)`$ is analytic, homogeneous at zero in the sense of having no constant term, with linearization at $`k=hr=b=0`$ having blocks

```math
                z_s=w/\sqrt{2U_*},\qquad
                w_s=\mathcal H z/\sqrt{2U_*}+w/2,               \tag{AU5}
```

where $`\mathcal H`$ is the spherical Hessian at the central shape in the quotient metric. A direction of eigenvalue $`\lambda_i`$ has roots $`(1\pm\sqrt{1+8\lambda_i/U_*})/4`$.

At Lagrange the two positive roots are $`\gamma_1,\gamma_2>1/2`$ from (AD1). At Euler the longitudinal and perpendicular eigenvalues are $`U_*+2\lambda`$ and $`U_*-\lambda`$, respectively. There is one positive longitudinal root $`\gamma=(1+\sqrt{9+16\lambda/U_*})/4`$. Both transverse roots have real parts strictly between 0 and $`1/2`$ by (AM1), allowing a double root. In both geometries call the $`d`$-dimensional space of rates above $`1/2`$ the fast space. The other longitudinal or equilateral roots are negative. The positive transverse Euler roots will be called slow in this proof.

## The linear connection across the middle

On the central parabolic solution include the ends out to infinite scaled radius. The following property is needed. The $`d`$-dimensional space of variations tending to zero at the fast incoming rates, transported to the outgoing end, projects invertibly onto the $`d`$ growing outgoing modes. Equivalently, it intersects the space of variations decaying in the reversed incoming equations at that end only in zero, where the latter means the modes that decay as the scaled radius goes to infinity. We prove the property for both signs by treating positive spin and reflecting.

At an equilateral shape this is precisely the transverse parabolic calculation in (AD12)–(AD13). In horizontal coordinates there are two admissible modes at each end, both fast. A horizontal solution decaying at both ends is zero by that positive quadratic form.

Here is the check at Euler. Put $`\eta=\lambda/U_*-1>0`$, $`a=3+2\eta`$, $`b_0=-\eta`$, $`\Delta=a-b_0`$. Translate the anomaly to $`t=\theta+\pi\in(0,2\pi)`$, with the radial minimum at $`\pi`$. In the rotating frame, reversing the second shape axis to use the sign convention of Hu and Wu, the linear equation is

```math
       Y''+2JY'=\frac{\mathop{\mathrm{diag}}\nolimits(a,b_0)}{q}Y,\qquad
       q=1-\cos t,\qquad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}. \tag{AU6}
```

Indeed $`d\theta/d\tau=b`$, so the damping in (AU4) cancels under this change and $`b^2=U_*q`$. Variations in the radial variables do not force the shape equations on the homography. For any two solutions

```math
        \mathscr W(Y,Z)=Y^tZ'-(Y')^tZ+2Y^tJZ
```

is constant by substitution. This is a nondegenerate skew form on the four-dimensional state space.

Take $`u''=a u/q`$ with $`u\sim t^p`$ at zero, $`p=(1+\sqrt{1+8a})/2=2\gamma`$. The solution exists by the larger-indicial-root series at the regular singular end. It has $`u(\pi),u'(\pi)>0`$ by convexity. Use [Hu and Wu, equation (3.2)](https://arxiv.org/pdf/2612.03814#page=12) in the form

```math
 Y=\begin{pmatrix}
 \Delta^2+3\Delta+6a\cos t & 2\sin t(3\cos t+2\Delta)\\ 6a\sin t & 2q(3(\cos t+1)+\Delta)
 \end{pmatrix}\binom{u}{u'} .                                    \tag{AU7}
```

Direct differentiation, replacing $`u''`$ by $`au/q`$, gives (AU6). Its first component starts with $`(\Delta+p)(\Delta+3p+3)t^p`$, the other is $`O(t^{p+1})`$. Thus this spans the fast incoming line. The reflected solution $`\bar Y(t)=\mathop{\mathrm{diag}}\nolimits(1,-1)Y(2\pi-t)`$ spans the fast decaying line at the other end. All three decaying modes there are annihilated by pairing with $`\bar Y`$. Indeed their components and their derivatives with respect to log radius stay bounded, while the fast column is $`O((2\pi-t)^p)`$ with derivative of order $`p-1`$. The derivative conversion costs at most a factor $`C/(2\pi-t)`$. At the middle (AU7) gives

```math
 \mathscr W(Y,\bar Y)=-18\,\eta(1+\eta)(9\eta^2+17\eta+6)\,
                                    u(\pi)u'(\pi)\ne0 .           \tag{AU8}
```

This proves the needed fast projection, including the transition between real and complex transverse roots. The symbolic check (`verify_spin_matching.py`) tests both differential rows and the pairing.

## Nonlinear matching with the spin prescribed

Split (AU5) into fast variables $`x`$, negative-rate variables $`y`$ and, at Euler only, slow positive variables $`u`$. Use the inward clock on both long pieces, reversing velocity on the outgoing one. Take the sections on the exact limiting arcs sufficiently close to the rest points. At the incoming section assume a family of initial $`d`$-disks at fixed energy and spin, transported to a graph over $`x(0)`$,

```math
       y(0)=H(x(0),j),\qquad u(0)=B(x(0),j) .                   \tag{AU9}
```

The $`u`$ equation in (AU9) is needed only at Euler. In that case the family at $`j=0`$ is entirely collinear and $`B(\cdot,0)=0`$. The graph is smooth with bounded derivatives, and the given orbit meets the stable graph transversely within its collinear or full shape space, as appropriate.

Such disks are always available when both placement and velocity may be approximated. At the section itself vary the fast components and adjust the radial speed by the energy, keeping $`y`$ fixed and $`u=0`$ if present. Transport back to the starting point over the given finite elapsed time. Fixing the physical orientation on the section at its given value is allowed for this construction. The ordinary endpoints make the transport smooth through any earlier isolated binary. To use fixed initial positions instead, vary the velocity at zero spin in the fixed energy sphere, only within the collinear velocities in the Euler case. Impose $`j`$ by adding $`(j/r_{\rm initial}^2)i X_{\rm initial}`$ and multiplying the original zero-spin part by $`\sqrt{1-j^2/(2K_{\rm initial}r_{\rm initial}^2)}`$. At positive kinetic energy this is smooth. Regularity means transverse intersection with the initial stable sheet in the indicated variables. At a sufficiently late section this gives (AU9). Indeed the inclination estimate following (P9) makes the projected tangent close to the fast plane along the stable orbit, within the collinear subspace at Euler. Equivalently straighten the stable graph first and use variation of constants in the triangular variational system. Analytic flow through an earlier binary is used only between ordinary sections.

For a direct noncollinear motion, regularity at $`h\ge0`$ follows from the direct energy graph. At any energy it suffices that the duration derivative of $`E(T)`$ be nonzero. To see this take the local family of collapses with the clock attached as in Theorem AQ, allowing the energy to vary. At a direct motion, the pair of placement and duration are regular coordinates, by the fixed-time analytic graph and its inverse on this family. The local family is direct since the compact initial piece is noncollinear and the final stable chart is direct. Restriction to fixed energy is regular over placement when $`E'(T)\ne0`$. At an Euler homothety with nonzero initial radial speed, the collinear regularity test follows from the positive shape Hessian in the longitudinal coordinate. A common variation with fixed initial angle tends to zero at collision, and integrating $`(r^2\dot z)^{\displaystyle\cdot}=(U_*+2\lambda)z/r`$ against $`z`$ gives zero variation.

On the incoming long piece prescribe $`x(l_-)`$ near zero. On the reversed outgoing long piece prescribe $`y(0)=\xi`$ and all the positive-rate components at $`l_+`$ near zero. At $`j=0`$, $`y(0)`$ on the outgoing section parameterizes the required ejection, since projection of the local stable graph onto its negative-rate coordinates is invertible. We use it at nonzero $`j`$ too.

For Lagrange on both pieces, and on the reversed outgoing Euler piece, the construction of (P9) applies with these boundary data. The only changes in its integral equations are the coefficients $`hr`$ and $`b`$, small and exponentially localized at the ends. The nonlinear terms vanish at zero for all such coefficients. Thus for all large lengths the solutions exist and have exponential end bounds and $`C^1`$ convergence in the finite boundary parameters at fixed distances from the two ends. In particular, the maps of the free data at the $`r_c`$ sections converge in $`C^1`$ to disks at the corresponding ends of the zero-energy parabolic passage. The reversed outgoing disk has dimension $`4-d`$ and tangent the full space of solutions decaying in shape as scaled radius goes to infinity at that end.

### The extra slow directions at Euler

For the incoming Euler passage the slow components are prescribed at the **initial** instead of the final section. We supply the estimates. Put $`l=l_-`$ and choose

```math
       \max\mathop{\mathrm{Re}}\nolimits\mathop{\mathrm{spec}}\nolimits A_u<\beta<1/2,
```

where $`A_u`$ denotes the slow block in (AU5). Choose $`0<c<\beta`$ small compared with the fast and contracting rates. In the integral equations use weights

```math
     e^{-cs}+e^{-c(l-s)}\quad\text{for }x,y,\qquad
                      e^{-\beta(l-s)}\quad\text{for }u .        \tag{AU10}
```

Integrate $`x`$ from the right, $`y`$ and $`u`$ from the left. In the $`u`$ equation the convolution with its linear propagator is bounded in its own weighted norm since
$`\|e^{A_u t}\|\le C e^{\beta' t}`$ for some $`\beta'<\beta`$. This includes a possible Jordan block. The initial term and its derivative in $`x(0)`$ have weighted norm $`O(|j|e^{\beta l})=o(1)`$ by (AU9). The nonlinear remainder of this row vanishes when $`b=u=0`$ by collinear invariance. Thus its $`x,y`$ derivatives are $`O(|b|+|u|)`$ and its $`u`$ derivative is arbitrarily small after shrinking. Since $`|b|\le c_0e^{-(l-s)/2}`$, it maps differences in the first weight to the second with arbitrarily small constant on a sufficiently small weighted ball. The other rows have small derivatives in all dynamic variables and the second weight is bounded by the first. As in (P9), a fixed sufficiently large extra weight on $`x`$ absorbs the derivative of $`H`$ in (AU9). Then shrink the sections and take $`l`$ large. The resulting map is a strict contraction into the small weighted ball for sufficiently small free data. The initial stable coordinates can be made arbitrarily small while keeping their graph slope bounded by the inclination estimate. This proves (AU10) and, by differentiating, the same estimates for first derivatives in the free terminal coordinate.

The end convergence follows by the half-line uniqueness proof of (P9). In the right-end limit the slow component has no free data at minus infinity because of its faster-than-slow decay. Its convolution is taken from minus infinity. The $`x,y`$ variables on that half-line also obey the faster weight $`e^{-\beta(l-s)}`$ there, by solving their two integral equations with the given $`u`$ in that weight. The fast rate is above $`\beta`$, and the contracting kernel for $`y`$ is integrated forward from the vanishing end. The result agrees by uniqueness in the weaker weight. At terminal $`x=0`$ this limiting solution is the central one. Its terminal curve is tangent to the fast incoming line used in (AU7). Indeed in the parabolic anomaly the column (AU7) has this faster decay since $`t`$ is comparable to inverse square root of scaled radius. The one-dimensional linear weighted problem has a unique solution for each prescribed fast coordinate, so this nonzero solution spans its line. These estimates explain why varying an extra transverse initial velocity is unnecessary at a collinear launch.

### The intersection and physical convergence

At $`r_c`$ match the two disks by the finite central map. In the limit the central point matches for every fixed $`\xi`$. The incoming tangent is the $`d`$-dimensional fast space and the outgoing tangent has dimension $`4-d`$. By (AD13) or (AU8) their images are transverse. The finite equations and their derivatives converge uniformly on small closed parameter patches. An inverse test at the limiting zero therefore gives a unique nearby match for all sufficiently small $`|j|>0`$, smoothly depending on $`\xi`$. This is uniqueness on the selected patch of the two disks. The two sets of terminal parameters tend to zero. In particular the rescaled central arc converges smoothly to the stated parabola. Its minimum is nondegenerate, and the two log passages are monotone in size. On any larger fixed range of scaled radii the right-end convergence of the passages gives the two further pieces of the same parabola. This proves (AU1) and the compact-interval rescaled limit.

On positive physical radius ranges the left-end limits are the specified two arcs, so far in reduced coordinates. To check the physical frame integrate the last angular term of (AU4). The two end bounds and bounded reciprocal $`|v|`$ show that the shape part of the rotation has vanishing integral outside fixed end pieces as the cutoff length tends to infinity. The same is true of $`b`$ since its magnitude is $`c_0e^{(s-l)/2}`$. The positive-radius ends therefore contribute the limiting rotations of the two original arcs. The other ends, joined to the middle, give exactly one Kepler revolution, with the chosen sign. Thus the limiting physical frames agree as prescribed. The central frame in (AU1) is that for the parabola with the prescribed incoming limiting orientation at infinity.

The time spent below radius $`\delta`$ on either log passage is at most $`C\delta^{3/2}`$ by integration in $`s`$, and the middle time is $`O(|j|^3)`$. This proves the limiting clock and uniform position convergence on the central join by taking $`\delta`$ small, using that the positions there are themselves $`O(\delta)`$. Outside it use ordinary or analytically regularized continuity on the two compact pieces. The ordinary final endpoint allows a small extension to cover any time discrepancy. Finally

```math
       \int_a^b |\dot X|^2dt
          =2[D_{\rm rad}(b)-D_{\rm rad}(a)]-2h(b-a),\qquad
                        D_{\rm rad}=\langle X,\dot X\rangle .
```

It holds across isolated binaries and on the concatenation since $`D_{\rm rad}\to0`$ on both sides of the total collision. Thus the squared norms converge on the full joined interval. Uniform convergence and bounded squared norms give weak convergence of the velocities, hence strong $`L^2`$ convergence. This completes the matching assertion.

## The size of the selected set of velocities

Here we prove (AU2). Take the derivative of the full **forward** map from the incoming coordinates to the $`d`$ coordinates prescribed at the outgoing section, at a matched solution and with $`j,h`$ fixed. We take a determinant using the $`d`$th exterior power. Projection away from the rotation is valid because the shape equations do not depend on its angle. Both end radii and the middle radius are fixed when taking this derivative.

We give the limiting linear estimate used on each long interval of length $`l`$. In the forward convention the variational matrix is $`A+E_l(s)`$, with $`A`$ from (AU5) on the first interval and its negative conjugated by velocity reversal on the last. The perturbation is bounded by $`C(e^{-cs}+e^{-c(l-s)})`$ by (AU4), (AU10) and the mixed-passage estimates. At fixed distance from either end it has a limit, uniformly for $`\xi`$ on the compact patch. Its integral norm can be made small by choosing the neighborhoods and $`c_0`$ small. Indeed the inequalities for the mixed solutions give the same two end weights with a prefactor controlled by the size of their boundary data, and $`hr,b`$ have small integrals. The $`d`$th exterior system has the same type of error. Its constant generator has a simple top eigenvalue $`\sigma`$ given by the sum of the largest $`d`$ real growth rates. This is separated in real part from every other eigenvalue. In the two passages the choices are

```math
 \begin{array}{c|cc}
             &\sigma_-&\sigma_+\\ \hline
    \text{equilateral}&\gamma_1+\gamma_2&\gamma_1+\gamma_2-1\\ \text{Euler}&\gamma&\gamma-1/2 .
 \end{array}                                                   \tag{AU11}
```

In particular a double or oscillatory slow block at Euler does not spoil the gap.

Multiply this exterior propagator by $`e^{-\sigma l}`$. The result tends to a rank-one matrix, a column from the terminal end times a row from the initial end. For a proof subtract $`\sigma`$ times the identity from the exterior generator. Its constant semigroup is bounded for positive time and tends exponentially to the top projection. The integral equation and Gronwall give a uniform bound on every forward propagator of the shifted system. Removing the coefficient perturbation outside two end intervals of length $`D_0`$ then costs $`O(e^{-cD_0})`$ by variation of constants. For fixed $`D_0`$ the middle semigroup tends to the top projection. As $`D_0\to\infty`$, each of the two end factors applied to the appropriate side of this projection converges. Extending an end interval farther has error bounded by the omitted integral norm since the free semigroup fixes the projection on either side. Both limits are close to the unperturbed factors for small sections. This proof also applies with a semisimple leading block of higher multiplicity using its entire projection.

We specify the geometric meaning of the two factors at the middle, since a cancellation there could change the power in (AU2). At the incoming side the column is a nonzero wedge spanning the fast incoming plane of the zero-energy passage. At the outgoing side the row evaluates a determinant modulo the decaying outgoing space. To verify the first identification, truncate the limiting incoming tail a log distance $`D_0`$ from the middle and start with the constant fast plane there. In the limit its image is precisely the fast plane selected by solving on the preceding half-line. In detail prescribe the final fast coordinate and solve for the other variables by taking their value zero at the distant truncation. With weight $`e^{\beta s}`$ on $`-D_0\le s\le0`$, choose $`\beta`$ strictly between the largest complementary rate and the smallest fast rate, positive and below the fast rates. The forward kernels on the complement and the backward fast kernels contract for the small perturbation, just as in (AU10). Every bounded end limit solves the unique weighted half-line equations. The images are graphs by this construction and their tangents converge. The nonzero exterior column above is their limiting wedge up to scale. For the second identification start with the terminal projection at a distant **outgoing** cut. Its kernel on the original four-space is the complement of the growing modes. Pulling that kernel back to the middle gives the same truncated graph argument in reversed time, now with all positive reversed rates. Thus the resulting exterior row measures volume in the quotient by the decaying outgoing space. The decaying modes here are precisely those whose shape and shape speed tend to zero as the scaled radius increases.

Consequently the middle derivative has nonzero pairing between these two factors by (AD13) or (AU8). At the two outer ends the initial disk and the final coordinate projection have nonzero pairing with the remaining row and column. For the disk this follows either by straightening and the inclination estimate, taking the section late, or directly by choosing the fast plane. For the projection it follows by taking the outgoing section sufficiently early. The derivatives of any fixed finite transports to and from these sections have finite limits. We conclude that the determinant of the forward derivative divided by $`\exp(\sigma_-l_-+\sigma_+l_+)`$ tends uniformly to a continuous nowhere zero function of $`\xi`$. This assertion is on a sufficiently small patch. All data at its ends have continuous limits by the half-line estimates.

Invert this derivative to get (AU2), since $`l_\pm=-2\log|j|+\log(r_\pm c_0^2)`$. Different $`\xi`$ give different initial parameters within the matched passage, by uniqueness of the forward map on the chosen section branch. Thus integration over a patch gives its volume with the same power. For equal masses at Lagrange the two fast rates coincide and the top block is semisimple on each original four-space. The preceding argument without exterior powers gives the convergence of the actual scaled derivative, with invertibility guaranteed by its determinant. At Euler it already is a scalar. On the homographic family $`p_j(0)=0`$. Integrate the scaled derivative along straight segments from $`\xi=0`$ in a small ball. The scaled maps have a $`C^1`$ limit with nonsingular derivative, so all sufficiently small $`c`$ in (AU3) have inverse points converging to the corresponding distinct inverse points of that limit. This proves the asserted selection. $`\square`$

## A numerical test through a passage of size $`2^{-128}`$

Use three unit masses, a centered placement and the planar mass-orthonormal columns

```math
     X_1=(q_2-q_1)/\sqrt2,\qquad
     X_2=\sqrt{2/3}\,(q_3-(q_1+q_2)/2).
```

All examples start at $`r=1`$ and $`h=0`$. The reference radial collapse occurs at $`t=2/3`$. Choose the following orthonormal complex pairs.

| Input | $`Y_*`$ | $`Y_\perp`$ | $`G`$ | $`\alpha_0`$ |
|:---|:---|:---|:---|:---|
| L | $`(1,i)/\sqrt2`$ | $`(1,-i)/\sqrt2`$ | $`1/6`$ | $`\sqrt{13}`$ |
| E | $`(1,0)`$ | $`(0,1)`$ | $`1/(5\sqrt2)`$ | $`\sqrt{237/5}`$ |

Both have $`U_*=1/2`$. With $`j=2^{-n}`$ use the **exact** initial data

```math
   X=Y_*,\qquad
   \dot X=(-\sqrt{1-j^2-w_0^2}+ij)Y_*+w_0Y_\perp,\qquad
                  w_0=\pm j^{\alpha_0}/100 .
```

This fixes all parameters without matching to a measured answer. In L measure $`|q_2-q_1|-1`$. In E measure $`|q_3-q_1|^2-|q_3-q_2|^2`$. At $`n=64`$ all four passages reach minimum size within $`10^{-44}`$ **relative** error of $`2^{-128}`$, about $`2.9387358771\cdot10^{-39}`$. The turning times are within $`10^{-28}`$ of $`2/3`$. The following numbers are rounded. Errors in the measurement column are below $`3\cdot10^{-15}`$.

| Input | Shape velocity $`w_0`$ | Measurement at $`t=4/3`$ |
|:---|---:|---:|
| L | $`+3.433512016\cdot10^{-72}`$ | $`+0.0039996254570145`$ |
| L | $`-3.433512016\cdot10^{-72}`$ | $`-0.0040327993930042`$ |
| E | $`+2.283783643\cdot10^{-135}`$ | $`+0.0304477559727945`$ |
| E | $`-2.283783643\cdot10^{-135}`$ | $`-0.0304477559727945`$ |

Within each pair the radial and rotational velocities coincide exactly. The difference in initial mass velocity norm is $`2|w_0|`$. The two readouts have finite signed separations even for these extremely small velocity differences. These computations certify the indicated finite examples. The small neighborhoods in the limit theorem, including the range of $`c`$ there, are not inferred from them.

### A monotone clock for the cross-check

In the passage solver (`spin_passage.py`) put $`\chi=\mathop{\mathrm{arsinh}}\nolimits(v/b)`$ and $`P=2V-|w|^2/D^2`$. For these positive-spin, zero-energy inputs, (AU4) gives

```math
 \chi'=V/\sqrt P,\quad v=\sqrt P\tanh\chi,\quad
 b=\sqrt P/\cosh\chi,\quad r=(j\cosh\chi)^2/P,\quad
            dt/d\chi=(j\cosh\chi)^3/(PV).
```

Thus $`\chi=0`$ is the unique turn. The final sample is bracketed in a panel of half-width $`1/128`$ about $`(n+1)\log2`$. Two one-sided bisections retain strict lower and upper endpoint tests even if an intermediate evaluation straddles the target time.

For reproducibility, regard $`z,w`$ as real two-vectors where convenient. Write the potential as $`\sum c_i/d_i`$ with $`d_i^2=A_i/D`$, $`A_i=1+2a_i\cdot z+k_i|z|^2`$. These $`d_i`$ are side lengths relative to their reference values at the same radius. On L, $`c_i=1/6`$, $`k_i=1`$, $`a_i=(1,0),(-1/2,\pm\sqrt3/2)`$. On E the base uses $`(c,a,k)=(1/10,0,0)`$, the others $`(1/5,(\pm\sqrt3,0),3)`$. In both cases $`\sum c_i a_i=0`$. Thus the force $`F=D^2\nabla V`$ can be evaluated without cancellation of its constant terms:

```math
 \begin{split}
 B_i&=(1-k_i+2a_i\cdot z)z-D a_i,\qquad F=\sum c_i d_i^{-3}B_i,\\ 1-d_i^{-3}&=(d_i^2-1)(d_i^2+d_i+1)/(d_i^3(d_i+1)),\\ DF&=\sum c_i d_i^{-3}\left[(1-k_i+2a_i\cdot z)\mathrm{Id}
       +2(za_i^t-a_i z^t)+3B_iB_i^t/(DA_i)\right].
 \end{split}
```

In particular $`F_0=DF(0)`$ is diagonal, $`(.75,.75)`$ for L and $`(2.9,-.7)`$ for E.

On each panel use an interval tube with strict integral inclusion for the four dynamical components. Compute Taylor coefficients from the current center through degree $`m-1`$ in unit panel time and the coefficient of degree $`m`$ on the whole tube. By Taylor's theorem the latter gives the remainder also on a partial panel with its fractional time raised to $`m`$. Use ball arithmetic throughout. The physical time and angle are output integrals and need no initial tube in those two coordinates. The solver accepts only panels in the small ordinary shape domain with positive $`P,V`$.

It matters how the starting uncertainty on one panel is carried into the next. Use the error norm

```math
               \|(\delta z,\delta w)\|^2=K|\delta z|^2+|\delta w|^2,
                     \quad K=\|F_0\|_2,\quad g=\sqrt P/V .
```

In the generator in $`\chi`$, keep first the terms
$`g(\delta w,F_0\delta z-(v/2+2ib)\delta w)`$.
The skew angular term has zero symmetric part. In the weighted norm the largest eigenvalue of the symmetric part is at most

```math
                        g(\sqrt{K+v^2/16}-v/4).
```

Indeed the off-diagonal block of the symmetric part after dividing by $`g`$ is $`(K\mathrm{Id}+F_0)/(2\sqrt K)`$, of norm at most $`\sqrt K`$. To this bound add

```math
 \begin{split}
 g\bigg(&\frac{\|DF-F_0\|_F}{\sqrt K}
  +\frac{2|w|^2}{\sqrt K}\left(\frac1D+\frac{2|z|^2}{D^2}\right)
  +\frac{4|z||w|}D+2|w|\|d\sqrt P\|\bigg)\\ &+\|dg\|\big(\sqrt K |w|+|F|+2|z||w|^2/D+2\sqrt P |w|\big).
 \end{split}
```

These are product-rule bounds on the remaining differential using $`|v/2+2ib|\le2\sqrt P`$. Covectors use the dual weighted norm. For instance $`\|dV\|\le |F|/(\sqrt K D^2)`$ and

```math
 \|d\sqrt P\|\le
  \left[\left(|F|/D^2+2|w|^2|z|/D^3\right)/\sqrt K+
                                      |w|/D^2\right]/\sqrt P .
```

Use the quotient rule for $`g`$, the clock and the angle. All these bounds use the entire tube.

For the resulting positive upper bound $`L`$ and step width $`h_c`$, the initial weighted error radius grows by at most $`\exp(L h_c)`$, by differentiating squared distance between solutions in the common convex tube. For an output integral the additional error is at most this grown radius times $`h_c`$ times the corresponding derivative bound. Finally add the radii of the center calculation itself in the weighted norm, using the triangle inequality. This procedure separates the physical amplification from overestimation by successive coordinate boxes.

The verifier (`verify_spin_matching.py`) uses order 18, at least 28 steps per unit of $`\chi`$ outside the last panel, and 196-bit arithmetic. The $`n=10`$ cases also use order 21, mesh density 32 and 248 bits. For an independent check use the all-pairs spatial polynomial solver from ordinary initial positions and velocities, with a different lift, clock, rounding scheme and exponential calculation. On E divide positions and velocities by $`\sqrt2`$ and $`G`$ by $`2\sqrt2`$ to use rational $`G=1/20`$ in that calculation. Convert both gap vectors back before comparing all four real components. The default cross-check uses $`n=4`$. The option **--deep** also runs the independent solver at $`n=64`$. It uses 984 fractional bits and degree 192 for L and 1,440 fractional bits and degree 280 for E. No state or event location from the anomaly solver is supplied to that integration.
