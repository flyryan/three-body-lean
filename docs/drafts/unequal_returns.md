# Returns near collision with unequal masses

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [L · Bounding earlier lineups](lineup_bound.md)
* [M · Deciding eventual collapse](negative_decision.md)
* [N · Deciding collapse by a deadline](finite_clock.md)

</details>

A symmetry restriction on the equations and the passage through a binary both deserve scrutiny in a lower bound about the general Newtonian problem. They can both be removed. We use the notation of Theorems M and N. All the new initial data are ordinary. Planar rotations and translations can always be restored.

**Theorem P.** There are open sets of positive, pairwise unequal masses and scalene starting placements for which, with these masses and positions **held fixed**, the three lower bounds of Theorem M hold at $`G=1`$, $`h=-1`$ and zero spin, varying only a two-dimensional velocity parameter. The same applies at any prescribed negative energy with the size suitably chosen. For the effective statements take the fixed parameters computable. In particular they can be rational. Every trajectory used in the reductions is free of binary collisions throughout its forward lifetime. This includes the trajectories surviving forever. The lower bounds of Theorem N for $`B=NP`$ also hold on this class, allowing the fixed data to depend on $`N`$.

Here and in the proof a statement about an open set of placements allows independent choices of the three side lengths in a neighborhood. There is still a zero-angular-momentum and a fixed-energy restriction on velocities. The conclusions about unequal masses use analytic persistence and do not quantify the widths of the resulting mass neighborhoods. The proof for the unbounded-time questions and for $`N\le10`$ uses an explicit rational computation at the central mass ratio. Only the extension to arbitrary $`N`$ uses the small-mass classification of Simó and Martínez.

Connections between the central configurations on the collision manifold are well studied. See [Moeckel, Proposition 2](https://www-users.cse.umn.edu/~rmoeckel/research/SymDyn5.pdf#page=17) and [Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=9). It matters which sign of the radial velocity is used. In the convention of (M3), we need a connection to the expanding Euler point $`A`$ from the **incoming** Lagrange point $`R`$. We also use the time reversal of a connection from the outgoing Lagrange point $`Q`$ to $`A`$.

## Geometry and the two boundary connections

Remove translations and planar rotations at zero angular momentum. On a fixed energy the resulting phase space has dimension five, with boundary $`r=0`$ in the blown-up description. In addition to size $`r`$ and radial speed $`v`$ use oriented unit shape and shape velocity. For the shape metric, one quarter of the round unit sphere metric, write $`\mathcal D`$ for covariant differentiation. With $`dt=r^{3/2}d\tau`$ the equations are

```math
 \begin{gathered}
 r'=rv,\quad v'=\|w\|^2/2+hr,\qquad
 Y'=w,\quad \mathcal D_\tau w=\nabla V-vw/2,\qquad
 v^2+\|w\|^2=2V+2hr .
 \end{gathered}
 \tag{P1}
```

$`Y`$ in (P1) denotes a point on the shape sphere, $`V`$ the potential at unit size. The system follows by inserting the horizontal kinetic energy $`(\dot r^2+r^2\|\dot Y\|^2)/2`$ in the equations. The boundary problem is independent of $`h`$. Ordinary rotation can be recovered by the horizontal lift, and no absolute orientation at total collision is prescribed.

Initially let the base masses be one and the apex mass $`a=1/8`$. In mass-normalized Jacobi columns $`X_1,X_2`$ of unit total norm write

```math
 n=|X_1|^2-|X_2|^2,\quad b=2X_1\cdot X_2,\quad z=2\det(X_1,X_2).
```

On the isosceles meridian $`b=0`$, $`(n,z)=(\cos2\theta,\sin2\theta)`$. Put $`C=(2+a)/a=17`$, $`D=1+(1-n)/a`$. The potential is

```math
 V=(1+n)^{-1/2}
   +\sqrt2 a\big((D+\sqrt C\,b)^{-1/2}+(D-\sqrt C\,b)^{-1/2}\big).
```

Along either meridional connection let $`\beta=\delta b`$ be a transverse variation. The $`b`$ component of the spherical gradient and normal acceleration give

```math
 \begin{split}
 \beta''+\tfrac v2\beta'&=J\beta,\quad
 J=4(V_{bb}-nV_n-u^2),\quad u=\theta',\quad u^2=2V-v^2,\\ V_n&=-\tfrac12(1+n)^{-3/2}+\sqrt2 D^{-3/2},\qquad
 V_{bb}=\tfrac32\sqrt2(2+a)D^{-5/2}.
 \end{split}
 \tag{P2}
```

There is no first-order radial or meridional coupling, by reflection. When $`|\theta|\le L`$ and $`v\ge\ell`$, $`J>4/5`$ by the bounds below. On the outgoing $`Q\to A`$ connection these conditions hold for all finite times. Indeed $`v>\ell`$ after departure and the trajectory cannot pass either Lagrange shape. The transverse unstable direction at $`Q`$ has $`\beta,\beta'>0`$ after the choice of sign. It keeps these signs by (P2), so cannot be tangent to the stable manifold of $`A`$.

For $`R\to A`$ use the connection established in Theorem M. It passes through the negative base binary once. We must transport the variation through it. Write a plane vector as a complex number. Near this part of the meridian use $`X_1/X_2=i(t-i y)^2`$ with real $`t,y`$. The letter $`t`$ in this local chart denotes a coordinate, **not** physical time. Put $`s=t^2+y^2`$, $`H=1+s^2`$. Then

```math
 n=1-2/H,\qquad b=4ty/H,\qquad
 g=4s/H^2 .
```

The shape metric in this chart is $`g(dt^2+dy^2)`$. On the meridian $`\theta=-\pi/2+\arctan(t^2)`$, with $`t`$ increasing through zero. Use the time $`d\tau=g\,d\zeta`$ and the covariant momentum $`p=g(d/d\tau)(t,y)`$. At $`r=0`$ the equations become

```math
 \frac{d(t,y)}{d\zeta}=p,\qquad
 \frac{dp}{d\zeta}=\tfrac12\nabla_{t,y}P-\tfrac v2 g p,\quad
 \frac{dv}{d\zeta}=|p|^2/2,\quad |p|^2=P=g(2V-v^2).
 \tag{P3}
```

The gradient in (P3) holds $`v`$ fixed. The product $`gV`$ is analytic at the origin. For positive $`r`$ add $`2hrg`$ to $`P`$, $`hrg`$ to $`dv/d\zeta`$ and use $`dr/d\zeta=grv`$. These follow by differentiating the conformal kinetic energy. Thus the local continuation is analytic also with energy and masses as parameters. The chosen sheet near the binary has $`p_t>0`$.

For clarity, on $`y=0`$ define $`s=t^2`$, $`H=1+s^2`$, $`K=C+s^2`$ and

```math
 P_1=4\sqrt2 H^{-3/2},\qquad P_2=16\sqrt2 a H^{-3/2}K^{-1/2},\qquad
 P=P_1+sP_2-4v^2s/H^2 .
```

Write $`Y_1=\delta y`$, $`Y_2=\delta p_y`$. Their linear equations in $`\zeta`$ are

```math
 \begin{split}
 Y_{1,\zeta}&=Y_2,\qquad Y_{2,\zeta}=J_cY_1-(vg/2)Y_2,\\ J_c&=\tfrac12 P_{yy}\big|_{y=0}
       =\partial_s(P_1+sP_2-4v^2s/H^2)+6C s^2P_2/K^2 .
 \end{split}
 \tag{P4}
```

To see the last term, the two nonbase denominators before setting $`y=0`$ contain $`K\pm4\sqrt C\,ty`$. Their even quadratic correction relative to $`K^{-1/2}`$ is $`6Ct^2 y^2/K^2`$. At $`t=\pm3/2`$ convert between charts by

```math
 \beta=fY_1,\qquad \beta'=(f_t\sqrt P\,Y_1+fY_2)/g,\qquad f=4t/H .
 \tag{P5}
```

### A checked transverse crossing

Let $`x_* =1/6`$ and $`\theta_*=2\arctan x_*`$. From $`R`$ to $`\theta_*`$ the radial velocity is below $`-1.38`$ and $`1/2<J<2`$. The logarithmic derivative $`q=\beta'/\beta`$ in the transverse unstable direction starts at the positive root of $`q^2-\ell q/2-J(L,-\ell)=0`$. The equation $`q'=J-vq/2-q^2`$ traps it in $`[1,2]`$, also proving that $`\beta`$ stays positive there. Normalize $`\beta=1`$ at $`\theta_*`$. The interval variation test (`verify_transverse.py`) propagates the positive span of $`(1,1),(1,2)`$ to the next visit to $`\theta_*`$, through (P3)–(P5). At the latter visit

```math
               v>\ell,\qquad \beta'>0,\qquad
                       0.96<\beta/\beta'<1.04 .
```

Now $`|\theta|<L`$, $`J>4/5`$ persist. This variation cannot tend to zero. Both $`R\to A`$ and $`Q\to A`$ are therefore transverse connections in the four-dimensional boundary. Indeed the Lagrange unstable manifold there has dimension two and $`W^s(A)`$ has dimension three. We have just exhibited a tangent of the former outside the latter. The only common tangent is the flow. Both connections persist for nearby mass triples.

Here are details of the interval test. Use increasing coordinates $`\xi=-\tan(\theta/2)`$, $`\xi=t`$, $`\xi=\tan(\theta/2)`$ on the three consecutive pieces. The switches are at $`\tan(\theta/2)=9/4-\sqrt{97}/4`$. In the outer charts use $`g=4/(1+\xi^2)^2`$ and $`P=g(2V-v^2)`$. In all three charts $`dv/d\xi=\sqrt P/2`$. The first short piece from $`R`$ to $`\theta_*`$ uses scalar barriers as in (M4). On the remaining cells a positive interval for $`P`$ permits Taylor enclosures using $`v_{\xi\xi}=P_\xi/(4\sqrt P)-gv/4`$, where the partial derivative holds $`v`$ fixed. Integrate the linear equations using the interval matrix on each cell. In unit cell time the first eight ordered integral terms lie in the corresponding interval matrix powers divided by factorials. With infinity norm below $`1/4`$ twice the ninth scalar term bounds the omitted tail. Positive rescaling of the two boundary rays avoids growth of the boxes. Whenever both have a common coordinate of strictly fixed sign, set that coordinate to $`1`$ or $`-1`$ and bound the other by interval division. The two extreme rays contain the entire propagated cone. The checks use 2,048 and 4,096 steps per outer piece and twice as many in the binary chart. The trapping inequalities in (P2) use interval subdivisions in $`\tan(\theta/2)`$.

## The exact binary disappears when the base masses split

Use base masses $`1+\delta,1-\delta`$ and keep the apex mass fixed. Choose mass-normalized Jacobi columns for these new masses. Follow the continued transverse connection $`R\to A`$ and use the section $`t=0`$ of (P3). Its coordinate $`y`$ is an analytic function of $`\delta`$. We prove that its derivative at zero is nonzero. This matters because the symmetric connection itself has an actual binary. Merely continuing the connection does not rule out a binary on the continuation.

For this variation write $`\beta=\sqrt C\,\partial_\delta b`$ and use the same factor $`\sqrt C`$ on $`(Y_1,Y_2)`$. Interchange of the base labels with reflection changes the sign of $`b,\delta`$ and fixes the meridian. The first variation of (P2) has the additional source

```math
                         F=-4(1+n)V_{bb} .
 \tag{P6}
```

Indeed the base term is $`(1-\delta^2)^{3/2}/\sqrt{1+n}`$. In the two other terms the weights become $`\sqrt2 a(1\pm\delta)`$ and the squared denominators become

```math
        D\mp(1+n)\delta\ \pm\sqrt C(1\mp\delta)b
                   +O(\delta^2)(1+O(b)).
```

Thus $`\sqrt C\,V_{b\delta}=-(1+n)V_{bb}`$. Equivalently the denominators follow directly from the two displacements from the base center, with base reduced mass $`(1-\delta^2)/2`$. The $`Y_2`$ equation in (P4) has additional source $`g^2F/f=4t^3 F/H^3`$, by (P5), extending through zero. All bounds here use the forced **linear** equation for the derivative of the exact family.

At the incoming Lagrange equilibrium $`n=7/10`$ and $`\beta\to17/10`$, $`\beta'\to0`$. The equilibrium derivative follows either from the masses at the equilateral triangle or from (P2), (P6) with $`V_n=0`$. On the initial segment put $`j=\beta'-q(\beta-17/10)`$ with the homogeneous $`q`$ used above. Then

```math
             j'=-(q+v/2)j+(17/10)J+F .
```

Here $`q+v/2>3/10`$ and $`(17/10)J+F<1/500`$, so $`j<1/100`$ at the incoming $`\theta_*`$. At the opposite end a solution with $`\beta>4`$ and $`\beta'>0`$ after entering the trapped sector cannot be a derivative of the connection. On that tail $`J>4/5`$ and $`4J+F>0`$, hence the strict inequalities persist. In fact $`4J+F`$ is uniformly positive and $`v`$ is bounded, forcing unbounded growth. A derivative tangent to the stable family is bounded there by exponential convergence, including the change in limiting Euler ordering.

Suppose the derivative of the miss coordinate were zero. It would give $`Y_1=0`$ at $`t=0`$ in (P3), since $`y`$ is identically zero on the unperturbed connection. Let $`p_0`$ be the unknown value of $`Y_2`$ there. The two-sided interval test (`verify_mass_split.py`) transports the forced solution with $`p_0=47/2`$ and the homogeneous derivative with respect to $`p_0`$ from this point. It gives the following outward bounds at the two visits to $`\theta_*`$.

| Direction | $`\beta`$ at $`47/2`$ | $`\beta'`$ at $`47/2`$ | $`\partial_{p_0}\beta`$ | $`\partial_{p_0}\beta'`$ |
|:---|---:|---:|---:|---:|
| Incoming | $`(1.70,1.71)`$ | $`(2.53,2.54)`$ | $`(1.19,1.20)`$ | $`(-1.27,-1.26)`$ |
| Outgoing | $`(5.39,5.40)`$ | $`(1.80,1.81)`$ | $`(1.71,1.72)`$ | $`(1.70,1.71)`$ |

The first row rules out every $`p_0\le47/2`$ by the upper bound on $`j`$. The second rules out every $`p_0\ge47/2`$ by the final test. This proves a nonzero derivative. Consequently for all sufficiently small nonzero base splits the connection misses the binary. Its two ends stay in compact ordinary shape neighborhoods, and its remaining finite pieces away from the original binary avoid all collisions by continuity. The connection $`Q\to A`$ was already binary-free. These properties are open in the masses. In what follows choose such a triple.

### Details of the two-sided computation

Both scalar and linear calculations use integer interval arithmetic. The scalar initialization can be checked without resolving a tiny difference of potentials near $`L`$. For $`x=\tan(\theta/2)`$, $`x_L=\tan(L/2)`$ and $`0\le x_L-x\le10^{-8}`$, the interval bounds on $`dn/dx`$ and $`V_{nn}`$ give $`V-V(L)\le50(x_L-x)^2`$. Write $`\epsilon=10^{-8}`$ and $`y_*=(v+\ell)/\epsilon^2`$ at $`x_L-\epsilon`$. Since $`v`$ increases, integrating the speed bound from $`L`$ gives $`y_*^2\le100+4y_*`$, whence $`0\le y_*<20`$. Up to $`\theta_*`$ use increasing geometric cell lengths. Factor the double zero of the potential at $`n=7/10`$ with

```math
 \frac1{\sqrt X}-\frac1{\sqrt B}+\frac{X-B}{2B^{3/2}}
  =(X-B)^2\frac{\sqrt X+2\sqrt B}
   {2 B^{3/2}\sqrt X(\sqrt X+\sqrt B)^2}.
```

The linear terms cancel in the weighted sum. Apply the scalar Taylor method on each interval of the increasing coordinate, verifying a tube first by the upper bound on $`\sqrt P/2`$ and its positivity. Use coefficients at the beginning through degree $`k-1`$ and a coefficient at order $`k`$ computed on the whole tube for the remainder. This gives $`0.00893<v<0.00894`$ at $`t=0`$ of (P3). Monotonicity supplies an interval for $`v`$ throughout every cell when going in either direction.

For the linear transport append a constant component, 1 for the forced column or 0 for its homogeneous derivative. On a unit cell write the equation as $`Z'=A Z`$, including the signed coordinate width in $`A`$. Check $`\|A\|_\infty<1/2`$. The transition from identity has norm less than two. Taylor coefficients of that transition are obtained by convolution and division by the new degree, using the simultaneous scalar equation to differentiate $`A`$. At an interior point the order-$`k`$ coefficient equals the coefficient computed with identity at that point times the intervening transition. Thus twice the absolute row sum of the tube coefficient bounds each entry of the remainder. The interval tests use $`(256,7)`$ and $`(320,8)`$ for the number of cells per piece and $`k`$, with separate pieces on the two sides of the binary. These tests enclose both signed directions of transport.

## A transverse return lemma in the full shape problem

**Lemma.** Assume the two transverse boundary connections $`R\to A`$ and $`Q\to A`$ exist without binaries. Let $`U_*`$ be the potential and $`\lambda`$ the unoccupied force eigenvalue at the Euler configuration of $`A`$. Suppose

```math
             \gamma=\sqrt{2U_*}/4,\qquad
             \omega=\sqrt{\lambda-9U_*/8},\qquad \omega/\gamma>3 .
 \tag{P7}
```

For $`h<0`$, take a smooth two-dimensional disk transverse to $`W^s(R)`$ in the five-dimensional fixed-energy phase space at a positive radius. Assume the crossing orbit is ordinary up to its total collision at time $`T_c`$. There are other transverse crossings arbitrarily close on this same disk, also ordinary until total collision, with times tending to

```math
                  T_c+\frac{\pi U_*}{\sqrt2\,|h|^{3/2}} .
 \tag{P8}
```

The condition (P7) is sufficient. At $`a=1/8`$ the force ratio is $`\lambda/U_*=(2+a)/(1/4+a)=17/3`$ and $`\omega/\gamma=\sqrt{109/3}>3`$. The condition is open. The proof has to control a saddle direction in addition to the two spiraling directions. In particular an intersection that only holds in an invariant isosceles subsystem would not suffice here.

### Passage near a hyperbolic point

We give the estimates used for the two saddle passages. On a small fixed neighborhood, with $`r`$ monotone and $`v`$ bounded away from zero, use the increase of $`\log r`$ or $`-\log r`$ as time. Solving the energy relation for $`v`$ is analytic. In this paragraph let $`s`$ run from 0 to $`l`$, with $`r=r_*e^{s-l}`$ near an outgoing rest point and $`r=r_*e^{-s}`$ near an incoming point. The angular variables $`W=(x,y)`$ satisfy

```math
                 x_s=A_+ x+f(r,W),\qquad y_s=A_- y+g(r,W)
```

with the spectra of $`A_+,A_-`$ in the right and left open half-planes respectively. The homothety is $`W=0`$ for all $`r`$. The first derivatives in $`W`$ of $`f,g`$ can be made arbitrarily small. Prescribe $`y(0)=H_l(x(0))`$, $`x(l)=X`$, with small values and uniformly bounded derivatives of $`H_l`$. Assume $`H_l\to H_\infty`$ in $`C^1`$ and $`\partial_l H_l\to0`$ uniformly.

For all sufficiently large $`l`$ this has a unique local solution, smooth in the parameters when the data are smooth. It and its first derivatives in $`X,l`$ at fixed $`s`$ satisfy

```math
                   |W|+|W_X|+|W_l|\le C_1(e^{-cs}+e^{-c(l-s)}).
 \tag{P9}
```

Here and below one may shrink the parameter intervals about the chosen passages. On bounded intervals from the left and from the right the solutions have $`C^1`$ limits including $`X`$ derivatives. The $`l`$ derivative with the chosen distance from that end held fixed tends to zero. The left limit is the solution on the stable manifold satisfying the initial condition, and the right limit is the solution on the unstable manifold with the prescribed final coordinate, in each case including the limiting radial variable.

For details, integrate $`x`$ backward from $`X`$ and $`y`$ forward from $`H_l(x(0))`$. The two kernels have bounds $`K e^{-2c|s-t|}`$ with $`c`$ also less than $`1/2`$. In the sup norm give $`x`$ a large weight $`D`$ so the boundary coupling has norm at most $`K\sup\|H_l'\|/D<1/8`$. Then shrink the neighborhood and $`r_*`$ to make the integral contributions contract, also in the norm divided by $`e^{-cs}+e^{-c(l-s)}`$. This is possible by the uniform convolution estimate for those weights. For the initial argument one can smoothly cut off the nonlinearities outside a small ball, retaining arbitrarily small Lipschitz constants because they vanish at $`W=0`$. The boundary functions can likewise be extended with bounded derivatives. With small data the estimates place the solution inside the chosen neighborhood. In applying the argument at a given crossing one can center the entry condition on the stable graph, as explained below.

Differentiate the integral equations. The terms involving the unknown derivatives obey the same contraction. The boundary terms and differentiated kernels from moving the upper limit are bounded by the two end weights. At fixed $`s`$ the extra radial derivative is either zero or $`-r_*e^{s-l}`$. This proves (P9). On a fixed end interval the limit follows by passing to the half-line equations. For example at the left end the contribution from $`X`$ tends to zero, the future kernel extends to infinity, and $`H_l`$ tends to $`H_\infty`$. Equicontinuity follows from the differential equations and (P9). Every subsequential limit solves this same contracting integral equation, and the derivative limits solve its linearization. For the derivative in $`l`$ the limiting equation at a fixed end distance is homogeneous. At the right end change variables to $`u=l-s`$ before differentiating, so that the derivative there is $`W_l+W_s`$. This proves the stated convergence and identifies the end solutions by exponential approach to the rest point. The estimates are uniform on smaller compact parameter intervals.

Here are two useful coordinate details. In the incoming passage one may subtract the local stable graph from $`x`$, and in the outgoing passage do this for the stable graph at $`r=0`$. These smooth changes have identity derivative at the rest point and preserve the radial axis. In the incoming case $`f(r,0,y)=0`$. Therefore backward propagation of $`x`$ has an exponential bound independent of the slope of the incoming disk. One may first follow a transverse disk farther in, keeping it a graph with bounded slope. Indeed its tangent along the stable orbit satisfies the triangular variational equations, with an expanding $`x`$ block, a contracting $`y`$ block and bounded small off-diagonal term from $`x`$ into $`y`$. Variation of constants shows that the slope tends to zero. The analogous boundary-curve assertion at an outgoing point holds along the boundary $`r=0`$. A transverse tangent with nonzero unstable projection approaches the unstable subspace in direction. Intersecting with a small entry section perpendicular to the stable flow in the stable coordinates keeps its slope bounded, since the straightened stable orbit has zero unstable component. These observations justify taking the small neighborhoods with bounded entry slopes even when selecting passages late on a specified orbit.

### Producing and matching two sheets

Flow the given disk to a small incoming radius near $`R`$. The image on that section is a graph over the two unstable angular coordinates by transversality. At fixed small exit in one unstable coordinate along $`R\to A`$, apply (P9) at $`R`$. The other exit coordinate is free. As $`l`$ increases, the exit radius is $`r_*e^{-l}`$ and the exit curves converge in $`C^1`$ to the section of $`W^u(R)`$ on $`r=0`$, with derivative in $`l`$ tending to zero. Transport along the finite ordinary part of the boundary connection to a small entry section at $`A`$. Multiplication of the exit radius by a smooth positive factor follows from $`r'=rv`$. The boundary curve crosses $`W^s(A)`$ transversely. Thus on this section the transported surface is parametrized by the logarithm of its small radius and by the one unstable angular coordinate $`x`$. In fact the new log radius is $`-l`$ plus a term with bounded $`C^1`$ limit and $`l`$ derivative tending to zero. The derivative of $`x`$ with respect to the free curve coordinate has nonzero limit. The inverse function theorem gives the claimed graph, with the hypotheses on $`H_l`$ above, taking $`l`$ now to be the log growth to a fixed small radius $`r_*`$ at $`A`$.

For the other sheet reverse the connection $`Q\to A`$ to get $`B\to R`$, with $`B`$ the contracting Euler point. At $`R`$ the stable manifold meets the boundary transversely, as it contains the radial stable direction. Flow its positive-radius side backward to a small entry section at $`B`$ in reversed time. The limiting section curve is transverse to the reversed stable manifold at $`B`$ by the second connection assumption. The graph hypotheses follow here directly by smoothness at radius zero. For this sheet denote the log growth to $`r_*`$ by $`m`$.

At $`A`$ the two longitudinal roots in the original time $`\tau`$ solve $`\eta^2+2\gamma\eta-V_{\rm line}''=0`$, with $`V_{\rm line}''>0`$ in the unit-speed ordering angle. Thus there is one unstable longitudinal direction and one stable one. The two normal directions are a stable focus. The same holds at $`B`$ in reversed time. The collinear subset is invariant. Use normal coordinates

```math
          b_*=\left(\alpha,\frac{\alpha'+v\alpha/4}{\omega}\right),
             \qquad \alpha=\det Y_{\rm mat},
```

where $`Y_{\rm mat}`$ is the unit-size mass matrix and the prime is always **forward** $`\tau`$ time. Near a line-up these are smooth coordinates normal to the collinear subset. In the log growth variable they satisfy

```math
 \frac{db_*}{ds}=(C_\pm+E(s))b_*,\qquad
 C_\pm=-\tfrac14\mathrm{Id}\mp\nu J_0,\quad
 \nu=\omega/\sqrt{2U_*},\qquad
 J_0=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
 \tag{P10}
```

The upper sign refers to $`A`$, the lower to reversed $`B`$. This follows from the area equation (L3), valid also for negative $`h`$. The error matrix and its parameter derivatives are bounded by a constant times the end weights of (P9), since the field is smooth and the normal equation is homogeneous. At both entries the limiting normal vector is nonzero. A finite ordinary point of either connection with zero normal vector would lie on an invariant collinear orbit.

Apply the passage estimate with a free final longitudinal coordinate $`X`$ on each sheet. At each exit the normal vector has the form

```math
              e^{-l/4}\left(M(X)\mathcal R(\mp\nu l)u+o(1)\right),
 \tag{P11}
```

with $`\mathcal R`$ the usual plane rotation, $`u\ne0`$, and $`M`$ invertible. Replace $`l`$ by $`m`$ on the second sheet. The error and its first derivatives in $`X,l`$ tend to zero uniformly. To verify this, use the fundamental matrix along the solution of (P10). On $`[0,l/2]`$ remove $`e^{C_\pm s}`$ on the left. The conjugated perturbation has the same norm as $`E(s)`$ since the scalar factors cancel. Its norm and first derivatives are bounded by $`C e^{-cs}`$ there. The integral equation and its inverse therefore have bounded norms by Gronwall, and they converge by end convergence and the integrable bound. The result on the entry vector is $`u`$, independent of $`X`$. For the second half propagate backward from the exit using $`l-s`$, remove the free exponential and take the inverse, obtaining $`M(X)`$. Derivatives of the moving midpoint contribute only exponentially small terms to the conjugated factors. This proves (P11).

Continue both sheets to the section $`v=0`$ near the Euler radial maximum, where $`v'=hr<0`$ on the reference homothety. The limit curves as functions of $`X`$ in this section are collinear, belonging to $`W^u(A)`$ and $`W^s(B)`$ respectively. In the collinear variables they intersect transversely at the homothety. Indeed a common variation of the ordering angle satisfies $`(r^2\dot\eta)^{\displaystyle\cdot}=V_{\rm line}''\eta/r`$. As in the positive integral at the Lagrange homothety in Theorem M, bounded end variations give zero boundary terms and imply $`\eta=0`$. The radial flow direction has already been removed by the section. Consequently the two longitudinal matching equations solve uniquely for the two exit coordinates near zero for all sufficiently large $`l,m`$. The solutions tend to zero, with derivatives in $`l,m`$ tending to zero, by $`C^1`$ end convergence and the implicit function theorem.

The finite section transports preserve the invariant collinear subset and act to first order on its normals by invertible matrices. Thus (P11) holds for the remaining two matching equations, now with fixed exit matrices $`M_+,M_-`$ evaluated on the homothety, including the finite transports. All errors still tend to zero in $`C^1`$ for $`l,m\to\infty`$ with bounded difference.

### Why the spiral intersections are transverse

Opposite winding alone would give intersections. To iterate the construction with two-dimensional disks we need transverse intersections. The distortion of the central passage can be bounded explicitly. Along the Euler homothety with the time origin at maximum radius,

```math
          r=\frac{U_*}{|h|}\mathop{\mathrm{sech}}\nolimits^2(2\gamma\tau),
          \qquad v=-4\gamma\tanh(2\gamma\tau) .
```

In the linear normal variation put $`g_0=r^{1/4}\alpha`$. The exact scalar equation becomes

```math
       g_0''+Q^2g_0=0,\qquad
       Q^2=\omega^2+3\gamma^2\mathop{\mathrm{sech}}\nolimits^2(2\gamma\tau).
 \tag{P12}
```

This follows by removing $`v\alpha'/2`$ in the linear area equation. The absolute derivative of the log norm of $`(\sqrt Q\,g_0,g_0'/\sqrt Q)`$ is at most $`|Q'|/(2Q)`$. Integration from $`-\infty`$ to $`+\infty`$ gives $`\log(Q(0)/\omega)`$.

Put $`H_0=M_+^{-1}M_-`$. Up to free rotations and scalar factors, this is precisely the normal transport in (P12) across the full homothety, or its inverse. In detail $`r^{1/4}b_*=(g_0,g_0'/\omega)`$. At the matching section both sides use the same normal coordinates, and the derivative of the hitting time contributes zero there because the reference normal vector vanishes identically. In each limiting exit factor of (P11) the solutions with final longitudinal coordinate zero are radial. Truncating these backward limits at an earlier log radius gives the normal transport from that radius, multiplied by a scalar and a rotation from (P10). Combining the two truncated transports cancels the choice of coordinates at the middle section. At their far ends $`Q\to\omega`$, so the change to the norm of (P12) is asymptotically scalar. Passing to the limit proves

```math
          \det H_0>0,\qquad
          \mathop{\mathrm{cond}}\nolimits_2(H_0)\le1+3\gamma^2/\omega^2 .
 \tag{P13}
```

Orientation follows from the continuous fundamental matrices in the same forward coordinates. Invertibility is ensured by the convergent inverse estimates in (P11).

Remove the errors and premultiply the normal matching equations by $`M_+^{-1}`$. They read

```math
      e^{-l/4}\mathcal R(-\nu l)u_+
          = e^{-m/4}H_0\mathcal R(\nu m)u_- .
```

Equality of lengths determines

```math
             l=m+4\log\frac{|u_+|}{|H_0\mathcal R(\nu m)u_-|}.
```

This is a strictly increasing function of $`m`$. In fact, for a matrix of singular-value ratio $`d`$, the absolute angular derivative of $`\log|H_0\mathcal R(\phi)u_-|`$ is at most $`(d-1/d)/2`$, by diagonalizing $`H_0^t H_0`$. Thus the derivative of the correction has magnitude at most $`4\nu(3\gamma^2/\omega^2)=3\gamma/\omega<1`$. The left argument strictly decreases with $`m`$, while the right argument strictly increases with positive derivative by orientation. Their lifted difference is unbounded below. This yields a simple match, repeated after adding $`2\pi/\nu`$ to both $`l`$ and $`m`$. Length matching has nonzero $`l`$ derivative and the angular match is transverse, giving an invertible two-dimensional derivative.

On a fixed small neighborhood of any one such match, translate both variables by an increasing common multiple of $`2\pi/\nu`$ and multiply the equations by the compensating common positive factor. By (P11) the full equations converge in $`C^1`$ to these leading equations there. The simple zero persists with invertible derivative. Together with the longitudinal matching, this is a transverse intersection of the two section surfaces. All the transport maps are local diffeomorphisms by section transversality. Hence on the original disk we have a transverse crossing of $`W^s(R)`$.

The initial points converge to the original crossing by the incoming passage estimate. Every small-radius passage is through ordinary shapes because the limiting connections avoid binaries, the rest points are ordinary shapes and the compact parts are followed in arbitrarily small neighborhoods. For the elapsed physical time, (P9) gives convergence on both ends of the Euler passage to the homothety on each fixed positive radius range. At radii below $`\rho`$ in each rest neighborhood the physical time is at most $`C\rho^{3/2}`$ by monotonicity and the uniform lower bound on $`|v|`$. On the two compact connections it tends to zero. The incoming part and terminal stable part obey the same cutoff estimate. The additional time therefore tends to the Euler period in (P8). This completes the lemma. $`\square`$

## Effective consequences and the mass range

At a sufficiently small equilateral placement and fixed $`h<0`$ the incoming homothety crosses $`W^s(R)`$ transversely as the two shape velocity components are varied with energy and zero spin fixed. Indeed a common shape variation would vanish at the starting point. The positive shape Hessian at the equilateral point, obtained by strict second variation of the three inverse square roots in the normalized Gram disk, gives the same positive integral as at the homothety in Theorem M, now for a vector. The terminal boundary term vanishes and the shape variation is identically zero. Transversality and the absence of earlier collisions persist for all placements in a small neighborhood, by following a finite segment to the local stable patch. Choose a scalene placement there. This constructs the first transverse crossing on an ordinary analytic velocity disk with the placement held fixed. Orthogonal lift and addition of the center velocity restore the actual Cartesian velocities.

For computable parameters all the choices needed for the reduction can be made by search. Use a local analytic stable graph of $`R`$, now of codimension two, and finite transports to it. Its first derivatives are computable as well. For example differentiate the contracting integral equation on a smaller neighborhood or use a complex neighborhood and the power series coefficient bounds. With fixed energy, solve locally for the negative radial velocity at the initial radius. Use two ordinary coordinates on the tangent plane of the shape sphere for the initial shape velocity. Transverse crossings have a defining map to $`\mathbb R^2`$ with invertible derivative. Search over small closed rational boxes, finite rational transport times and rational approximate inverse matrices $`J_*`$ for a strictly contracting self-map $`x\mapsto x-J_*F(x)`$ into the box interior, where $`F`$ is this defining map. The derivative test and the center error suffice. These are open tests, and every transverse zero supplies them on small enough boxes. Finite-time flow enclosures and enclosures of their derivatives converge by ordinary analytic integration. Require positive pair separations over each finite transport and the stable patch to be away from all binary shapes. The passage time bounds and shrinking stable tails give the same strict time tests as in Theorem N.

Thus the nested intervals of Theorem M may be replaced by nested boxes. The lemma gives suitable new transverse crossings with time increments in any prescribed open neighborhood of the Euler period. Require that **every** point in the closed new box survive an increasing physical prefix without any binary collision. The computed limit on infinitely many marks still has this property on every finite prefix. With finitely many marks the last stable certificate proves it through the entire ordinary incoming arc. This proves all three unbounded-time lower bounds, and those for $`N\le10`$ by the strict period inequality at $`a=1/8`$.

For completeness consider larger fixed $`N`$. We use the connected small-mass regime in [Simó and Martínez, Proposition 1.1](https://doi.org/10.1007/BF01238762). Their case I contains $`a=1/8`$ by the branch test itself. In the reflected description, start at $`-L`$ in the increasing direction. Its first $`v=0`$ intersection has $`\theta>0`$ and positive angular velocity, strictly before the positive binary. Indeed in the unreflected description the radial speed is still negative at $`\tan(\theta/2)=9/4-\sqrt{97}/4`$ and positive at the negative binary. This is the distinguishing case-I intersection in the proposition. No decimal approximation of a transition mass is needed. Consequently the meridional $`R\to A`$ connection continues on $`0<a\le1/8`$. The number of binary passages along it is locally constant there. The two end neighborhoods are uniform locally, since the incoming saddle branch depends analytically on $`a`$ and the Euler point is a sink within the meridian. The compact intervening pieces have transverse real passages in the regularizing chart. Thus there is exactly one such passage on this connected interval. The inner $`Q\to A`$ branch has none.

The determinants for transversality of the two connections in the full boundary are locally analytic in $`a`$ along these branches. To see this, choose a small section at an ordinary point on each branch or the regularized section $`t=0`$ at the binary. Use a chart of the Lagrange unstable curve on the section, and a defining equation of the Euler stable surface there, obtained by finite transport from a local hyperbolic graph. Transversality means the derivative of this equation on the curve is nonzero. Different charts change this derivative only by nonvanishing factors. For the connection through the binary, parametrize the section curve by $`s`$. Write $`f(s,a,\delta)`$ for the defining equation on it and $`y(s,a,\delta)`$ for the miss coordinate. Along the meridional family at $`\delta=0`$, the numerator

```math
                    y_\delta f_s-y_s f_\delta
```

is analytic even through a loss of transversality. When $`f_s\ne0`$ it is $`f_s`$ times the derivative of the selected miss coordinate. A chart change again multiplies it by a nonvanishing factor, since $`f=0`$ there. Each of these analytic tests is nonzero at $`1/8`$. Analytic continuation on the connected interval shows that their zeros are at most locally finite. This argument needs no uniform control as $`a\to0`$.

Hence one may choose a good $`a`$ arbitrarily small. Condition (P7) holds there, and $`P_E/P\to1`$ as $`a\downarrow0`$. Choose $`(N-1)P_E<NP`$ strictly and then split the base masses slightly. All required inequalities and transverse connections persist, and the exact binary disappears. For each fixed $`N`$ there is an open set of such tuples, including rational tuples. The finite-deadline reductions of Theorem N now work with all the announced restrictions. This proves Theorem P. $`\square`$
