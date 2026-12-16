# Changing only the starting velocities

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AD · Near misses and the pair left behind](near_miss_law.md)
* [CD · How close is a starting state to a failed prediction?](condition_distance.md)

</details>

Fix a noncollinear triangle, the three positive masses, gravity, center motion and the exact centered energy $`E`$. Choose a velocity giving a first total collision at $`T`$. Vary only the velocities on the sphere of that energy. Measure the **positions at the original time** $`T`$, including on trajectories that have already turned back out. Use binary continuation. We give a test at every regular collapse velocity and a separate result at a merger of velocities. The dependence on the limiting orientation of the triangle is important.

Work in centered mass-orthonormal coordinates $`q=X(0),p=\dot X(0)`$ in dimension two or three. The physical norm in these coordinates is the mass radius $`r=\sqrt I`$. All results on centered positions convert by a fixed linear map and addition of the known center. A local collapse branch means continuation of the finite prefix and matching to the same late incoming chart. Regularity means that on this branch the velocity is a smooth function of $`(q,E)`$ with an invertible shooting differential as in Theorem AD. We allow either sign of energy. At negative energy there could also be collapses much later, outside this chart.

## A criterion using an angle

On a regular branch keep $`q`$ fixed. Write $`\Phi(E)`$ for the limiting direction, in the starting plane, of one labeled side as the bodies come together. Fix an orientation and a local real determination of angle. All side directions have the same derivative because the limiting labeled shape is equilateral. The variation here follows **collapsing solutions** as the energy changes. In the prediction test itself energy stays fixed.

**Proposed theorem BX.** The following hold at a regular launch.

* All sufficiently close distinct velocities at this placement and energy give motions surviving beyond $`T`$. Their centered positions at $`T`$ stay bounded. If angular momentum is constrained to zero, the positions converge to the collision point.
* For velocities in the plane or space with spin unrestricted, the positions converge to the collision point **if and only if** $`\Phi'(E)=0`$. Otherwise the set of limiting mass radii at $`T`$ is a nontrivial closed interval starting at zero. We give the entire vector limit set in (BX5).
* For every fixed triple of masses and every $`E\ge0`$ the direct launch has $`\Phi'(E)\ne0`$ on an open dense set of full measure in the noncollinear placements. The equilateral homothety has zero derivative. So do direct launches on a symmetry meridian with the corresponding two equal masses.

A regular launch here may have arbitrarily many earlier alignments or binary encounters. The assertion about the direct launch uses the nonsingularity at fixed nonnegative energy. Theorem CD permits the starting positions to change too. Its unboundedness conclusion need not apply on this smaller sphere.

## A local passage with positions and momenta as parameters

We give a slightly more general construction to handle a singularity of the projection to positions. Use $`N=4`$ centered coordinates in the plane or $`N=6`$ in space. In either case consider a noncollinear start giving collision of Lagrange type. Fix a late incoming section at $`r=r_0`$, after any intervening binary, in the chart (AD4). The starting data giving this collapse germ form an analytic manifold of dimension $`N`$ at each energy, varying analytically with energy. Indeed the late graph is analytic by the stable construction at the pole. Its normal equations are independent on the energy surface, since there are $`N-1`$ freely variable tangential velocities there. Ordinary transport is locally reversible and analytic between ordinary endpoints. One may include position along the motion as an additional variable when transporting to a section. These facts apply also at zero energy with a small extension to negative energies.

On this manifold $`\sum dp_i\wedge dq_i=0`$ at fixed energy. To see it, use the two-form

```math
                   \sum_i dp_i\wedge dq_i-dE\wedge dt .
```

It pulls back unchanged if the endpoint time is varied along solutions. This follows by differentiating Hamilton's equations at fixed time and inserting the flow vector in the two-form, which gives zero on the energy graph. The identity also holds across earlier binaries. Apply it between ordinary ends on the dense set with no binary and use analytic dependence there and across the regularized encounters. Density in the full initial data follows, for instance, from the codimension of a vanishing planar or spatial lift. In space one can also use ordinary incoming data near a binary, where the components transverse to the incoming direction of the regularized lift at closest approach to zero supply independent perturbations on the gauge surface. We give a dimension check below. On the section $`X=rY`$, $`\dot X=r^{-1/2}(vY+w)`$ at fixed $`r`$ the first part becomes $`\sqrt r\sum dw_i\wedge dY_i`$. Along the collapse graph $`Y,w`$ and their derivatives stay bounded to the pole. Take $`r\downarrow0`$ at fixed energy to get the assertion.

For the density check, on the physical KS gauge at zero lift the regularized momentum is nonzero. At fixed energy its norm is specified, and the gauge equation has a nonzero derivative in the lift variables. At zero the three-sphere of possible momenta is taken modulo the phase circle, leaving two dimensions. The exterior position and momentum give six more. Flowing for one variable duration gives dimension at most nine, strictly below the eleven dimensions of the energy surface in space. In the plane the corresponding count is $`1+4+1=6<7`$. Use countably many compact parameter charts and ordinary overlaps, or apply this to the first binary. This proof of the two-form identity uses density before restricting to any particular family.

Choose a fixed orthogonal split of the configuration coordinates into $`A,B`$ with $`A`$ the image of the projection differential at the reference state. Then

```math
                     y=(q_A,p_B)=(\xi,\lambda)
```

are local coordinates on the collapse manifold. Indeed the vertical kernel has momenta in $`B`$ by vanishing of the two-form, and fills $`B`$ by dimension. In the regular case $`B`$ is empty. Write $`q_B=Q(y,E)`$, $`p_A=P(y,E)`$, time to collapse $`T(y,E)`$ and limiting orientation $`F(y,E)`$, the latter an orthogonal frame taking a fixed labeled unit equilateral configuration to the limiting one. Use a consistent normal in space. Locally choose the reference chirality in a plane so that only rotations are used. Analytic dependence of the frame follows by reconstruction on the stable graph. Its angular generator and derivatives decay exponentially in log radius. The same holds for the remaining time integrand.

For $`\rho=r_0 e^{-S}`$ prescribe the terminal mismatch $`h(S)=a`$ in (AD4) in a small **closed ball**, in body coordinates. Keep $`(y,E)`$ fixed. There is a unique corresponding near start for all large $`S`$. Write its variables as $`Q_\rho,P_\rho`$ and its elapsed time to $`\rho`$ as $`t_\rho`$. At $`a=0`$ this is the exact collapse cut at $`\rho`$. At any $`a`$ its normalized section state $`(Y,w,v)`$ tends to

```math
             (F Y_u(a),F w_u(a),v_u(a))                         \tag{BX1}
```

with all fixed finite orders of parameter derivatives, where the subscript $`u`$ refers to the energy-zero unstable manifold of the incoming rest. Include the terminal rotation accumulated from its limiting past frame, chosen as the common reference. Thus (BX1) is in actual spatial axes.

Here are details of the uniformity in this assertion. Take the late transverse mismatch $`h(0)`$ together with $`y,E`$ as coordinates on starting states. The kernel and dimension test above proves invertibility. On a later section the slope of $`x(0)`$ as a function of $`h(0)`$ becomes small by the forward graph argument before (AD5). The same proof uses $`|k|`$ in place of $`k`$ when necessary. Off the graph use the mixed integral equations (AD5), with $`x(0)=\chi(y,E,h(0))`$. For all parameters in fixed small complex neighborhoods these are contractions on the same small ball. The exponential end estimates (AD6) follow with absolute values, using the diagonal stable and unstable real linear parts and small analytic remainders. At the entrance and on translated terminal intervals they give convergence to the stable and unstable orbits, respectively. One can pass to subsequences on compact intervals, using uniform bounds on the derivatives of the analytic fields. The two limiting contractions give uniqueness. Reconstruction of the frame is by a matrix equation with coefficient bounded by a constant times $`|x|+|h|+|k|`$. Its integral on the middle portion at distance at least $`L`$ from each end is $`O(e^{-cL})`$. This proves the limit of the products of the two end transports, including the initial frame. Cauchy estimates on smaller complex neighborhoods give all stated derivative limits. Likewise $`t_\rho\to T`$, using the integrable factor $`e^{-3s/2}`$ in the clock. One can alternatively differentiate the contractions on these neighborhoods.

On the reference configuration space define the functional

```math
           J(a)[K]=\langle w_u(a),K Y_u(a)\rangle
```

on skew rotation generators $`K`$. This is the normalized spin at the terminal section. It vanishes at $`a=0`$. For each coordinate $`b`$ of $`(y,E)`$ put $`\Omega_b=F^t\partial_b F`$. Then, uniformly with parameter derivatives of any prescribed finite order,

```math
 \begin{aligned}
  Q_\rho &= Q-\sqrt\rho\, J(a)[\Omega_\lambda]+o(\sqrt\rho),\\ P_\rho &= P+\sqrt\rho\, J(a)[\Omega_\xi]+o(\sqrt\rho),\\ t_\rho &= T-\sqrt\rho\, J(a)[\Omega_E]+o(\sqrt\rho).
 \end{aligned}                                                   \tag{BX2}
```

The notation on the right denotes a vector for a block of parameters. To prove these identities, evaluate the invariant two-form on $`\partial_b,\partial_a`$ in each coordinate direction. At the terminal section the spatial part divided by $`\sqrt\rho`$ tends to

```math
    \langle\Omega_b w_u,\partial_a Y_u\rangle
        -\langle\partial_a w_u,\Omega_bY_u\rangle
                 =-\partial_a(J(a)[\Omega_b]).
```

Initially the time is fixed. The spatial part there equals $`\partial_a Q_\rho`$ for $`b=\lambda`$, $`-\partial_a P_\rho`$ for $`b=\xi`$ and zero for $`b=E`$. In the last case the terminal time term is $`-\partial_a t_\rho`$. Integrate on the segment from zero to $`a`$. At zero the time error and its parameter derivatives are $`O(\rho^{3/2})`$ by the stable tail. This proves (BX2). In particular the scale $`\sqrt\rho`$ here depends on neither the mass ratios nor a conjecture about independent mode amplitudes.

## Following the exit up to the observation

Fix a common sufficiently small exit sphere $`|a|=\eta`$. Off the collapse graph all near starts exit on this sphere, with $`\rho\to0`$. The limiting states in (BX1) give an energy-zero compact family with no future collapse, by the exit test for (AD9). Each turns through a strictly positive minimum and eventually reaches large positive dilation. Near this family the first local minimum after entry has

```math
             r_{\min}=\rho(m(a)+o(1)),\qquad
             t_{\min}=t_\rho+O(\rho^{3/2}),\quad m(a)>0 .        \tag{BX3}
```

This is uniform by finite regularized continuation and the positive derivative of dilation in the regularized chart at a binary. For $`E<0`$ use the same compact continuation before any much later return.

There is a continuous vector $`V_\infty(a)`$ in the reference axes such that for the normalized motion $`\widetilde X`$ from the actual exit at time zero,

```math
  \widetilde X(u)/u=F V_\infty(a)+o(1)
  \quad \text{if }\ \rho\to0,\quad u\to\infty,\quad
                         \rho^{3/2}u\to0.                      \tag{BX4}
```

The norm of this vector is $`\sqrt{2\sum b_i(a)}`$ in terms of the limiting normalized bindings of (AD9). The motions in (BX4) survive to those times. We include a proof to control long observation intervals and the negative energy side.

Write $`R`$ for normalized size, $`D=R\dot R`$ and $`k=\rho E`$ for normalized energy. For any converging sequence of parameters, follow its zero-energy limit past the minimum to an ordinary point with $`D`$ and $`R`$ as large as desired. The nearby motions reach the same strict bounds. For $`k\ge0`$ both remain increasing. For $`k=-e<0`$ the inequality $`\dot D\ge-2e+\kappa/R`$ keeps $`D`$ increasing up to $`R=\kappa/(4e)`$. If that level is reached, integrate $`d(D^2)/dR=2R\dot D\ge\kappa`$ on the last half of the radial range to get $`D\ge c/\sqrt e`$ there. Since $`\dot D\ge-2e`$, positivity persists for at least $`c' e^{-3/2}`$ additional time. These inequalities pass through isolated binaries by integration. There is no total collision up to the requested time. This argument also gives survival on a fixed small physical interval after the exit uniformly for bounded $`E`$.

If the limiting exit has a bound pair of positive binding, use the strict late escape test following (AD2). It persists under small perturbations including small negative energy, by the same force and energy inequalities. On later tails the exterior velocity has arbitrarily small remaining variation uniformly, while the pair stays bounded. Its limiting exterior velocity thus gives (BX4) after inserting the mass factors and setting the two inner asymptotic velocities equal. At zero energy its mass norm is the indicated square root.

Otherwise fix $`d>0`$. At a sufficiently late ordinary point of the limit all three inner energies exceed $`-d`$. Indeed a lower value would give permanent binding by the same escape test. Use strict slack by first using $`d/2`$. On the nearby motions until the observation all inner energies stay above $`-2d`$, since any downward crossing at $`-d`$ has a bounded pair and large exterior distance and dilation. The strict test there keeps the later loss below $`d/2`$ if the starting thresholds are large enough. In using the test, $`|k|\ll d`$ suffices, and binary crossings use the continuous exterior expression for inner energy. It follows that $`\dot R\le C\sqrt d`$ on these tails. When every gap is at least $`1/d`$, use the energy directly. Otherwise there is a single close pair with separation $`l<1/d`$, exterior speed $`O(\sqrt d)`$ by energy balance, and inner contribution to dilation $`O(\sqrt l)`$ by the same bound on inner kinetic energy as after (AD2), allowing $`|k|+O(1/R)`$ in the energy. Take $`R`$ sufficiently large. This proves (BX4) with zero limiting vector by sending $`d`$ to zero. The two arguments also prove continuity on the zero-energy family and a uniform bound $`|\widetilde X(u)|\le C(1+u)`$ over the indicated time range.

## Reading the limit set

In the regular case $`y=q`$. With $`q`$ fixed, $`\Omega_E`$ is rotation at rate $`\Phi'(E)`$ about the fixed plane normal, expressed in the limiting frame. Let $`j(a)`$ be the spin functional applied to the corresponding unit generator. The set of cluster positions at the exact observation time is

```math
  \left\{\, \big(\Phi'(E)j(a)\big)_+\, F V_\infty(a)
                       : |a|=\eta \,\right\} .                 \tag{BX5}
```

Here $`s_+=\max(s,0)`$. Indeed when $`T\ge t_\rho`$, put $`u=(T-t_\rho)/\rho^{3/2}`$. For bounded $`u`$ the positions are $`O(\rho)`$. For diverging $`u`$ multiply (BX4) by $`\rho u`$ and use (BX2). If $`T<t_\rho`$, the position tends to zero by monotonicity of radius on the final incoming portion and convergence to the reference at every fixed earlier ordinary section. All exit directions are available by construction. Uniformity follows by subsequences.

For constrained zero spin the same proof gives zero, since normalized spin is zero in the limit. For either unrestricted sphere there are escaping directions with **both** signs of $`j(a)`$. Use the planar rotating connection of (AD12) with either sign of angular momentum, followed by the finite strict escape test after (AD13). Transversality for the negative sign follows by reversing the anomaly interval in the test. The connection keeps the prescribed incoming orientation in both cases and the finite passage preserves nonzero spin and its sign. Thus there is a nonzero limit whenever $`\Phi'(E)\ne0`$. Continuity on the connected sphere, including directions of zero spin, proves the interval assertion. This establishes the first two parts of Theorem BX.

## Why the coefficient is usually nonzero

We compute it to leading order near the equilateral shape. This also gives a test of the sign and order of the phase effect. Write $`R`$ for the initial mass radius, $`x=\log(r/R)\le0`$, $`\epsilon=ER/\kappa`$. Use complex Jacobi columns in the initial plane. In a neighborhood of the chosen normalized equilateral representative $`Y_*`$ write

```math
 Y=e^{i\phi}\big(\sqrt{1-|z|^2}\,Y_*+z U_*\big),\qquad
 z=z_1+i z_2 ,
```

with $`U_*`$ a Hermitian unit vector perpendicular to $`Y_*`$. Choose real principal axes in this horizontal plane. For zero spin,

```math
      \Phi-\phi(0)-\mathrm{const}
         =\int_{-\infty}^0 (z_1 z_2'-z_2 z_1')\,dx .          \tag{BX6}
```

Here the constant accounts for the chosen side. This follows by imposing $`\mathop{\mathrm{Im}}\nolimits(Y^*Y')=0`$. It is the local area formula for the [geometric phase](https://arxiv.org/abs/dg-ga/9510005). The induced horizontal metric at zero is Euclidean with no linear term, as follows by projecting the derivative of the displayed section orthogonally off $`iY`$. The stable construction, or its reversal, gives expansions analytic in $`\epsilon,z(0)`$ with all nonconstant shape terms exponentially decaying as $`x\to-\infty`$. In particular one may integrate their derivatives. To see the uniformity, solve the stable integral equations in an exponentially weighted sup norm with rate smaller than the minimum of the shape decay rates and one, and use small complex neighborhoods.

Write $`A_i=z_i(0)`$, $`b_i=\gamma_i-1/2>0`$, $`L(b)=b(b+1/2)`$ and

```math
      d(b)=-b(b+1)/(2b+3/2).
```

The linear shapes are $`z_i=A_i f_i`$ with $`f_i(0)=1`$. The equations are

```math
 (1+\epsilon e^x)f_i''+(1/2+\epsilon e^x)f_i'-L(b_i)f_i=0 .
```

Indeed $`v^2=2(\kappa+ER e^x)`$ to order zero, $`w=vY'`$, and (AD3) gives the equation on each horizontal eigendirection. Thus

```math
     f_i=e^{b_i x}\{1+d(b_i)\epsilon(e^x-1)+O(\epsilon^2)\}.
```

For unequal shape eigenvalues take $`b_1<b_2`$. Differentiating (BX6) at $`\epsilon=0`$ and putting $`s=b_1+b_2`$ gives

```math
  \left.\partial_\epsilon\Phi\right|_0
       = \frac{2[b_1 d(b_2)-b_2 d(b_1)]}{s(s+1)}A_1 A_2
                                      +O(|A|^3).                \tag{BX7}
```

The coefficient is positive because $`d(b)/b`$ increases strictly. The eigenvalues coincide only for equal masses.

For equal masses choose the phase of $`U_*`$ so that the squared gaps divided by their common equilateral value at unit radius are $`1+2\sqrt{1-|z|^2}\mathop{\mathrm{Re}}\nolimits(\omega z)`$, with $`\omega`$ running over the cube roots of unity. Indeed in two equal-mass orthonormal Jacobi columns one can use $`(1,i)/\sqrt2`$ and its conjugate, and the three real pair directions are spaced by $`120`$ degrees up to signs. Hence

```math
         V/\kappa=1+3|z|^2/4-5\mathop{\mathrm{Re}}\nolimits(z^3)/8+O(|z|^4).
```

Put $`b=b_1=b_2`$, $`d=d(b)`$ and $`\Delta_l=L(l)-L(b)`$. Through degree two in the initial complex $`A`$ the shape equation has the same left side as the linear equation with right side $`-15\bar z^2/16`$. Metric corrections are cubic, as is the effect of the quadratic correction to $`v^2`$ multiplying a shape derivative. Thus $`z=A f+\bar A^2 g+O(|A|^3)`$, where, to first order in $`\epsilon`$,

```math
 \begin{split}
  F_1&=e^{bx}(1+d\epsilon e^x),\qquad f=F_1/F_1(0),\\ F_2&=e^{2bx}(1+c\epsilon e^x),\qquad
     g=C[F_2-F_2(0)f]/F_1(0)^2,\\ C&=-15/(16\Delta_{2b}),\qquad
  c=[2d\Delta_{2b}-2b(2b+1)]/\Delta_{2b+1}.
 \end{split}
```

These follow by substitution and the zero boundary value of $`g`$ at $`x=0`$. The integral of $`fg'-gf'`$ is the integral of $`C(F_1F_2'-F_2F_1')/F_1(0)^3`$. Consequently

```math
 \begin{split}
 \left.\partial_\epsilon\Phi\right|_0
   &=C\,\frac{(b+1)(c-2d)}{3b+1}\mathop{\mathrm{Im}}\nolimits(\bar A^3)
                                                   +O(|A|^4),\\ c-2d&=\frac{b^2}{(2b+3/2)\Delta_{2b+1}}>0 .
 \end{split}  \tag{BX8}
```

In particular isotropy at quadratic order does not eliminate the effect.

For the direct launch $`\partial_E\Phi`$ is analytic in placement on each orientation component by the regular graph and the analytic limiting frame, using local angle determinations. For fixed $`E\ge0`$ take $`R`$ sufficiently small to use continuity from $`\epsilon=0`$ at a shape with nonzero coefficient in (BX7) or (BX8). Multiply by $`R/\kappa`$ for the energy derivative. Thus the derivative is not identically zero on either component, by reflection. The [zero set of a nontrivial real analytic function](https://arxiv.org/abs/1512.07276) has measure zero and empty interior. The spatial assertion follows using the initial plane and rotation charts. Homothetic or symmetric fixed-axis direct solutions have constant terminal side orientation as energy changes, by uniqueness and the corresponding symmetry. This proves Theorem BX. $`\square`$
