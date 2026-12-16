# Sensitivity where two launches merge

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [K · How the number of launches changes](collapse_count.md)
* [O · Evaluating at a possible final instant](endpoint_evaluation.md)
* [S · Isolating possible launches](launch_atlas.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AN · Probabilities when collapse velocities merge](singular_tails.md)
* [AR · Rotation at zero angular momentum](geometric_phase.md)
* [BX · Changing only the starting velocities](endpoint_phase.md)

</details>

Use the regularized Newtonian conventions and the local coordinates of (BX2). At a fold, two collapsing velocities merge. The direction of the final triangle and the time of arrival can vary to first order even when the initial position varies only to second order. We show that this makes a difference measurable at the nominal collision time.

## Statement

Take a noncollinear starting placement $`q_*`$, a fixed energy $`E`$, a collapsing velocity $`p_*`$, time $`T_*`$ to the first total collision, and velocities near $`p_*`$ at exactly $`q_*,E`$. Keep the center fixed. Assume a fold of the projection of the local collapse manifold to placements. In (BX2) this means $`B`$ is one-dimensional, with scalar momentum $`\lambda`$. Use $`\lambda=0`$ at the reference, translating its origin. At fixed $`\xi=q_{*,A}`$ the four conditions are

```math
       Q_\lambda=0,\quad Q_{\lambda\lambda}\ne0,\quad
                       T_\lambda\ne0,\qquad \Phi_\lambda\ne0 .    \tag{BY1}
```

Here the first two tests describe the fold and the other two describe the time and limiting angle. The derivative of the frame along the kernel is in the fixed plane since the placement is stationary to first order. The nonvanishing conditions are independent of the choice of coordinate on the kernel. The velocity sphere must have positive radius. Let $`\delta=|p-p_*|`$ and write $`M`$ for the local minimum size near $`T_*`$, which for $`E\ge0`$ is the global minimum.

**Proposed theorem BY.** There are folds satisfying (BY1), including at scalene placements and fully unequal masses. They occur for any specified sign and value of the energy, with a suitable choice of size. For every such fold the following hold.

1. For sufficiently small $`\delta>0`$ the motion survives beyond $`T_*`$. At fixed exact placement and energy, with angular momentum free in the plane or space,

```math
  M\ge c\delta^4,\qquad
                 \max_{|p-p_*|=\delta} r(T_*)\asymp \delta^{-1}. \tag{BY2}
```

The large values can occur with $`M\asymp\delta^4`$. The maximum is on the specified velocity sphere.
2. For a continuous velocity density positive there, supported in a sufficiently small neighborhood, there are positive finite constants $`C_M,C_T`$ such that

```math
 \begin{aligned}
       \Pr(M\le m)&\sim C_M m^\alpha &&(m\downarrow0),\\ \Pr(r(T_*)>D)&\sim C_T D^{-4\alpha} &&(D\to\infty),\\ \alpha&=\gamma_1+\gamma_2+j/2-1/4 . &&
 \end{aligned}                                                   \tag{BY3}
```

Here $`j=1`$ in the plane or $`3`$ in space, with the exponents of (AD1). In particular these tails occur even though all the initial speeds are bounded.
3. With **zero** angular momentum at the same fold, if $`\gamma_1>1`$ the positions converge to the collision point, with

```math
                       r(T_*)=O(\delta^{1-1/\gamma_1}).         \tag{BY4}
```

At equal masses this power is attained along a sequence.

The assertions use continuous position at an isolated binary. Replacing the exact launch by rounded decimal components can change both conserved quantities.

## Keeping the starting positions fixed

For a planar fold, the spatial graph is obtained by also varying the plane by rotations. Zero spin forces any full-rank collapsing start to have velocities in the initial plane. Local plane parameters give two additional independent placement directions with smooth inverse. The kernel, fold order and the nonzero rates in (BY1) therefore carry over.

Use the exit sphere $`|a|=\eta`$ and write

```math
          b=Q_{\lambda\lambda}/2,\quad c=T_\lambda,\quad
          f(a)=J(a)[\Omega_\lambda]=\Phi_\lambda j(a)
```

at the reference, where $`j(a)`$ denotes signed normalized spin along the plane normal as in (BX5). At fixed placement we have one scalar equation for $`\lambda`$,

```math
   Q_\rho(\lambda,a)-Q(0)
     = b\lambda^2+O(|\lambda|^3)
          -\sqrt\rho\,[f(a)+O(|\lambda|)+o(1)]=0.              \tag{BY5}
```

We suppress the fixed parameters $`\xi,E`$. In particular $`|\lambda|\le C\rho^{1/4}`$. By (BX2), $`\delta\le C(|\lambda|+\sqrt\rho)`$, so (BX3) gives the bound for $`M`$. Only the reference itself can lie on the local collapse graph. For all the other sufficiently close velocities, (BX4) gives survival through the observation, also when $`E<0`$. If $`T_*\ge t_\rho`$, the uniform growth bound in that proof gives

```math
 r(T_*)\le C(\rho+|T_*-t_\rho|/\sqrt\rho)
                      \le C'(1+\rho^{-1/4}).
```

Otherwise the monotone incoming bound suffices. This gives the upper half of (BY2).

Put $`\lambda=\rho^{1/4}z`$. Divide (BY5) by $`\sqrt\rho`$ and let $`\rho\downarrow0`$. On bounded $`z`$ the equation tends in $`C^1`$ to

```math
                              bz^2=f(a).                        \tag{BY6}
```

Take an escaping direction with $`f(a)/b>0`$, possible by the two signs in the proof of BX. There are two simple roots with opposite signs. They persist for all sufficiently small $`\rho`$ by the implicit function theorem and convergence in $`C^1`$. On the side with $`-cz>0`$, $`T_*-t_\rho\sim -cz\rho^{1/4}`$, with $`z`$ the limiting root. More generally for any converging sequence on these rescaled solution sets,

```math
         \rho^{1/4}X(T_*)\ \longrightarrow\ (-cz)_+ F V_\infty(a) .                  \tag{BY7}
```

For positive time after exit this follows from (BX4), using the linear growth bound for a vanishing coefficient. Before exit the incoming positions are bounded. On the chosen branch $`\delta\asymp\rho^{1/4}`$ since $`p_B`$ is itself the shifting coordinate. The branch is continuous down to zero and visits every sufficiently small $`\delta>0`$. This proves sharpness in (BY2).

## A probability calculation on the exact fiber

We supply the details of conditioning on a placement, since the singularity of the placement projection precludes ordinary uniform division by its determinant. First use volume $`dq`$ times the area element on the sphere of momenta at $`(q,E)`$. Include a continuous density positive at the reference, extending the prescribed density locally in $`q`$. The positive kinetic radius makes this a positive continuous density in smooth coordinates. Use $`(\xi,\lambda,h(0))`$ as initial coordinates. With $`S=\log(r_0/\rho)`$, (AD7) and (AD8) give this volume in $`(\xi,\lambda,S,a)`$,

```math
   \rho^\Lambda [g(\xi,\lambda,a)+o(1)]\,
                        d\xi\,d\lambda\,dS\,dA(a),\qquad
                         \Lambda=\gamma_1+\gamma_2+j/2 .
```

Here $`g`$ is continuous and strictly positive near the reference parameters for every $`a`$ on the exit sphere. Indeed for fixed $`(\xi,\lambda)`$ the entrance is the same type of small-slope graph as in (AD5), and all the determinant and slope estimates there are uniform with these parameters, including for $`k<0`$. At the exit the radial speed of the mismatch across the sphere is strictly positive. Changes of $`h(0)`$ with the other coordinates do not alter the determinant in this triangular change of variables.

Now restrict $`q_A=\xi`$ to its fixed value, and divide out the volume element for $`q_B`$. The substitution for $`\lambda`$ contributes $`\rho^{1/4}`$. The substitution for $`q_B`$ using the left side of (BY5) divided by $`\sqrt\rho`$ contributes $`\rho^{-1/2}`$. This leaves

```math
              \rho^{\Lambda-1/4}\,\frac{|d\rho|}{\rho}\,
                                  d\mu_\rho(z,a) .
```

The measures $`\mu_\rho`$ have uniformly bounded mass, and tend to the positive smooth-volume density with continuous weight $`g(\xi,0,a)`$ on (BY6) divided by the norm of the gradient of $`bz^2-f(a)`$ in the product metric. For precision, the zero set is contained in a fixed compact $`z`$ interval with slack. Where $`z\ne0`$ use $`z`$ as the variable to eliminate. At zero one has $`f(a)=0`$, and the derivative of $`f`$ on the sphere is nonzero there. Indeed $`J`$ on the unstable manifold has surjective derivative onto spin at zero by the free vertical modes and full rank. Thus $`f`$ is a nonzero linear form plus a quadratic remainder near the origin, which proves transversality on a sufficiently small sphere. Finitely many implicit-function charts with a partition of unity now give the asserted measures and convergence by the change of variables formula. This proves the restriction at the **specified** placement, by local smooth changes of variables before insertion of the density.

For the minimum substitute $`\rho=m u`$ and use (BX3). For the position tail substitute $`\rho=D^{-4}u`$ and use (BY7). In both cases $`u`$ has a uniform upper bound on the event and $`u^{\alpha-1}du`$ is integrable at zero. In the limiting integral the upper cutoffs are respectively $`1/m(a)`$ with $`m(a)`$ as in (BX3), and $`[(-cz)_+ |V_\infty(a)|]^4`$. Each boundary has measure zero in $`u`$. This proves (BY3) by dominated convergence, including strict positivity by the open set of escaping directions with either prescribed spin sign. Away from the local reference in a sufficiently small closed neighborhood there is a positive minimum and bounded positions by compactness and survival.

## Zero spin

With zero spin use just the two horizontal modes. On a fixed late section the analytic mismatch on the two-dimensional velocity sphere has an ordinary fold at the origin. More explicitly, one component has nonzero differential. Eliminate it as one coordinate and use the nonzero second derivative of the other in the remaining direction. Its zero set in the larger space of placements and momenta is the transverse graph defining the same projection fold. The nonzero second derivative follows also by differentiating that graph twice along its kernel, since the missing direction in the equations is supplied by the normal placement variable. Thus the mismatch norm is bounded below by $`c\delta^2`$ and above by $`C\delta`$. By the growth proof of (AD11),

```math
                 c\delta^{2/\gamma_1}\le\rho
                                  \le C\delta^{1/\gamma_2}.
```

In (BX2), $`|T_*-t_\rho|\le C(\delta+\sqrt\rho)`$ alone is insufficient. Use instead the $`h`$ growth estimate with lower rate $`\gamma_1`$. On $`0\le s\le S`$ it gives $`|h(s)|\le C e^{-\gamma_1(S-s)}`$, by the integrated error bound in (AD6). Compare the time with the exact collapse on the graph at the same $`(\xi,\lambda)`$, working in the zero-spin problem. The entrance and prefix changes are $`O(e^{-\gamma_1 S})`$ by analyticity. Contraction of the stable equation gives the same pointwise bound $`C e^{-\gamma_1(S-s)}`$ for its difference from the reference graph motion. The clock integral with weight $`e^{-3s/2}`$ costs $`O(e^{-\gamma_1 S})`$ since $`\gamma_1<3/2`$. Here this entrance error is also $`O(\delta)`$ by the following direct estimate. The forward bound $`|h(s)|\le C\delta e^{\gamma_2 s}`$ gives a time change $`O(\delta)`$ by the same comparison, and the missing tail $`O(\rho^{3/2})`$ is $`O(\delta)`$. In this comparison use the fixed initial mismatch and the stable entrance coordinates at the same position on the local collapse chart. Equivalently apply the Lipschitz estimate of AM on the final Lagrange leg. Thus $`|T_*-t_\rho|\le C\delta`$. Before exit $`r(T_*)^{3/2}\le\rho^{3/2}+C\delta`$, using bounded $`v`$. After exit $`r(T_*)\le C(\rho+\delta/\sqrt\rho)`$. This proves (BY4).

At equal masses write $`\gamma=\gamma_1=\gamma_2`$. The zero-spin unstable scaling in (AN5) is scalar multiplication. In entry amplitude coordinates the fold gives a half-plane of limiting accessible amplitudes, by scaling the kernel velocity as $`e^{-\gamma S/2}`$ and the independent transverse coordinate as $`e^{-\gamma S}`$. In detail, take a smooth coordinate $`l`$ along the kernel with $`dl`$ nonzero there, and a second coordinate $`d`$ equal to one amplitude. After a fixed linear shear the other amplitude is $`c_1 l^2+O(|l|^3+|ld|+d^2)`$ with $`c_1\ne0`$. Either sign of $`l`$ realizes any fixed point in the open scaled half-plane. There is an escaping direction there by the three rotated open sets in the proof of (AN3), which cannot all be in the opposite closed half-plane. Cut at $`s=S`$ with this fixed small scaled amplitude, using the compact amplitude limit in (AN5) and the passage following it. The same estimates apply at this cut, whose limiting mismatch is nonzero. The error in $`t_\rho`$ relative to the comparison collapse at the same mixed coordinates is $`O(e^{-\gamma S})`$, by the preceding backward estimate. The change of the comparison time is instead of order $`e^{-\gamma S/2}`$ with opposite signs, by $`T_\lambda\ne0`$ and the nonzero projection of the kernel on $`\lambda`$. Choose the earlier side. Now (BX4) gives $`r(T_*)\asymp\delta^{1-1/\gamma}`$.

## An actual family of such folds

Use equal masses at zero energy. Work in the ejection direction, with final size one by similarity. Use the meridian motion starting from the upper pole in (K4) and its **first** turn after crossing the equator. It has no binary and the turn is ordinary. Parameters on the ejection surface modulo rotation at fixed final size are longitude $`\psi`$ at the pole and stage $`s`$ along the motion. Use a small common initial latitude, fixing scale there, and $`s`$ equal to log radius before the final similarity. Denote the resulting shape by $`n(s,\psi)`$ on the oriented unit sphere, with the meridian at $`\psi=0`$. From (K5), the component of $`n_\psi`$ transverse to the meridian is strictly positive and strictly increasing there. In fact the integrating factor in (K5) makes the derivative strictly positive. Using $`s`$ instead of $`\tau`$ is legitimate since $`v>0`$. At the turn $`n_s=0`$ and $`n_{ss}`$ is a nonzero meridian tangent.

Thus this is an ordinary fold with kernel along $`s`$. The time at unit size is the actual ejection time divided by $`r^{3/2}`$. Its derivative along $`s`$ at that fold is strictly negative. Indeed the time at unit size equals

```math
             \int_{-\infty}^s e^{3(u-s)/2}\frac{du}{v(u)},
```

whose derivative is $`1/v(s)`$ minus $`3/2`$ times the integral, strictly negative because $`v`$ increases strictly. This proves the time test.

Continue the fold to small $`\psi\ne0`$ by the implicit function theorem on the shape Jacobian. At these nearby folds $`n_s\ne0`$. To see it, differentiate its transverse component along the fold at zero. The result is the positive derivative in $`s`$ of the transverse variation above, since the meridian has identically zero transverse component. The kernel $`K`$ therefore has $`d\psi(K)\ne0`$. The angle derivative along this kernel after aligning the endpoint is, up to sign,

```math
        \frac{d\psi(K)}{2}
          \int_{-\infty}^s \mathop{\mathrm{area}}\nolimits
                                (n_\psi(u,\psi),n_u(u,\psi))\,du .\tag{BY8}
```

For this identity use the horizontal lift at zero spin, whose connection curvature is half the oriented unit area form as computed in Theorem AR. The endpoint derivative in shape is zero along $`K`$, and the pole is fixed. Hence the endpoint terms vanish in the variation of the connection integral. The lower tail converges uniformly with parameter derivatives by the stable chart. At $`\psi=0`$ the integrand has strict constant sign on the whole open interval, since the meridian moves monotonically to this first turn and (K5) has positive transverse variation. In particular the integral stays nonzero on nearby folds. This proves the angle test at small nonzero $`\psi`$. There the shapes are scalene, since the original turn is away from the pole, has unequal base and legs and the transverse component changes to first order.

The two nonzero rates and the fold condition persist under small changes of masses and of either energy sign. Indeed the collapse manifold and its frame and time are smooth in these parameters by the section construction, the kernel has constant dimension along the continued fold, and the derivative of the projection Jacobian in its kernel direction stays nonzero. Choose three distinct nearby masses. Similarity then allows any prescribed energy of the chosen sign. These are examples at specially chosen placements, with no assertion that folds occupy an open set of placements for fixed physical parameters. This finishes the proof of Theorem BY. $`\square`$

One implication concerns the use of exact real input data. Even with placement, energy, masses, center motion and the exact deadline fixed in advance, unrestricted computation of the positions there on the promise of survival up to and including the deadline can require one $`\mathrm{LPO}`$ decision, as in Theorem O. Indeed take a computable fold satisfying (BY1). One can choose it by following the computable meridian chart of Theorem S, isolating the simple first turn and continuing the fold to a sufficiently small computable nonzero longitude. The strict tests above can be recognized by intervals and convergent tail bounds. The implicit placements, velocity and deadline are computable. At fixed placement and energy search a dense computable list of velocities for one within $`2^{-n}`$ of the fold that survives strictly and has $`r(T_*)>2`$. This terminates by (BY2) and openness. Use this velocity for a first nonzero bit at position $`n`$, and use the fold itself for the all-zero stream. This is a computable name construction. A position answer separates the two cases. The upper procedure needs only the strict-survival question.
