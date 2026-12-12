# Starting at a triple collision

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../FirstAlignment.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [R · Nearly straight triangles](near_euler.md)
* [S · Isolating possible launches](launch_atlas.md)

</details>

We want to construct actual collapsing launches from a prescribed triangle, including paths that have already passed through one or more collinear configurations when read from ejection. Reversing velocities at an approximate near miss can give a false positive. Instead we solve the equations on the whole infinite tail first, impose the exact endpoint by a finite-dimensional contraction, and only then read the velocities at that endpoint.

We give a chart with a verifiable nonresonance test. The analytic powers need not be rational. This construction is local to a Lagrange shape. It has a checkable domain for two independent angular amplitudes and either sign of the scaled energy. A subsequent integration in log radius needs positive expansion speed and no binary on the part it covers. An ordinary line-up is regular in the chart used for this integration. For background on the use of invariant graph series and residuals see the [parameterization method for invariant manifolds](https://web.mat.upc.edu/xavier.cabre/docs/indi1jour.pdf).

## Coordinates and a polynomial vector field

Write $`M=\sum m_i`$, $`w_{ij}=m_i m_j`$, $`W_*=\sum_{i<j}w_{ij}`$, $`\ell^2=M/W_*`$. Use the mass Jacobi columns

```math
 X=\sqrt\mu(q_1-q_0),\qquad
 Y=\sqrt\nu\left(q_2-\frac{m_0q_0+m_1q_1}{m_0+m_1}\right),
 \qquad \mu=\frac{m_0m_1}{m_0+m_1},\quad
 \nu=\frac{(m_0+m_1)m_2}{M}.
```

Let $`r^2=|X|^2+|Y|^2`$ and $`x=X/r`$, $`y=Y/r`$. For zero angular momentum on the plane use

```math
 S=(n_1,n_2,a)=(|x|^2-|y|^2,\,2x\cdot y,\,2\det(x,y)),\qquad |S|=1 .
```

Here $`a`$ is signed. The unit shape metric is one quarter the round metric on this sphere. For the three relative displacements write $`A_i X+B_i Y`$ and set

```math
 \beta_i=\ell^{-2}((A_i^2-B_i^2)/2,A_i B_i),\qquad c_i=G w_i/\ell.
```

At the equilateral pole of positive area, $`n=p`$ with

```math
 p=(2\mu\ell^2-1,\,2\sqrt{\mu\nu}\ell^2(1/2-m_1/(m_0+m_1))).
```

The normalized squared gaps divided by $`\ell^2`$ are $`1+\beta_i\cdot(n-p)`$. With reciprocal square roots $`D_i`$ define

```math
 V=\sum c_i D_i,\quad \kappa=\sum c_i,\quad
 g=4\nabla_n V=-2\sum_i c_i\beta_i D_i^3 .
```

In particular $`\sum_i c_i\beta_i=0`$, since the weighted sum of the squared gaps is independent of the shape.

With $`dt=r^{3/2}d\tau`$, write $`W=dS/d\tau`$, $`u=1/(\sqrt r\,\dot r)`$, $`k=hr`$ and $`b=t/r^{3/2}`$, where $`t`$ is physical time since ejection. On an expanding part, use $`s=\log(r/r_{\rm ref})`$. In these equations a prime denotes $`d/ds`$. The twelve coordinates $`(S,W,u,D,k,b)`$ satisfy

```math
\begin{split}
 S'&=uW,\qquad
 W'=u\bigl((g,0)-(\langle n,g\rangle+|W|^2)S\bigr)-W/2,\\ u'&=-u^3(|W|^2/8+k),\qquad
 D_i'=-\tfrac12D_i^3\langle\beta_i,S'_{12}\rangle,\\ k'&=k,\qquad b'=u-3b/2 .
\end{split}                                                     \tag{S5}
```

The subscript $`12`$ selects the two disk entries. This follows from (R3) by projection onto the tangent space of the sphere, including the normal acceleration of the sphere. The constraints are $`W\cdot S=0`$, $`u^{-2}=2(V+k)-|W|^2/4`$ and the definitions of $`D_i`$. The time and radial equations include the shape factor $`1/4`$ in the kinetic energy.

## The polynomial part of the collision tail

Write $`\Phi`$ for the right side of (S5). The equilibrium $`Y_0`$ has $`S=(p,\sqrt{1-|p|^2})`$, $`W=0`$, $`u_0=1/\sqrt{2\kappa}`$, all $`D_i=1`$, $`k=0`$ and $`b=2u_0/3`$. In the tangent disk let

```math
 H=\tfrac34\sum_i c_i\beta_i\beta_i^t,\qquad
 K=4u_0^2(\mathrm{Id}-pp^t)H .
```

It has positive eigenvalues $`\rho_i`$ and a basis of real eigenvectors $`e_i`$ since the two factors are positive definite. The angular rates are
$`\lambda_i=-1/4+\sqrt{1/16+\rho_i}`$, $`i=1,2`$; use $`\lambda_3=1`$. The first two modes have disk entry $`e_i`$, third sphere entry $`-p\cdot e_i/a_0`$, $`W`$ equal to that sphere variation times $`\lambda_i/u_0`$, and $`D_j=-\beta_j\cdot e_i/2`$ in variation. All their other entries vanish. The third mode has unit $`k`$ entry, $`u`$ entry $`-u_0^3`$, $`b`$ entry $`-2u_0^3/5`$ and remaining entries zero. Substitution in the derivative of (S5) proves each eigenvector relation.

For $`\alpha\in\mathbb N^3`$ let $`\zeta_\alpha=\alpha\cdot\lambda`$. Construct

```math
 P(z)=\sum_{|\alpha|\le n}P_\alpha z^\alpha
```

with the constant and linear terms just given. At each higher degree solve

```math
 (\zeta_\alpha\mathrm{Id}-D\Phi(Y_0))P_\alpha
           =[z^\alpha]\Phi(P_{<|\alpha|}(z)).                    \tag{S6}
```

All interval pivots must exclude zero. Indeed the only terms depending on the current coefficient in the full right side arise from the linearization at the constant term. The [integer implementation](../../checks/src/pole_series.hpp) takes the proper coefficient splits in each product, solves the interval linear system, then adds the contribution of the current coefficient to every intermediate node by its derivative at the equilibrium. All coefficient, mass and rate enclosures use outward arithmetic. A failure is inconclusive. The construction can encounter resonances for other spectra; it is sufficient for the data tested here.

## The infinite correction and independent amplitude derivatives

Take a polydisk $`|z_i|\le R`$. From the coefficient majorants bound $`\|\Phi(P(z))\|_\infty\le B`$ on this complex set. A bound $`L`$ on the induced infinity norm of $`D\Phi`$ is computed on a small complex polydisk about $`Y_0`$ of radius $`b_0`$. Both bounds follow by polynomial arithmetic about the exact constant value of each node. For example if two factors have constant values $`x,y`$ and perturbation bounds $`e,f`$, the product perturbation is at most $`|x|f+|y|e+ef`$. Its row derivative norm is bounded using the ordinary product rule with factors enlarged by their perturbations.

Fix $`0<r_*<R`$, $`q=r_*/R`$, $`m=(n+1)\min_i\lambda_i`$. Assume $`m>L`$. Put

```math
     \Delta=\frac{B q^{n+1}}{(1-q)(m-L)},\qquad
     \max_j\sum_{1\le|\alpha|\le n}|(P_\alpha)_j|r_*^{|\alpha|}
             +\Delta<b_0.                                      \tag{S7}
```

For $`s\le0`$ evaluate the polynomial at $`z_i e^{\lambda_i s}`$ with $`|z_i|\le r_*`$. Its differential defect has no terms of degree $`\le n`$ by (S6). Apply the ordinary one-variable Cauchy estimate by scaling **all three** inputs together on a complex disk. Since each argument is at most $`r_*e^{s\min\lambda_i}`$, the defect is bounded by $`B q^{n+1}e^{ms}/(1-q)`$. There is no extra multi-index factor in this estimate.

Write the desired curve as this trial plus $`Z(s)`$. Integrate the correction equation

```math
 Z(s)=\int_{-\infty}^s [\Phi(P+Z)-P']\,d\sigma
```

where the polynomial and its derivative in the integrand are evaluated along the scaled arguments at $`\sigma`$. On $`\sup_{s\le0}e^{-ms}\|Z(s)\|_\infty\le\Delta`$ the map takes the ball into itself by (S7) and has Lipschitz constant at most $`L/m<1`$. The unique correction is analytic in the three amplitudes in the open polydisk by uniform convergence of the holomorphic iterates. At $`s=0`$ each component has error at most $`\Delta`$ and its $`z_i`$ derivative has error at most $`\Delta/(r_*-|z_i|)`$ by Cauchy's formula. The same formula works on smaller input boxes using the maximum modulus there. These are bounds for the exact infinite tail.

For real inputs the corrected curve is physical when the small box keeps $`D_i,u`$ and the pole area positive. The equation for $`k`$ gives exactly $`z_3 e^s`$, since (S6) has no higher $`k`$ coefficients and $`m>1`$ in this test. The differences $`D_i^{-2}-1-\beta_i\cdot(n-p)`$ are constant with limit zero. The sphere defects $`A=|S|^2-1`$ and $`C=S\cdot W`$ satisfy

```math
 A'=2u C,\qquad C'=-u(\langle n,g\rangle+|W|^2)A-C/2.
```

Both tend to zero and the coefficient of $`A`$ in the second equation decays exponentially. Integrating first for $`C`$ from $`-\infty`$ with kernel $`e^{-(s-\sigma)/2}`$ and then for $`A`$ bounds the supremum of $`|A|`$ on a sufficiently early tail by less than half itself. Thus both vanish identically. Differentiating the energy constraint now gives zero defect derivative. Finally the bounded solution for $`b`$ is the elapsed clock integral divided by $`r^{3/2}`$. The horizontal lift gives a genuine Newtonian ejection, by (S5) or the zero-spin shape equations. These checks are essential because the polynomial extension also has trajectories off the physical constraint surface.

## A finite certificate at the specified placement

At terminal size $`r_0`$, begin the finite integration a log length $`l>0`$ earlier. Set the three seed amplitudes to

```math
           A_1 e^{-\lambda_1 l},\quad A_2 e^{-\lambda_2 l},\quad
                            hr_0 e^{-l}.
```

The two real numbers $`A_1,A_2`$ are the unknowns. Opposite orientations at the target are separate tests. For a target with $`n_1>0`$, require the second disk entry and signed area at the end of (S5) to be the two prescribed numbers, and verify $`n_1>0`$ there. The sphere equation then fixes the first entry. Write $`F(A)`$ for the two residuals. Compute the center residual at $`A_*`$ by one interval integration. Independently integrate (S5) with two tangent columns over the full parameter square of radius $`\epsilon`$ about this center. The derivative columns start with the chart derivative and the corresponding exponential factors. This encloses $`DF`$ on the whole square. With $`C_*`$ the inverse of the rational midpoint matrix, the test is

```math
         \|C_* F(A_*)\|_\infty+
         \epsilon\sup\|\mathrm{Id}-C_* DF\|_\infty<\epsilon .      \tag{S8}
```

It makes $`A-C_*F(A)`$ a strict contraction into the square. Thus there is exactly one root **in this square**. The [shooting code](../../checks/src/pole_shooting.py) can generate proposals by Newton iteration. The proof uses only (S7), the residual integrations and (S8).

For readout, align the endpoint and reverse the sign of $`W_3`$ if the endpoint needs reflection. With $`\mathcal L=DS(x,y)/2`$ the horizontal normalized velocity is $`\mathcal L^t W/2`$, since $`\mathcal L\mathcal L^t=\mathrm{Id}`$ on the unit sphere and the kernel corresponds to rotation. Add $`(x,y)/u`$ to this vector, divide by $`\sqrt{r_0}`$, invert the Jacobi coordinates at zero center velocity, and reverse the velocities. The time to collapse is $`b r_0^{3/2}`$.
