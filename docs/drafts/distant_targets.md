# Sending a target to infinity

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [H · Positive energy without a lineup](escape_rays.md)

</details>

Prescribe the starting triangle and the centered energy $`h\ge0`$. Let the desired final triangle move farther and farther away in **size**, retaining the labels but leaving its spatial orientation free. At each finite destination take the unique zero-spin launch without an earlier line-up (Theorem G.1). We determine the limits of these launch rules **as functions of the starting triangle**.

This question differs from classifying individual escaping rays. A pair may be very close relative to the size of the final triangle and still have an appreciable effect on the choice of ray. In particular there are limits which cannot be obtained by taking the destinations along any one ray.

Use the closed cone $`\mathcal C`$ of two by two positive semidefinite mass Gram matrices and the distance

```math
          d_h(A,B)=\inf_{T>0}\big(W_T(A,B)+hT\big).
```

The value at equal arguments is zero. The subscript on the distance is an energy. Write $`r(A)=\sqrt{\mathop{\mathrm{tr}}\nolimits A}`$. A **horofunction** is a locally uniform limit of

```math
       F_B(A)=d_h(A,B)-d_h(0,B),\qquad r(B)\longrightarrow\infty.
```

Use **ray limit** for the normalized Busemann function obtained by moving $`B`$ along a single minimizing Gram ray of energy $`h`$, with any start. Such limits exist by triangle inequality, since the action plus $`h`$ times duration is distance along the ray.

The use of free endpoint rotations matters. For the ordinary placement problem see [Maderna and Venturelli on hyperbolic Busemann functions](https://arxiv.org/abs/2410.23164), [Yang and Zhang on stability of geodesic-ray data and horofunctions](https://arxiv.org/abs/2604.18082), [Yang and Zhang on strong stable manifolds of parabolic rays](https://arxiv.org/abs/2610.14972), and [Berti, Polimeni and Terracini on expansive motions](https://arxiv.org/abs/2604.14948). The assertions here concern the **quotient by orthogonal transformations**, in physical dimension at least two. Equality of normalized functions is on this quotient. We distinguish ray limits from general limits, without assuming these two classes coincide.

## Compactness and recovery of the launch

Distance is symmetric by reversal, and the triangle inequality follows by aligning the adjoining endpoints. The bound $`U\ge\kappa/r`$ gives

```math
   d_h(A,B)\ \ge\ 2\sqrt{2\kappa}\,|\sqrt{r(A)}-\sqrt{r(B)}| .
```

It follows by integrating $`\sqrt{2\kappa/r}\,|\dot r|`$. Within a bounded ball the action likewise bounds the length of a lift below by a positive multiple of the Euclidean length. This proves separation of distinct endpoint orbits even if paths are allowed to leave a larger ball. Short connectors as in (G2) and the continuous square-root representatives show that ordinary convergence implies convergence in distance. The distance is proper and induces the cone topology. The functions $`F_B`$ are equicontinuous, bounded on compact sets and zero at zero. Every escaping sequence of destinations admits a subsequence giving a horofunction.

Every horofunction $`F`$ is convex in the three Gram entries. Indeed $`d_h(A,B)^4`$ is convex in $`A`$ by Theorem G.1. Subtract $`d_h(0,B)^4`$ and divide by $`4d_h(0,B)^3`$. This gives the same locally uniform limit. Also $`F`$ is 1-Lipschitz in distance. Say that a ray $`X`$ **calibrates** $`F`$ if, writing $`H_X=X^tX`$,

```math
          F(H_X(u))-F(H_X(v))
             =\int_u^v(K_X+U_X+h)\,dt\qquad(0\le u < v).             \tag{W1}
```

There is such a ray from every $`A`$. Indeed choose the finite minimizing arcs to the sequence defining $`F`$. Their physical durations tend to infinity. To see this, (G2) and $`K=h+U`$ imply

```math
     \|X(t)-X(0)\|\le \sqrt{2h}\,t+C t^{2/3}
```

by Cauchy–Schwarz. The same action estimates give uniform convergence on compact time intervals along a subsequence. Every limiting prefix minimizes by continuity of the finite value and lower semicontinuity, and the distance identity passes to the limit. The interior is regular and convergence there includes velocities, by bounded forces on shorter compact intervals. This also holds at a nonsingular fixed start. The argument allows varying initial Grams converging to $`A`$. Conversely (W1) for an ordinary motion forces its prefixes to minimize and to have energy $`h`$ by time variation.

Every $`F`$ is continuously differentiable on the positive definite cone, and there the calibrated launch is unique. In fact for a fixed starting placement $`X_0`$ it is

```math
              \dot X(0)=X_0 P_0,\qquad P_0=-2\nabla F(A),         \tag{W2}
```

using the trace pairing. To see this, vary a short ordinary prefix of a calibrating ray at its start while keeping its other end fixed. Local smooth lifts of the varying initial Gram are available. By the Lipschitz bound the varied action plus the value of $`F`$ at the other end is an upper test for $`F`$ at $`A`$. Its first derivative is $`-\mathop{\mathrm{tr}}\nolimits(P_0\,dA)/2`$ by first variation and symmetry of $`P_0`$. A convex function with such an upper test is differentiable there. Continuity of the gradient also follows by prefix compactness and uniqueness. In particular the finite launching velocities converge locally uniformly in noncollinear starts, on choosing continuous local representatives for the initial placement. Equal launch rules on the positive cone give equal normalized functions by integration and continuity.

Here are two useful restrictions on rays calibrating the same function. For any two of them write $`\overline H=(H_X+H_Y)/2`$, and write $`V(H)=U(X)`$ when $`H=X^tX`$. Stacking the lifts as in Theorem G gives

```math
 \begin{split}
  \int_0^\infty \left[\tfrac12 V(H_X)+\tfrac12 V(H_Y)-V(\overline H)\right]dt
     &\le \tfrac12 F(H_X(0))+\tfrac12 F(H_Y(0))-F(\overline H(0)).
 \end{split}                                                       \tag{W3}
```

Indeed compare the stack on each finite interval with the difference of $`F`$ at its ends. The omitted terminal Jensen gap is nonnegative. In particular the calibrated Gram ray is unique even from a singular start. At positive energy all such rays have the same limiting velocity Gram. Otherwise some labelled relative limiting speeds differ and the corresponding Jensen gap has a positive lower bound times $`1/t`$ on a tail. This includes a vanishing limiting speed, by homogeneity and divergence at zero. Similarly at zero energy all calibrated rays have the same central Gram limit, by a lower bound times $`t^{-2/3}`$.

For two full-rank rays from the **same initial Gram**, write $`P_X=X^{-1}\dot X`$ in an orthonormal frame of their respective fixed planes. They need not calibrate the same function. Then

```math
 \begin{aligned}
  \mathcal B &= \mathop{\mathrm{tr}}\nolimits\big((P_X-P_Y)(H_X-H_Y)\big),\\ \dot{\mathcal B}
    &=\mathop{\mathrm{tr}}\nolimits\big((P_X-P_Y)^2(H_X+H_Y)\big)
     -\mathop{\mathrm{tr}}\nolimits\big((L_X-L_Y)(H_X-H_Y)\big)\ \ge0.
 \end{aligned} \tag{W4}
```

Differentiate using $`\dot P=-P^2-L`$ and $`\dot H=HP+PH`$. The last term is nonnegative by strict convexity of $`V`$, since $`\nabla V=-L/2`$. For a common positive definite start $`\mathcal B(0)=0`$. Thus for distinct trajectories it is bounded below by a strictly positive number at all sufficiently late times.

## The positive-energy boundary

Fix $`h>0`$. Use mass-orthonormal Jacobi columns $`x`$ for one inner pair and $`y`$ for the outer displacement. The inner potential is $`k/|x|`$ with this normalization. For masses $`m_i,m_j`$ and reduced mass $`\mu`$ this means

```math
    x=\sqrt\mu\,(q_i-q_j),\qquad
    k=Gm_i m_j\sqrt\mu .
```

Take $`y`$ pointing from their center to the third mass with the mass metric normalization. Write $`\theta=\angle(y,x)`$ in $`[0,\pi]`$. Angle limits at infinity and terminal angles below are measured in these coordinates.

**Theorem W.** The following list parametrizes the horofunctions at positive energy without duplication. It gives tests for convergence of moving finite targets and the limiting launch rule at every noncollinear starting triangle.

* If the normalized terminal Gram tends to a shape with all three gaps positive, take the escape of Theorem H with this limiting shape of velocities and total squared speed $`2h`$. This includes ordinary collinear limits.
* At a binary shape, let $`d`$ be the limit of the actual terminal inner length $`|x|`$, in $`[0,\infty]`$. For $`d>0`$ also give the limiting terminal angle $`\theta_b`$. At $`d=\infty`$ use the tied escape of Theorem H with $`\theta_\infty=\theta_b`$.
* For $`0\le d<\infty`$, use the unique tied escape satisfying

```math
  \ell_\infty
       =\sqrt{2kd}\,\sin\big((\theta_b-\theta_\infty)/2\big),
     \qquad 0<\theta_\infty<\pi .                                  \tag{W5}
```

Here $`\ell_\infty`$ is the limiting **signed** inner angular momentum in the oriented initial plane chosen so that the angle from $`y`$ to $`x`$ is positive. At $`d=0`$ the right side is zero and no terminal angle is needed.

The limiting normalized Gram, $`d`$ in the tied case, and the angle when needed are necessary as well as sufficient for convergence. **Exactly the finite-$`d`$ additions are not ray limits.** The whole boundary is a closed disk. It is obtained from the disk of Theorem H.1 by attaching a closed half disk along each of the three tied intervals, by its semicircular edge. The ray limits form the original disk.

## Proof of the terminal condition

For any sequence defining a horofunction, lift the finite minimizing segments $`X_n`$ from a fixed noncollinear start, and use time $`0\le t\le T_n`$. We can work in the same oriented plane. For all these arcs (G2) yields

```math
         X_n(t)=X_0+t V_n+O(t^{2/3}),\qquad
       V_n=\frac{X_n(T_n)-X_0}{T_n},\qquad
       \|V_n\|^2=2h+O(T_n^{-2/3}).                                 \tag{W6}
```

The first estimate follows by comparing mean velocities on $`[0,t]`$ and $`[0,T_n]`$ by dyadic doubling. For the second use (G2) on the entire arc and the energy identity. A limiting launch therefore has limiting velocity equal to the limit of $`V_n`$ along any convergent subsequence. Its Gram is prescribed by the limiting normalized terminal Gram. Theorem H settles the case without a tie.

In the tied case put $`\nu_n=|(V_n)_x|\to0`$, $`r=|x|`$, $`\ell=\det(x,\dot x)`$ and

```math
    \mathbf e=\frac{\dot x\times(x\times\dot x)}{k}-\frac{x}{r}
```

on the ordinary part of each arc, embedding the plane in three dimensions for this formula. Let $`A>0`$ be fixed. For $`t`$ sufficiently large and
$`t\le\min(T_n,A\nu_n^{-3})`$, with the latter cutoff infinite at $`\nu_n=0`$, (W6) gives $`r\le C_A t^{2/3}`$, $`|y|\ge c t`$. The equations and the energy then give

```math
 \begin{gathered}
     \ddot x=-kx/r^3+f,\qquad |f|\le C r/t^3,\qquad
         |\dot x|\le C(1+r^{-1/2}),\\ |\dot\ell|\le C_A t^{-5/3},\qquad
     |\dot{\mathbf e}|\le C_A t^{-5/3},\qquad
     \frac{x}{r}\cdot\mathbf e=\ell^2/(kr)-1 .
 \end{gathered} \tag{W7}
```

For the eccentricity estimate first integrate the torque from a fixed ordinary time to bound $`\ell`$. Differentiating the formula for $`\mathbf e`$ cancels the Kepler terms and costs at most $`|f|(|\ell|+r|\dot x|)/k`$. In particular the bounds require no lower bound on $`r`$. Also $`\det(y,\dot y)=-\ell`$, so the angle of $`y`$ has derivative $`O_A(t^{-2})`$.

On the limiting tied ray, $`\ell\to\ell_\infty`$ and $`\mathbf e\to-e`$ for $`e`$ the limiting unit direction of $`x`$, since $`\dot x\to0`$ by the tied estimates of H. Hence at any times tending to infinity in the indicated ranges, $`\ell,\mathbf e`$ and the direction of $`y`$ converge to these same limits. Indeed integrate (W7) starting from a fixed large time, pass to the limit there and then increase that time. This argument also works by one-sided limits at a terminal binary, where $`\ell`$ tends to zero.

If $`d`$ is finite then $`\nu_n=O(1/T_n)`$ and the estimates apply to the end. For $`d=0`$ they give $`\ell_\infty=0`$ by the speed bound. For $`d>0`$ the scalar identity in (W7) gives the square of (W5). The sign follows from

```math
                 \dot\theta=\ell(1/r^2+1/|y|^2).
```

When $`\ell_\infty\ne0`$ this has a fixed sign on the late segments, and the angles stay inside $`(0,\pi)`$ until the endpoint. If $`\ell_\infty=0`$, the squared equation already suffices.

If $`d=\infty`$ and $`T_n\nu_n^3`$ stays bounded, (W7) at the end forces the angle limit to equal $`\theta_\infty`$. On a subsequence with $`T_n\nu_n^3\to\infty`$ apply (W7) at $`t=A\nu_n^{-3}`$ instead. By (W6), for large fixed $`A`$ the direction of $`x`$ there differs from the terminal one by $`O(A^{-1/3})+o(1)`$, with a constant independent of $`A`$, since the displacement $`t\nu_n`$ dominates $`O(t^{2/3})`$. The length tends to infinity. Thus (W7) gives the same conclusion upon sending $`A`$ to infinity. These alternatives cover all subsequences.

## Selection and distinction of the launch rules

For a tied ray from a full-rank start, at $`\theta_\infty=0`$ one must have $`\ell_\infty<0`$, and at $`\theta_\infty=\pi`$ one must have $`\ell_\infty>0`$. The weak signs follow from the angular equation. For strictness the exterior torque has the stronger bound $`|\dot\ell|\le C r^2 |y|^{-3}|\sin\theta|`$. Indeed it is a constant multiple of $`\det(x,y)`$ times the difference of the two inverse cubed outer distances, whose absolute value is $`O(r/|y|^4)`$. If $`\ell_\infty=0`$ at one of these angles and $`D(t)=\sup_{u\ge t}|\theta(u)-\theta_\infty|`$, integration gives $`|\ell(u)|\le C D(t) u^{-2/3}`$ for $`u\ge t`$. By $`r\asymp t^{2/3}`$ the angular equation then gives $`D(t)\le C D(t)/t`$. This would force collinearity. Thus neither endpoint angle satisfies (W5).

For interior limiting angles the map

```math
                     \theta_\infty\longmapsto
                        \frac{\ell_\infty}{\sin\theta_\infty}
                                                                    \tag{W8}
```

at a fixed noncollinear start is strictly increasing. Here each angle is assigned its unique tied ray by Theorem H. To prove the assertion write $`v=\sqrt{2h}`$, $`\beta=(9k/2)^{1/3}`$ and let the subscripts 1 and 2 refer to $`x,y`$. The estimates of H give

```math
 \begin{gathered}
    r=\beta t^{2/3}+O(1),\quad \dot r=\tfrac23\beta t^{-1/3}+O(t^{-1}),
     \quad |y|=vt+O(\log t),\quad (|y|)^{\displaystyle\cdot}=v+O(t^{-1}),\\ (H_X)_{12}/t^{5/3}\to \beta v\cos\theta_\infty,\qquad
    (P_X)_{12}t^{5/3}\to-\frac{\ell_\infty}{\beta v\sin\theta_\infty}.
 \end{gathered}
```

The last identity uses $`\ell=P_{12}\det(x,y)`$. Since $`P_{11}=\dot r/r-P_{12}H_{12}/r^2`$ and similarly for $`P_{22}`$, the diagonal entries are $`2/(3t)+O(t^{-4/3})`$ and $`1/t+O(t^{-2}\log t)`$ respectively. For two rays the differences of the diagonal Gram entries are $`O(t^{2/3})`$ and $`O(t\log t)`$. Thus the limiting value in (W4) is minus twice the product of the differences of (W8) and $`\cos\theta_\infty`$. It is strictly positive for different angles. This proves (W8).

Dividing the right side of (W5) by $`\sin\theta_\infty`$ gives

```math
       \sqrt{2kd}
       \left(\frac{\sin(\theta_b/2)}{2\sin(\theta_\infty/2)}
               -\frac{\cos(\theta_b/2)}{2\cos(\theta_\infty/2)}\right),
```

which is nonincreasing. This proves uniqueness and the existence follows by taking finite destinations with those data. Hence (W2) gives a common limit function for all sequences with the specified parameters.

Different finite specifications really can be distinguished by varying the start. To see this fix $`0<\psi<\pi`$ and choose a starting triangle with
$`|x(0)|=s^{2/3}`$, $`|y(0)|=s`$ and angle $`\psi`$, sending $`s\to\infty`$. For a fixed finite specification, (W5) bounds $`|\ell_\infty|`$ independently of $`s`$. The associated rays satisfy

```math
                       r(t)\le C(s+t)^{2/3},\qquad |y(t)|\ge c(s+t).
```

Indeed (W6) on a ray has the limiting velocity in place of $`V_n`$ and a uniform error by (G2). Also $`\|X(t)\|\ge\|X(0)\|`$ by $`P_X\succ0`$ on an infinite ray. The latter bound handles $`0\le t\le C_0s`$ and the former handles $`t\ge C_0s`$ with $`C_0`$ large. Integrating the torque from infinity now bounds $`\ell`$ uniformly, and (W7) with $`s+t`$ in place of $`t`$ gives $`\mathbf e(0)=-e+o(1)`$. The scalar identity forces $`x(0)/|x(0)|`$ to approach $`e`$. The angle change of $`y`$ is $`O(1/s)`$. Hence $`\theta_\infty\to\psi`$.

If two finite specifications gave the same launch rule, (W5) would consequently give the same right side as a function of every $`\psi`$. Its two coefficients recover $`\sqrt d\,\sin(\theta_b/2)`$ and $`\sqrt d\,\cos(\theta_b/2)`$. This gives exactly the stated identification at $`d=0`$. Likewise a finite specification cannot give one fixed limiting angle at all starts. Other specifications are distinguished by the limiting velocity Gram or by Theorem H.

Every sequence of large targets has a subsequence of one of the listed types. This proves the necessity assertion by distinction, using subsequences. The map from the described parameter disk to normalized functions is continuous. For example, for a converging sequence of parameters, approximate the corresponding functions on increasing compact sets by finite targets of those types with radii tending to infinity. At a tie choose actual inner lengths converging to the prescribed values in the compactification by $`d/(1+d)`$, with converging angles unless $`d\to0`$. If approaching the tie with distinct limiting velocities take the radii so large that the corresponding actual lengths tend to infinity. These finite targets satisfy the convergence test just proved. Compactness and injectivity give the homeomorphism. In the added half disks one may use polar coordinates $`d/(1+d),\theta_b`$. Finally along any ray the limiting velocities and the tied coefficient in H force exactly the original disk of parameters, and H realizes all of them. This proves Theorem W. $`\square`$
