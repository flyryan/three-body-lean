# Escape from a neighborhood of Burrau’s triangle

[What this tests](../../../docs/Early.md) · [Numerical program](run.py) · [Additional checks](audit.py) · [Lean statements](../../../ThreeBody/SpatialBurrauEarlyFamily.lean)

Use the Newtonian force law with $`G=1`$ and masses $`3,4,5`$ for $`A,B,C`$. Start at $`(1,3,0),(-2,-1,0),(1,-1,0)`$ with zero velocities. Allow an **independent absolute error of at most $`2^{-55}`$ in every initial coordinate of every position and velocity**. This includes out-of-plane errors. The number is in the stated units, about $`2.78\cdot10^{-17}`$ per coordinate.

For every such start, the mass 3 body escapes in both time directions. The other two remain a bound pair. No mutual distance ever falls below $`1/2485`$. These are conclusions for the entire box, with masses and gravity fixed. The box is a sufficient range. It gives no upper limit on the true radius of stability.

The evidence combines a finite calculation in integer arithmetic and an analytic argument after escape becomes inevitable. The finite calculation here is external to Lean. The Lean theorems in `ThreeBody.Space.Burrau.Early` include the passage from the printed bounds to permanent escape, conditional on the finite enclosure. A separate calculation for a narrower box uses different estimates and an independent verification path.

## Reproduction

Run the following commands from this directory with Python 3.12. They create two JSON files. Use a fresh directory or output names if those files already exist.

```sh
python3.12 -I -S -B run.py > result.json
python3.12 -I -S -B run.py --plain > single-frame.json
python3.12 -I -S -B controls.py result.json single-frame.json
```

Each invocation runs from the initial data using the standard library. It reads no trajectory or precomputed results. The default retains a separate signed image of the original errors. The `--plain` check uses one frame per block and the smaller radius $`2^{-68}`$. [The comparison](controls.py) checks the two results against [the reference output](phase55.json) and [its single-frame counterpart](phase68.json), then matches the fourteen numerical inputs in each to [the integer constants in Lean](../../../ThreeBody/SpatialBurrauEarlyEnclosure.lean). It checks that the endpoint test rejects five damaged bounds and eight coordinate sign errors per run. All printed numbers are integers. A failed check raises an exception even with optimizations enabled.

For a second check on the interval arithmetic, use an environment with `python-flint==0.9.0` and run

```sh
python3.12 -I -B audit.py
python3.12 -I -B audit.py --plain
```

The audit checks full polynomial products, derivative signs obtained from the individual masses, every linearized column, each time adjustment and exact rational inverses for both frame changes. It checks the saved outputs too. It uses the same proposed polynomials as the short program. It cannot detect every shared mathematical error.

## What the calculation establishes

Put $`x=C-B`$, $`y=A-(4B+5C)/9`$, $`u=x'`$, $`v=y'`$ with units of physical time. For each trajectory in the larger box a time $`T`$ lies between 60.589996 and 60.590004. At every time from zero through $`T`$ all three distances are at least $`1/2485`$. The solver requires at least $`1/2500`$. Its actual lower bound, `min_gap` divided by `scale`, clears the stronger threshold. At $`T`$ the following bounds hold, inclusive.

| vector | first component | second component | absolute third component |
|---|---:|---:|---:|
| $`x`$ | $`[-0.3359,-0.3356]`$ | $`[0.1599,0.1602]`$ | $`\le0.0001`$ |
| $`y`$ | $`[1.629,1.630]`$ | $`[4.448,4.449]`$ | $`\le0.001`$ |
| $`u`$ | $`\ge5.441`$ | $`\ge-1.583`$ | unrestricted |
| $`v`$ | $`\ge1.006`$ | $`\ge2.954`$ | $`\le0.001`$ |

For the second run replace the time bounds by 60.5899831 and 60.5900169. The coordinate window stays the same. Each run takes 2,462 steps and uses $`S=2^{160}`$ ticks per unit. The time $`T`$ can vary with the input. The window applies at an individual time for each motion.

The output fields `t` and `spent` give the nominal endpoint and a bound on the absolute time offset. Divide both by `scale`, which is $`S`$. Divide `min_gap`, `eq`, `ev`, `q` and `v` by the same number. The two four-component arrays store the central horizontal coordinates of $`(B-A,C-A)`$ and their physical velocities. Their central vertical components are zero. The two errors are per component of those **relative** vectors, including both vertical components. The window is tested with these errors by integer cross-multiplication. `max_phase` divided by $`S`$ bounds each time adjustment relative to the nominal step. In the additional `bounds` array, the penultimate entry uses $`S^2`$ and all others use $`S`$.

## Motion in a step

Write $`q=(B-A,C-A)`$ with two three-dimensional vectors, and $`g(X)=X/\|X\|^3`$. If $`a,b,c`$ are the three values of $`g`$ on $`B-A,C-A,C-B`$, respectively, direct subtraction of the body accelerations gives

```math
q''=f(q)=(-7a-5b+5c,\ -4a-8b-4c).
```

At an actual starting time $`t_0`$ use the local variable $`z=(t-t_0)/h`$, $`h=H/S>0`$. The equation becomes $`q_{zz}=h^2 f(q)`$. The central polynomial $`P`$ is planar. A perturbation $`Z(z)\alpha`$ accounts for the incoming error in both position and velocity. The coefficient vector $`\alpha`$ ranges over a box of known half-widths. The residual is enclosed separately. We store the state as position and $`\tau`$ times velocity, with $`\tau=8h_{\rm prev}`$. At the very first step we may choose any positive previous scale. We use eight horizontal rows and four vertical rows in position-then-velocity order in each block.

Each incoming relative coordinate has error at most twice the input radius. In the default run the initial signed columns are diagonal with position entries 1 and velocity entries $`\tau`$. The associated widths are twice the input radius in every direction. A second group has identity columns and zero widths. In the single-frame run the identity frame encloses everything and the velocity widths include $`\tau`$. All subsequent updates preserve these inclusions.

## Polynomial residuals on a real interval

This section uses **raw integer coefficients** until a division by $`S`$ is shown. The names in parentheses match `run.py`. The operation `up(a,b)` is the ceiling of $`a/b`$ with $`b>0`$. For a polynomial $`V`$ write $`|V|_1=\sum |V_i|`$ and

```math
T_n(U,V)=\sum_{i+j\ge n}|U_i||V_j|.
```

The functions `size` and `tail` compute these by absolute values and suffix sums. On the unit interval $`|V|_1`$ bounds the supremum. The integral of the absolute value of the part of $`UV`$ of degree $`\ge n`$ is at most $`T_n(U,V)/(n+1)`$, by integrating each monomial. `conv` computes a single product coefficient. `square` exploits symmetry in the square of one polynomial.

**Position polynomial.** Write $`p=SP`$ and $`N=76`$. `polynomial` sets $`p_0`$ to the stored integer center and $`p_1`$ to the floor of $`h`$ times the stored integer velocity. At each order $`n=0,\ldots,N-1`$ it constructs the force and sets the next position coefficient by the acceleration equation. The difference edge is always formed by exact subtraction. The degree of $`p`$ is $`N+1`$.

**Inverse cube.** For the two raw coordinate polynomials $`X,Y`$ of a single edge let $`D=X^2+Y^2`$. Only the first $`N`$ coefficients of $`D`$ are needed exactly. The remaining absolute sum is at most `extra` $`=T_N(X,X)+T_N(Y,Y)`$. With $`V=\sum_{i=1}^{N-1}|D_i|+\text{extra}`$ the checked integers

```math
a=\lfloor\sqrt{D_0-V}\rfloor>0,\qquad b=\lfloor\sqrt{D_0+V}\rfloor+1
```

give $`a^2\le D(z)\le b^2`$. The minimum of the three $`a/S`$ gives $`a_*`$.

The raw target inverse cube is $`W_*=S^4 D^{-3/2}`$, since the physical edge length is $`\sqrt D/S`$ and $`W`$ also carries one factor $`S`$. Use

```math
\begin{gathered}
W_0=\left\lfloor\sqrt{S^8/D_0^3}\right\rfloor,\\[5pt]
W_n=\left\lfloor-\frac{\sum_{j=1}^n(2n+j)D_jW_{n-j}}{2nD_0}\right\rfloor,\\[5pt]
1\le n < N.
\end{gathered}
```

Taking the integer quotient before the integer square root preserves its floor. To bound the error of this finite polynomial, use

```math
(D^{3/2} W)'=\sqrt D\left(DW'+\tfrac32D'W\right).
```

For the coefficient of $`z^{n-1}`$ inside the parentheses, flooring leaves an error of magnitude at most $`nD_0`$ when $`1\le n<N`$. In the integral this costs at most $`D_0`$ per order. For $`n\ge N`$, each product with $`i+j=n`$ costs at most $`(3i/2+j)/(i+j)\le 3/2`$ times $`|D_iW_j|`$ after integration. Including the initial error, `edge_bounds` uses the valid bound

```math
|W-W_*|\le E_W =
 \left\lceil\frac{b}{a^3}\left(
 ND_0+2\left[T_N(D_{< N},W)+\text{extra}\,|W|_1\right]\right)\right\rceil .
```

This argument uses only the residual on the real segment. It needs no assumption about a complex radius of convergence.

**Force.** The physical edge force component is $`XW_*/S^2`$. After multiplying by $`h^2`$ and converting to raw units for $`p''`$, it becomes $`H^2 XW_*/S^3`$. The raw integrated error per coordinate from using the product $`XW`$ only through degree $`N-1`$ is bounded by

```math
E_f=\left\lceil\frac{H^2}{S^3}
 \left(|X|_1 E_W+\left\lceil T_N(X,W)/(N+1)\right\rceil\right)\right\rceil ,
```

and likewise for $`Y`$. The sums of absolute weights in the two lines of $`f`$ are 17 and 16. Each $`p_{n+2}`$ is obtained by dividing the degree $`n`$ force by $`(n+1)(n+2)`$ and flooring. Its contribution to the integrated acceleration residual is at most $`n+2`$ in raw units. Accounting for the initial derivative flooring too, `base` gives

```math
S p_*=1+N(N+3)/2+17\max E_f .
```

All bounds concern the actual finite polynomials, including rounding and discarded coefficients.


## First variation in three dimensions

**Derivative of one force.** Put $`M=17`$. For raw edge coordinates $`X_i,X_j`$ define $`B=D\delta_{ij}-3X_iX_j`$. An entry of the raw scaled derivative $`S h^2 Dg`$ is $`h^2 B W_*/D`$. In `edge_jacobian` the polynomial $`U`$ of degree $`<M`$ approximating this entry is obtained by coefficient division of $`h^2 BW`$ by $`D`$ with floor rounding. For each degree $`<M`$ the coefficient residual in $`DU-h^2 BW`$ is at most $`D_0`$ in absolute value. The code bounds the omitted absolute sums for $`D,B`$ by

```math
\begin{gathered}
e_D=\sum_{j=M}^{N-1}|D_j|+\text{extra},\\[5pt]
e_B=\delta_{ij} e_D+3T_M(X_i,X_j).
\end{gathered}
```

It follows that the integral of the absolute derivative error in raw units is at most

```math
\frac{1}{a^2}\left(
 M D_0+\frac{t_{DU}+h^2 t_{BW}}{M+1}
 +h^2(|B_{< M}|_1+e_B)E_W\right),
```

where $`t_{DU}=T_M(D_{<M},U)+e_D|U|_1`$ and $`t_{BW}=T_M(B_{<M},W)+e_B|W|_1`$. The code uses ceilings in these sums and divisions.

**Assembly.** With $`A_1,A_2,A_3`$ the three $`2\times2`$ raw derivative polynomials, the $`4\times4`$ raw polynomial returned by `jacobian` is

```math
J_p=\begin{pmatrix}
 -7A_1-5A_3 & -5A_2+5A_3\\[3pt]
 -4A_1+4A_3 & -8A_2-4A_3
 \end{pmatrix}.
```

The maximum over rows of the sum of the integrated absolute entry errors relative to $`S h^2 Df(P)`$ is at most 44 times the largest edge entry error. The factor counts two columns per block and at most $`7+5+5+5=22`$ in absolute weights. This bound is `err`.



At a planar center the remaining diagonal derivative of an edge is $`1/\|X\|^3`$ and the mixed horizontal/vertical derivatives vanish. For the vertical block, `vertical` retains the first $`M`$ coefficients of $`h^2 W`$ rounded down. The raw integrated error for one such entry is at most

```math
M + h^2(E_W+|W_{\ge M}|_1/(M+1)).
```

The two-by-two assembly has the same signed blocks, now scalar, and the row-sum multiplier is 22. Only the linearization splits. All nonlinear errors below allow full spatial perturbations.

Let $`Z_p=SZ`$ for one column. It starts at its incoming raw position column. Its first derivative starts with the raw incoming velocity column multiplied by $`h/\tau`$ and rounded down. For the appropriate raw derivative matrix $`J_p`$ set

```math
(Z_p)_{n+2}=\left\lfloor\frac{[J_p Z_p]_n}{S(n+1)(n+2)}\right\rfloor,\quad 0\le n < M.
```

For each column separately let $`s_k`$ be the maximum absolute entry of coefficient $`k`$ and let $`j_k`$ be the largest absolute row sum of coefficient $`k`$ in $`J_p`$. The bound on the initial derivative error plus the integral of the absolute acceleration residual, for each component in raw units, is

```math
1+M(M+3)/2+
 \left\lceil\frac{\text{err}\sum_k s_k+\lceil T_M(j,s)/(M+1)\rceil}{S}\right\rceil .
```

This follows by the same monomial integration used for $`p`$. Each column has its own bound `loss`. Multiply by the corresponding incoming half-width in physical units, sum and take the larger of the horizontal and vertical results. Dividing by $`S`$ yields a common physical error $`\ell`$. This controls every component even though it need not bound the integral of their pointwise maximum.

## A tube for every time in the step

The following estimates use physical units. For each edge $`i`$ bound the components of its displacement under $`Z\alpha`$ by summing the absolute coefficient masses of the corresponding columns times the incoming half-widths. Use the actual difference of the two columns for $`C-B`$. Let $`d_i^2`$ be the sum of the three squared component bounds. Denote by $`a_i`$ the predictor's distance lower bound and by $`b_i`$ the chosen smaller safe distance. Write $`b=\min b_i`$.

The operator norm of $`Dg`$ is $`2/\|X\|^3`$. For unit $`w`$, putting $`p=\langle X/\|X\|,w\rangle^2`$ gives
$`\|D^2g(X)[w,w]\|^2=9(5p^2-2p+1)/\|X\|^8\le36/\|X\|^8`$.
Hence the quadratic Taylor error for edge $`i`$ is at most $`3d_i^2/b_i^4`$ along a segment of length at most $`d_i`$ above the safe radius. Take the larger of the two row sums with absolute weights $`(7,5,5)`$ and $`(4,8,4)`$, and multiply by $`h^2`$, to get $`N_*`$. For a further unknown error bounded per coordinate by $`\rho`$ the scaled force changes by at most $`L\rho`$, where
$`L=80h^2/b^3`$. Indeed the Euclidean length factors on the three edges are $`\sqrt3,\sqrt3,2\sqrt3`$, so the worst unscaled constant is $`44\sqrt3<80`$.

`Shift.apply` chooses $`\rho`$ so that

```math
\begin{gathered}
L<1,\qquad p_*+\ell+N_*+L\rho<\rho,\\[5pt]
d_i+4\rho < a_i-b_i.
\end{gathered}
```

The last inequality puts all relevant segments above the safe radii since $`2\sqrt3<4`$. The exact position starts at $`P(0)+Z(0)\alpha`$. Until the first possible exit from the tube, integrating the acceleration residual bounds each derivative error by the middle left-hand side. Integrating once more bounds the position error by the same number since $`0\le z\le1`$. Thus no first exit is possible. All distances stay positive and accelerations stay bounded, which also rules out termination of the ordinary solution before the end of the step. The raw position remainder is bounded by `rad` and the raw velocity remainder at the scale $`8h`$ by `ev`. This last quantity includes the floor in the reset to physical velocity.

## Adjusting the endpoint time

A nearby orbit can reach almost the same configuration a little earlier or later. Carrying that difference as a position error through subsequent close encounters can cost many digits. We account for it in the clock instead. This works because the force is autonomous.

At the nominal right endpoint the scaled state has center $`(q_*,8h\,v_*)`$ and its signed linear columns are $`Z(1)`$ and $`8Z'(1)`$. The true state differs from these predictions by at most $`e_q=\texttt{rad}/S`$ and $`e_v=\texttt{ev}/S`$ per component. Choose any signed linear functional $`\sigma=\sum_i c_i\alpha_i`$ of the horizontal coefficients, with $`|\sigma|\le d=\sum_i |c_i|\,\mathrm{width}_i\le1/4`$. The code rounds this upper bound up. The physical step will end at $`t_0+h(1+\sigma)`$. All steps therefore advance in physical time.

Let $`L_*=(h\,v_*,8h^2f(q_*))`$. `planar_field` constructs a tick approximation $`\widehat L`$ with errors at most $`1/S`$ in the position part and $`\delta_v=\texttt{force\_error}/S`$ in the velocity part. To check the latter, a raw relative vector $`b`$ of norm in $`[r,r+1)`$ contributes the vector $`H^2 S b/\|b\|^3`$ to the raw $`h^2`$ force. Flooring after replacing $`\|b\|`$ by $`r`$ costs at most

```math
1 + H^2 S|b_i|\left(r^{-3}-(r+1)^{-3}\right)
```

in a component. The row sums for gravity and the velocity scaling add a factor of $`8\cdot17`$. The vertical components of $`L_*`$ are exactly zero. `projector` chooses the $`c_i`$ by a damped projection along $`\widehat L`$. They can have either sign. Any such choice works for the proof if it passes the bounds.

Let $`a=17 h^2/b^2`$ with $`b`$ the minimum safe distance used for the step. While all distances stay safe, each component of $`h^2 f`$ is bounded by $`a`$. Write $`q_e,v_e`$ for total componentwise deviations at the nominal endpoint from $`q_*,8h v_*`$, including all transported linear terms. On the shift, the change in $`h`$ times velocity relative to $`\widehat L_q`$ is bounded by

```math
d_v=1/S+v_e/8+ad.
```

Consequently the position deviates from $`q_*`$ by at most $`R=q_e+d(\|\widehat L_q\|_\infty+d_v)`$. The code requires the gap of each central endpoint edge above its safe radius to exceed $`4R`$. This closes the estimate by first exit in either direction. Taylor’s formula with an integral remainder, or direct integration, then bounds the additional error of the linear time update by

```math
d\,d_v\quad\text{and}\quad d(\delta_v+8LR)
```

for position and scaled velocity. Here $`L=80h^2/b^3`$ as before. These are `remq` and `remv` in ticks, rounded up. In the horizontal columns the time adjustment replaces the nominal image $`U_i`$ by $`U_i+\widehat L\,c_i`$ before the change of frame. Each product coefficient is floored with error at most one tick, costing at most the sum of horizontal widths in raw ticks. This is `model`. The vertical linear columns are unchanged. Both blocks pay for the full nonlinear remainder.

For each trajectory we keep the same incoming coefficient values when choosing $`\sigma`$ and when applying the linear update. The next frame represents the resulting state. If a representation is nonunique, any one satisfying the bounds works. There are no time gaps between adjacent steps. The shifted time is the actual starting time of the next step. A negative adjustment backs up inside the verified step, and a positive adjustment is covered by the additional estimate. The total clock error is bounded by summing $`hd`$ over all steps with upward rounding.

## Maintaining signed information

The initial error coefficients remain fixed throughout the default run. Their columns are advanced, with signs, by the same local variational polynomial and time correction as the other columns. Only new errors and the propagated remainder are put in a new box. The single-frame variant puts the entire propagated error in the new box. In both cases choose a candidate new matrix $`Q`$ using `basis`, then test it using the row-sum norm

```math
\eta=\|Q^\top Q-I\|_\infty<1/2.
```

For the old remainder with widths $`r_j`$, incoming images $`U_j`$ and additive component errors $`e_k`$, compute upper bounds

```math
b_i\ \ge\ \sum_j |\langle Q_i,U_j\rangle|r_j+\sum_k|Q_{ki}|e_k,
```

where $`Q_i`$ is column $`i`$. The Gram test implies invertibility. The geometric series for $`(Q^\top Q)^{-1}`$ shows that the new widths $`b_i+2\eta\max b`$ enclose the new coefficients. All divisions round outward. No assumption of exact orthogonality is made.

The independent audit multiplies the full polynomials, checks all discarded terms and uses exact rational inverses of the new matrices. For the default run it subtracts the retained linear image before applying the inverse. This checks each of the 4,924 changes of frame directly.

## Why the window implies permanent escape

Write $`r=\|x\|`$, $`R=\|y\|`$, $`J=x_1u_2-x_2u_1`$ using the first two components. Put

```math
\begin{gathered}
U(R)=\frac{4/9}{R-2/3}+\frac{5/9}{R+8/15},\\[5pt]
D=R'^2-24U(R).
\end{gathered}
```

The window gives $`r<6/5`$, $`R>47/10`$, $`R'>0`$, $`D\ge9/2`$ and $`|J|\ge67/200`$. The centered energy is at most $`-64/5`$ throughout the specified input box. For example, an absolute coordinate error $`e`$ permits kinetic energy at most $`18e^2`$ and increases any initial distance by at most $`4e`$.

Until possible exit from $`1/288\le r\le6/5`$, $`R\ge47/10`$, project $`x`$ on the direction of $`y`$, giving $`z\in[-6/5,6/5]`$. The distances from $`A`$ to $`B,C`$ are at least $`R+5z/9`$ and $`R-4z/9`$. For powers 1 and 2, the weighted average of the reciprocal powers with weights $`4/9,5/9`$ is convex in $`z`$ and is largest at the left endpoint, by comparing the two endpoint values. The bounds are $`U`$ and $`-U'`$ respectively. Thus $`R''\ge12U'(R)`$, so $`D`$ cannot decrease while the motion is outward. In particular $`R'>21/10`$ and motion stays outward.

The energy identity gives

```math
\frac{10}{9}\|u\|^2+\frac{1429}{80}\le\frac{20}{r},
 \qquad \frac{1429}{80}=\frac{64}{5}+\frac98\frac92.
```

Indeed the outer kinetic energy is at least $`9R'^2/8`$ and its potential magnitude is at most $`27U`$. Thus $`r<9/8`$ and $`r\|u\|^2<18`$. The central force produces zero torque. In the difference of the two external forces, project the derivative of $`g`$ onto the direction in the plane perpendicular to the projected $`x`$. The determinant kills the term parallel to $`x`$. The remaining scalar product is bounded by $`3\|x\|^2/(2(R-2/3)^3)`$ since the two directions are orthogonal. With the factor 3 for the outer mass this gives

```math
\begin{gathered}
|J'|\le \frac{729/128}{(R-2/3)^3},\\[5pt]
|J(t)-J(T)|\le\frac{1215/896}{(47/10-2/3)^2}<17/200.
\end{gathered}
```

We have $`|J|\ge1/4`$ and $`1/16\le J^2\le r^2\|u\|^2<18r`$. This improves the lower bound to $`r>1/288`$. All three inequalities defining the region stay strict, excluding first exit and finite-time breakdown. These estimates apply in three spatial dimensions.

To recover the time-72 interface, $`U(R)\ge1/R`$ gives $`R'^2\ge9/2+24/R`$. Starting from $`9/2`$, divide the distance to 32 into eight equal increments $`55/16`$. On each interval until its upper endpoint the following lower speeds follow by squaring and using that endpoint.

```math
(274,257,247,241,236,233,231,229)/100.
```

The eight travel times sum to less than $`57/5`$. Since $`T\le303/5`$, the distance is at least 32 by time 72. The bounds on $`r,R'`$ and $`J`$ then meet the time-72 escape conditions. Time reversal applies to the whole input box because the central velocities vanish and the permitted errors are symmetric. It need not send an individual perturbed trajectory to itself.

[The Lean proof](../../../ThreeBody/SpatialBurrauEarlyMargins.lean) checks the final coordinate inequalities using the reported integers. [The two-way bounds](../../../ThreeBody/SpatialBurrauEarlyAllTime.lean) use reflection in time. The remaining assumption for [`signed_family` and `plain_family`](../../../ThreeBody/SpatialBurrauEarlyFamily.lean) is [`Enclosure`](../../../ThreeBody/SpatialBurrauEarlyEnclosure.lean). It covers the continuous distance bound and the final error box at some admissible time for every launch. The calculation and argument above support this assumption outside the kernel.
