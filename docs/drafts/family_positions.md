# A forecast for a region of starting data

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [O · Evaluating at a possible final instant](endpoint_evaluation.md)
* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AG · Following the smallest size reached so far](closest_record.md)
* [BV · Searching a whole range of initial states](uniform_prediction.md)
* [CD · How close is a starting state to a failed prediction?](condition_distance.md)

</details>

One can extend Theorem BV from the minimum radius to all three positions. A very tight pair left by a near miss can go through exponentially many revolutions in the given time. We use one integer, the number of completed cycles of a regularizing angle. Its bit length grows only linearly. A lower bound explains why a description must be able to represent rapid oscillations.

## Statement

Use the fixed compact bounds and domain $`\mathcal B`$ of BV with variable physical horizon $`H`$. Isolated binaries use their continuous positions. Let $`X`$ denote the centered configuration in mass coordinates. Use $`M_H`$ from (CD1). Define

```math
                  Z_H=M_H X(H)\quad(H < T),\qquad
                  Z_H=0\quad(H\ge T).
```

Zero is a record convention at a failed prediction. No outgoing velocity is assigned.

**Proposed theorem BW.** The following approximations are possible in the bit model, uniformly in all the data of $`\mathcal B`$.

1. Given $`p,n\ge1`$, construct a description of the positions at $`H`$ to absolute error $`2^{-n}`$ for every input with $`M_H\ge2^{-p}`$. The construction takes polynomial bit work in $`1+p+n`$. One may instead prescribe $`d_H\ge2^{-p}`$ by (CD2).
2. With **no** lower bound, construct a description of the joint output $`(M_H,Z_H)`$ to $`2^{-n}`$ in polynomial bit work in $`1+n`$.

In both statements the description is a rational semialgebraic relation with one additional existential **integer** of $`O(1+n+p)`$ bits, omitting $`p`$ in the second statement. On the specified domain every input has an answer and **every** admitted answer has the required accuracy. The integer can be zero on the part with no terminal fast pair. The observation time is a variable, so the construction describes positions throughout the time range in one relation.

For example one may ask for the largest possible distance of a selected pair over a time window and an entire rational semialgebraic input region satisfying the first promise. The answer to absolute error $`2^{-n}`$ costs polynomial bit work, including the test sizes as in BV. One may optimize any fixed linear readout as well. A clearance promise over a region can itself be tested to any positive tolerance by BV. A strictly positive uniform minimum can be found by refinement when it exists. The method allows any number of exact inner binaries. The polynomial is for fixed bounds, including an upper limit on physical time. It is not a practical count of operations.

## Splitting off the only fast escape

Take a large fixed number $`V_0`$ exceeding all initial $`2|v|`$, with $`v=D_r/\sqrt R`$ as in CD. Up to first attainment of $`v=V_0`$ the second version of (BV1) applies. If the radius is at least $`\delta=2^{-p}`$, this part has the bounded-piece description of BV with log lengths $`O(1+p)`$. If the level is attained, choose a switch just before it while

```math
                          3V_0/4 < v<7V_0/8 .
```

For this choice the following estimates have constants independent of large $`V_0`$. Before the first attainment,

```math
                 R\le C(1+V_0)^{2/3},\quad |J|/\sqrt R\le C.
```

The first inequality follows by integrating $`(R^{3/2})^{\displaystyle\cdot}=3v/2`$, and the second by applying the spin bound at the smallest radius of each prefix. In the indicated band, rescale to $`R=1`$. The scaled energy is $`O(1+V_0^{2/3})`$ whereas kinetic energy is at least $`v^2/2`$. Thus there is a uniquely short pair of length $`O(V_0^{-2})`$. Its contributions to dilation and spin are $`O(1/V_0)`$ by the energy bound on the product of gap and speed. With $`y`$ the exterior Jacobi vector and $`\nu`$ its reduced mass, $`\nu|y|^2=1-O(V_0^{-4})`$. The radial component of $`\dot y`$ is positive and comparable to $`V_0`$, and the perpendicular component is bounded. Consequently the inner binding is comparable to $`V_0^2`$ by subtracting exterior energy.

The switch can be made at an ordinary point with the shortest gap divided by $`R`$ bounded below by a positive constant depending on the **fixed** $`V_0`$. Indeed the band traversal in the compact lift has a uniform lower duration in $`\sigma`$ by bounded $`v_\sigma`$. Some ordinary point in a subinterval of fixed length has the claimed gap by compactness and isolation of the lifted binary zeros. This argument can use two levels strictly inside the band. A finite strict enclosure search gives a positive lower bound.

In original units denote the switching radius by $`R_s`$ and use length unit

```math
                               b=R_s/V_0^2 .
```

Use time unit $`b^{3/2}`$. In these units the inner binding is in a compact positive interval, exterior distance is comparable to $`V_0^2`$, radial speed is bounded below positively and full exterior speed is bounded above. Force parameters do not change. The entrance data are covered by finitely many boxes where enlarged versions of these bounds hold. Use the same boxes as sufficient conditions for **any** proposed switch. The scaled exterior distance stays large and the inner energy stays strictly negative, as follows.

## Bounds in an unwrapped angle

Work in the units $`b,b^{3/2}`$. Let $`u,w,\eta`$ be the inner lift, its derivative in the pair clock and the signed inner energy in (AA9). Use $`y,V`$ for the exterior displacement and velocity and $`\tau`$ for elapsed physical time in these units. Put

```math
     \omega=\sqrt{-\eta/(2\mu)},\qquad z=w/\omega,\qquad
     \rho=u\cdot u,\qquad \frac {d\theta}{ds}=\omega,
```

where $`\mu`$ is the inner reduced mass and $`\tau_s=\rho`$. The equations are

```math
 \begin{aligned}
 u_\theta&=z,& z_\theta&=-u+\rho L(u)^t f/(2\omega^2)
                                      -z\,\omega_\theta/\omega,\\ \eta_\theta&=2\mu L(u)z\cdot f,&
 \tau_\theta&=\rho/\omega,\qquad y_\theta=V\tau_\theta,\qquad
 V_\theta=F_y\tau_\theta .
 \end{aligned}                                                   \tag{BW1}
```

Here $`f`$ is the differential exterior acceleration on the pair and $`F_y`$ the exterior acceleration from (AA6). No perturbations are discarded. Write

```math
        u=A_1\cos\theta+A_2\sin\theta,\qquad
        z=A_2\cos\theta-A_1\sin\theta .
```

With $`D_0=V_0^2`$, on a fixed complex neighborhood of each entrance box and for all real $`\theta\ge0`$,

```math
 \begin{split}
 |A_i|+|\eta|+1/|\eta|+|V| &\le C,\\ |A_i'|+|\eta'|&\le C(D_0+\theta)^{-3},\qquad
               |V'|\le C(D_0+\theta)^{-2},\\ |y|+|\tau|&\le C(D_0+\theta),\qquad
        \mathop{\mathrm{Re}}\nolimits(e\cdot y)\ge c(D_0+\theta).
 \end{split}                                                     \tag{BW2}
```

Here $`e`$ is a real exterior entrance direction fixed on each sufficiently small box. Vector magnitude is the ordinary complex Euclidean norm and the analytic formulas use bilinear products.

For a proof, initially $`|A_1|^2+|A_2|^2`$ at real physical data has two positive uniform bounds by the lift energy equation. Use a small fixed tube about the initial real oscillator amplitudes, exterior velocity and negative energy. Require also the displayed lower bound with a smaller constant and $`|\mathop{\mathrm{Im}}\nolimits y|\le\epsilon_0(D_0+\theta)`$ for small fixed $`\epsilon_0`$. Then both outer squared gaps have real parts bounded below by a positive multiple of $`(D_0+\theta)^2`$. The ordinary inverse powers give $`|F_y|\le C(D_0+\theta)^{-2}`$ and, by subtraction, $`|f|\le C(D_0+\theta)^{-3}`$. Variation of the oscillator gives the second line of (BW2). Integration to infinity gives changes $`O(1/D_0)`$ or smaller in the tube variables. On every $`2\pi`$ interval the real part of the time increment is positive with a uniform margin by comparison with the initial real oscillator, whose integral is $`\pi(|A_1|^2+|A_2|^2)/\omega`$. Likewise the real part of $`e\cdot y`$ increases by at least a fixed positive amount per cycle, using positive initial radial speed. Changes over partial cycles are bounded and imaginary increments can be made uniformly small. Choose the lower rate first, then the tube width sufficiently small, $`D_0`$ large and the complex enlargement small. These estimates strictly improve the assumed bounds, proving (BW2) by continuation. The proof works in a neighborhood in raw oscillator variables, without imposing physical constraints on complex samples. It permits the exact inner collision $`u=0`$ on the real flow. In particular the physical motion exists thereafter with no total collision.

On real data, the angle to the final observation is at most

```math
                   C(1+H/b^{3/2})\le 2^{C(1+p)}
```

since $`b\ge\delta/V_0^2`$. Allow a fixed factor of slack and a bounded additional angle. The task is to handle this whole range without composing a symbolic step for every revolution.

## One integer for the whole continuation

Write $`\theta=2\pi j+\varphi`$, $`j`$ a nonnegative integer, $`0\le\varphi\le2\pi`$. Starting at $`j_0=0`$, make consecutive integer blocks with

```math
                L=D_0+j_0,\qquad N=\lfloor c_0 L\rfloor,
                       \qquad j_0\le j\le j_0+N ,
```

moving the left end to $`j_0+N`$ each time. With $`c_0>0`$ sufficiently small and $`D_0`$ sufficiently large, there are $`O(1+p)`$ blocks. Use $`y/L,\tau/L`$ in the current block and keep the other entries as above. On a uniform complex enlargement at each left end the period map obeys

```math
                        \|F_{2\pi}-\mathrm{id}\|\le C/L .
```

This is immediate from (BW1) on one period, with the oscillator part exactly periodic. Partial periods have bounded holomorphic maps on a fixed neighborhood with a fixed complex width in partial phase. These assertions hold for the whole complex input tube in (BW2), by the same proof after a small shrink. Use a unit variable $`\varphi/(2\pi)`$, so the phase range requires no transcendental coefficient in the final inequalities.

For clarity we give the construction with the **switching state** as variable, avoiding symbolic composition across blocks. A particular block's output at any fixed integer $`j`$ is a bounded holomorphic function of the **original entrance variables** in the fixed boxes by (BW2), and of the partial phase on the short disks. Thus a tensor interpolation using $`O(1+q)`$ nodes per variable suffices at precision $`2^{-q}`$, by BV. The integer dependence in these samples can also be represented cheaply. At a node, first compute the state at $`j_0`$ by numerical period blocks. Within the selected block use (AA13), at this computed state, with $`d=1/L`$. The polynomial in $`j-j_0`$ uses the first $`O(1+q)`$ differences, or all $`N`$ if shorter. By making $`c_0`$ small, the convergence bound there is geometric at **every integer** in the block. After interpolation in entrance data and partial phase, the errors at these integers increase by at most the polynomial interpolation norm. Use a fixed factor more digits to absorb it.

All node computations have polynomial bit cost in $`1+p+q`$. Indeed at a given node each previous block is advanced by the same finite difference formula to its last index. By Cauchy's estimate for the one-cycle displacement the Lipschitz bound of a whole block is at most $`(1+C/L)^N\le C'`$ on smaller balls, since the orbit stays in the uniform tube. The change in units between consecutive blocks is bounded. Thus $`O(1+p+q)`$ digits of actual accuracy at each block suffice, including an allowance to start the new finite differences. The absolute sum of the binomial weights in computing that accuracy has logarithm $`O((1+p+q)(1+p))`$ by (AA13). Polynomial internal bit precision and the short ordinary Taylor maps therefore suffice. The time and position output in the current units costs at most another $`O(1+p)`$ digits to convert back from scaled coordinates. Neither powers of a high-degree polynomial under $`O(p)`$ symbolic compositions nor new integer variables for the intermediate blocks are needed.

## Error in physical time

Use the bounded pieces of BV up to a potential switch or the final observation. Enumerate both possibilities, requiring the slackened physical conditions at a switch. There the ordinary overlap permits passage to an inner lift in the $`b`$ units. Use the polynomial relation with the one integer thereafter. Require the final predicted physical time to be within $`2^{-C_7(1+p+n)}`$ of $`H`$. Use even smaller matching tolerances in constructing all the boxes. On a promised input the true trajectory supplies a list meeting these conditions. For soundness the proof after (BV3) applies to each proposed prefix. Its total error in the short and central maps is at most the map and matching error times $`2^{C(1+p)}`$. The extra conversion at the switch also costs at most this order of factor, with a possibly larger constant. The true escape map at the selected integer has bounded derivative in the original switching variables in its block units by (BW2) and Cauchy's estimate. All denominators at the switch have the required slack. Hence the true elapsed time and positions at the matched parameters differ from the proposed ones by at most $`2^{-C_7(1+p+n)}`$ with sufficiently accurate polynomial maps.

For the remaining time discrepancy we give a bound that avoids any root separation near binary contact. At both the query time and the true matched time, $`|D_r|\le 2^{C(1+p)}`$. At the query use (AA2) with the promise. At the matched time use the enlarged compact core or (BW2) and the corresponding scale bounds. In particular the inner product of the inner gap and its velocity uses the lifted momentum at a binary. On the small interval between these times the real trajectory exists since both prefixes do. Integrate

```math
             \int_{t_1}^{t_2} K\,dt =
                  D_r(t_2)-D_r(t_1)-E(t_2-t_1)
```

and apply Cauchy-Schwarz to displacement. The position error is at most $`2^{C(1+p)}\sqrt{|t_2-t_1|}`$, with ordinary center drift added. Thus a sufficiently large $`C_7`$ gives the desired accuracy. All constants can be fixed before seeing the individual data.

Eliminate all auxiliary real variables, treating the single integer as a real parameter in this elimination only. As in BV the dimension is fixed. To test feasibility of a readout condition, include the condition **before** eliminating the real inputs, time and outputs. The result is one-variable polynomial sign tests on a bounded integer. Isolate the real roots, test any integer singletons and check for integers in the open intervals, as in AA. This has polynomial bit cost. Bisection over an output range of magnitude at most $`2^{C(1+p)}`$ proves the optimization assertion. The argument does not give the same cost for an arbitrary number of different observation times coupled by the same initial data.

For the unconditional claim take $`\delta=2^{-C_8(1+n)}`$. By (AG3), $`|Z_H|\le C\sqrt{M_H}`$ throughout $`\mathcal B`$. Use BV to error less than $`\delta/4`$ for the running minimum. Below an estimated $`2\delta`$ return zero for $`Z_H`$. Above it use the first construction with floor $`\delta`$, multiplying by the approximate minimum. At equality either choice suffices. In the second case $`|X(H)|\le C/\sqrt\delta`$ by (AG3), so the error in the multiplier costs at most $`C\sqrt\delta`$. This proves the claim after increasing $`C_8`$ and reserving constant factors in the position tolerance. The least and greatest individual components of the two outputs over semialgebraic regions can again be computed by elimination and bisection. $`\square`$

## A lower bound without a cycle variable

For some fixed $`A,a`$, removing the integer and using only rational semialgebraic relations with a fixed number of real variables would require **exponential** size or degree in the worst case, for either assertion. This concerns the stated description format.

Use the equal-mass isosceles zero-energy motion from Theorem O before its change of units. In the past it approaches the incoming parabolic equilateral motion. In the future $`v`$ is unbounded and the argument in CD supplies the strict escape test with positive limiting binding. The unique short pair must be the base: the other two sides always have equal length. The base moves on a fixed axis with zero relative angular momentum by symmetry. In the tail it has repeated binary encounters with a definite positive gap in between. Here is a verification. In a real signed square-root lift of that axis, (AA9) gives

```math
                            u''+a(s)u=0,\qquad 0 < c\le a(s)\le C
```

with primes in the pair parameter. Indeed $`-\eta/(2\mu)`$ is bounded positively on both sides and the tidal correction divided by $`u`$ extends with size $`O(|u|^4/|y|^3)`$. The lift-energy identity bounds $`u^2+(u')^2`$ above and away from zero. Thus the angle of $`(u',u)`$ has derivative between two positive constants, by direct differentiation. There is a zero and a point with $`|u|`$ bounded below in every full turn, and physical time per turn is bounded above and away from zero by integrating $`u^2`$. The motion has a strictly positive global minimum mass radius.

Scale this one trajectory to

```math
                   X_\rho(t)=\rho X((t-1)/\rho^{3/2}),
                       \qquad \rho=2^{-k}.
```

At $`t=0`$ the starting states are in one compact ordinary set by the past asymptote. For $`2\le H\le3`$, $`M_H=c_* \rho`$ with a fixed $`c_*>0`$ for all large $`k`$. There are at least $`c\rho^{-3/2}`$ alternations between zero and a base length at least $`c'\rho`$ in this time window. For the weighted base gap the latter lower bound is $`c_*c'\rho^2`$. Take $`p=k+O(1)`$ so the promise holds and $`n=3k+C_9`$ for a fixed large $`C_9`$. A threshold test on the returned base gap, or its weighted version, must therefore give exponentially many connected components in the one time variable. This remains true for a multivalued relation within tolerance, using an existential test.

Eliminate the other real variables with the inputs kept free, then specialize them to this state. With a fixed total number of variables, polynomial description size and degree would give only polynomially many one-variable sign intervals by the same elimination theorem. More quantitatively, the number is bounded by a fixed power of the description size and degree, proving the lower bound. A cycle counter makes it possible to represent these sets with polynomial size.
