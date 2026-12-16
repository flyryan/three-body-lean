# How close is a starting state to a failed prediction?

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [L · Bounding earlier lineups](lineup_bound.md)
* [T · Starting on a line](collinear_launches.md)
* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AF · How many input digits are needed?](linear_precision.md)
* [AK · When a pair stays bound](bound_pair.md)
* [AL · Measuring work by the size of the system](intrinsic_length.md)
* [AP · Counting all launches by a deadline](prompt_collapse.md)
* [AT · Work bounds for uncertain starting data](forecast_probability.md)
* [AU · Limits of close passes with small angular momentum](spin_matching.md)

</details>

The input required to predict the positions can be measured in the space of **initial** states. Here both positions and velocities may be uncertain. The singular set for this question consists of the starts giving total collision by the requested time. An isolated binary, even at the requested instant, need not be excluded. We work in a plane or three-space, at arbitrary centered energy. All mass ratios are allowed. Quantitative constants are uniform on compact positive ranges of the three masses and $`G`$.

## The prediction problem

Take ordinary initial data $`x`$, a physical time $`H>0`$, and use the analytic continuation of isolated binary encounters. Let $`E`$ be the centered energy, $`R=\sqrt I`$ the mass radius, $`\ell_0`$ the smallest initial gap, and $`T`$ the first future total-collision time. At $`T`$ use the continuous positions. Put

```math
 \begin{split}
 M_H&=\min_{0\le t\le\min(T,H)} R(t),\\ \mathcal C_H&=\{y:\ T(y)\le H\},\\ d_H&=\min\{1,\ell_0/8,\ \inf_{y\in\mathcal C_H}\|x-y\|_\infty\}.
 \end{split}                                                    \tag{CD1}
```

In $`\mathcal C_H`$ require ordinary starts, the same masses, gravity, centered energy and initial center position and velocity as for $`x`$. Use the maximum absolute error over the Cartesian components of positions and velocities. An empty infimum is $`+\infty`$. The cap keeps the search away from initial binaries. Allowing the center data or the energy to vary is discussed below. Spin need not be fixed. Write

```math
 B=2+\left\lceil\log_2(2+H+\|x\|_\infty+1/\ell_0)\right\rceil,
 \quad \Gamma=H E_-^{3/2},\qquad E_-=\max(0,-E).
```

Compare [Demmel on distance to an ill-posed problem](https://people.eecs.berkeley.edu/~demmel/ma221_Fall23/Condition_Numbers_Distance_Ill-Posed.pdf). Here the quantity being priced is absolute input precision for a nonlinear evolution with collisions.

**Proposed theorem CD.** The following hold.

1. At every ordinary $`x`$ with $`T\le H`$, in **every** neighborhood of $`x`$ there are starts with the same energy and center data, free of any collision through $`H`$, for which $`R(H)`$ is arbitrarily large. This includes $`T=H`$, every earlier binary history, collapse along a line and every genuinely two-dimensional collapse. At a start surviving strictly past $`H`$ the position map is continuous and locally bounded.
2. At every start with $`H<T`$, put $`D=\log_2(1/d_H)`$ and $`L=\log_2^+(1/M_H)`$. There is a constant $`C>1`$ independent of the data within the stated mass and gravity ranges such that

```math
  D\le C(1+\Gamma)(B+L),\qquad
  B+L\le C^{1+\Gamma}(B+D).                                    \tag{CD2}
```

In particular $`d_H=0`$ exactly when $`M_H=0`$. On compact ordinary data over any fixed bounded range of horizons the two distances bound one another by positive powers, with uniform effective constants. This includes zero angular momentum, arbitrarily close earlier passages and every energy sign.
3. For the physical questions of Theorem AA on the domain $`H<T`$, a sufficient input precision and a quantity in which bit work is polynomial are

```math
                         n+C^{1+\Gamma}(B+D).                  \tag{CD3}
```

Include the bit lengths of the queries in work. Neither $`D`$ nor $`L`$ has to be supplied. Conversely even for positions at $`H`$ alone, at any fixed finite absolute tolerance, a uniform algorithm needs at least $`D-O(B)`$ input places in the worst case over names of **each given survivor**. This lower bound allows exact side information giving the mass, energy and center data. Thus on a bounded ordinary family at bounded horizons the dependence on $`D`$ is sharp up to constant factors and an additive constant.

The lower bound refers to ordinary real inputs, given by dyadic approximations with specified absolute errors. It does not apply to an input supplied by a special exact formula. For unbounded negative-energy horizons the second inequality in (CD2) is conservative. The result does not remove the separate long-time instability of trajectories staying far from every collision. The comparison uses a change of **both** placements and velocities. The distance to a fiber with the placement fixed can behave differently at a fold.

## Unboundedness at every failed start

We need a definite outcome on the far side of a near miss. The construction uses [McGehee's rescaling at collision](https://www-users.cse.umn.edu/~mcgehee/publications/McGehee1974b/index.html), the parabolic connections of (AD12) and (AU6), and a finite, strict escape test. We give details since the failure of uniqueness of continuation alone would not imply unbounded positions.

Choose a plane containing the collision orbit. Such a plane exists by zero spin and the invariant-plane property, and any one through the line will do on a collinear orbit. Work modulo rotations and scale at energy zero. Write $`A_-,A_+`$ for the incoming and outgoing rests at the specified limiting central shape. By AM these are the equilateral shape or an Euler ordering. The five-dimensional planar reduced flow includes angular momentum through its scaled component. We claim that on the unstable manifold of $`A_-`$ there is a finite passage to a state with a permanent bound pair and a strictly escaping third body, stable under small changes in **either sign** of the energy.

At the equilateral shape the transversality and escape argument following (AD13) supplies such a passage. Recall the two ingredients. The rotating parabola is transverse from $`A_-`$ to $`A_+`$. The outgoing nonrotating ray to the first binary of largest edge weight subsequently has $`v=\sqrt R\,\dot R`$ unbounded by (J2) and the central-limit argument. At Euler the fast incoming tangent projects nontrivially onto the growing outgoing line, by the explicit nonzero pairing (AU8). Thus the unstable manifold of $`A_-`$ is transverse to the stable manifold of $`A_+`$ along the rotating Euler parabola. Here the latter manifold has codimension one. The horizontal variation is independent of the radial and rotation variables to first order on that parabola, and the fast tangent belongs to the incoming unstable manifold. The argument also works at the double transverse root.

At Euler, take any outgoing nonconstant **collinear** branch of Theorem T in this ordering. At positive radius on this branch $`v^2/2>U_*`$, the Euler potential in that ordering. Its $`v`$ is unbounded. For if bounded, normalize at late times to unit radius. The normalized variables are compact including at a binary, by the estimate in Theorem L with zero spin and bounded $`v`$. A translated limit on a full bounded parameter interval has constant $`v`$ by monotonicity, hence constant shape on every ordinary subinterval by (AD3). A binary is isolated in that clock, and a constant ordinary shape is central and continues as such. The ordering is unchanged through its binaries. The only possible central shape is the same Euler point, contradicting the strict lower bound. The original ray exists for unlimited positive time by increasing dilation and binary continuation, and the bounded regularized parameter cannot stop at a finite value.

For either outgoing branch choose an ordinary point of sufficiently large $`v`$, normalizing $`R`$ to one there. The potential is at least $`v^2/2`$, so one pair has gap $`O(v^{-2})`$, and the exterior separation is bounded above and below. The inner contribution to dilation is $`O(1/v)`$ by energy. The exterior radial speed is therefore at least $`c v`$, and the inner binding is at least $`c v^2`$ by the energy balance. The exterior tangential speed is $`O(1/v)`$ by zero spin. With half the binding as trial lower bound these are strict tests in (AK2) for large $`v`$. The test is open and invariant in content under similarity. By the mixed endpoint contraction used after (AD13), the transverse incoming disk has trajectories following the outgoing branch up to this finite test. At Euler use a one-dimensional transverse disk. In coordinates straightening the outgoing stable and unstable manifolds, use the disk as a graph over the unstable direction and prescribe a small nonzero terminal coordinate on the outgoing branch. As passage length tends to infinity the stable terminal coordinate tends to zero. The continuation to the test uses only finite regularized intervals with ordinary end sections. This proves the claim. The chosen trajectory from $`A_-`$ can have nonzero spin, since it follows a compact portion of the rotating parabola on which the scaled spin is nonzero.

To return to the physical problem, take a late fixed-radius section on the given incoming collapse with its original energy $`E`$. In the inward variable $`s=\log(R_0/R)`$ the forcing $`k=ER_0 e^{-s}`$ is small, with either sign. Keep the stable entrance coordinates and the section frame fixed. Prescribe the small unstable exit coordinate of the selected trajectory from $`A_-`$ at $`s=l`$. This time **all** unstable components may be varied at entrance. The two-ended contraction (AD5) works also at Euler by taking the stable and unstable blocks of AM. The entrance converges to the given collapse section and the shifted terminal state to the chosen unstable one. The time of this exit tends to the original collision time because $`dt/ds=R_0^{3/2}e^{-3s/2}/(-v)`$ has a common integrable bound and the motions converge on compact entrance intervals. In units of the exit radius $`\rho=R_0 e^{-l}`$ the energy is $`\rho E`$, tending to zero. Finite passage to the ordinary strict test changes physical time by $`O(\rho^{3/2})`$. All bounds in the test can be kept with strictly positive margins in these units. A fixed change of scale from the normalization at the test is harmless. The exterior radial speed from the test on is at least $`c/\sqrt\rho`$ in the original units.

Transport the entrance backwards for the original fixed time from the ordinary start to that section. This preserves energy and converges to the given starting data, including through earlier binaries. Restore the prescribed center motion. If $`T<H`$, the exterior speed bound proves $`R(H)\to\infty`$. If $`T=H`$, let $`t_\rho`$ be the physical time of the strict test in the approximant. Start its relative motion later by

```math
                    \max(0,t_\rho-H)+\rho^{1/4}.
```

This tends to zero, preserves the energy and leaves at least $`\rho^{1/4}`$ of physical escape time before observation. In particular $`R(H)`$ grows at least as a positive multiple of $`\rho^{-1/4}`$.

One can avoid every earlier binary on the finite interval while keeping these large strict inequalities. In the planar energy surface an ordinary interval around each regularized binary uses the complex square-root coordinate $`z`$ of the colliding pair and its conjugate momentum. The regularized energy equation has a nonzero momentum derivative at $`z=0`$, by the positive pair coefficient. Thus $`z=0`$ has real codimension two there. Flowing it for a variable regularized time adds at most one dimension. In countably many compact charts these images have measure zero on the energy surface. Ordinary overlaps transfer the statement to the initial variables by local diffeomorphisms. Equivalently apply this to the first binary if any, using an ordinary section before it. On an ordinary start the energy surface is smooth even at rest, by radial homogeneity of the potential. Strict survival and the late strict inequality persist on a neighborhood by continuous dependence through isolated binaries. Choose a start in this neighborhood avoiding the null set. The planar construction lies in the permitted spatial data too. This proves part 1.

If the start is a regular launch on the fixed-placement energy sphere in the sense of (AD1), the incoming transverse coordinates are available by varying only the velocities. Thus for $`H>T`$ the large-position conclusion with binary continuation then holds at **fixed placement** and energy as well. No starting-time shift is needed in that case.

## The price of a record decrease in size

We prove the second inequality of (CD2) first, on a surviving orbit. Constants below may increase at different occurrences. Use

```math
 D_r=\dot I/2,\quad v=D_r/\sqrt R,\quad k=ER,\quad
 dt=R^{3/2}\,d\tau,\quad w=d(X/R)/d\tau
```

in centered mass coordinates. In particular

```math
 v_\tau=k+\|w\|^2/2,\qquad (\log R)_\tau=v.
```

On a portion setting new low records in $`R`$ below $`b=2^{-C_0 B}`$ with $`C_0`$ sufficiently large, the following bounds are uniform.

```math
 |v|+|J|/\sqrt R\le C,\qquad |k|\le c_0,\qquad
                   \int (|k|+\|w\|^2)d\tau\le C .              \tag{CD4}
```

The integral is on any **one decreasing leg** of this record portion. The constant $`c_0`$ can be made as small as needed.

Indeed at a record of radius $`r`$ the entire earlier prefix has radius at least $`r`$. Use the exterior-speed estimate following (AA2) with gap threshold a small fixed multiple of $`r`$. It gives outer speed $`O(r^{-1/2})`$, since $`r\le b`$ and the initial speed and energy scales are absorbed. In a closer pair of gap $`l`$ the product of the gap and its speed is $`O(\sqrt l)`$ by energy. Otherwise all speeds are $`O(r^{-1/2})`$. This proves the two momentum bounds, including the binary limits. On the leg, $`\dot D_r=2E+U\ge\kappa/(2R)`$ and $`|D_r|\le C\sqrt b`$, so $`\int dt/R\le C\sqrt b`$. Hence $`\int |k|d\tau\le C|E|b`$, and integration of the equation for $`v`$ proves (CD4).

Use the bounded all-pairs parameter of (2) in the global flow, denoted by $`\sigma`$ in the following argument. On (CD4) the normalized states are in a compact set, with the velocity normalization $`h_c`$ bounded below. To check this rescale to $`R=1`$. For a short pair $`x`$ and exterior vector $`y`$, the inner dilation and spin are $`O(\sqrt{|x|})`$. The outer ones determine the projections along and perpendicular to $`y`$ of its velocity, hence $`|\dot y|\le C`$. The gauge and (3) of the global flow give $`h_c\ge c>0`$, as in Theorem L, now allowing bounded scaled spin. The rate $`\tau_\sigma`$ is a bounded positive factor times the product of the three perimeter fractions. Its zeros are isolated, even at every limiting normalized binary by the nonzero derivative of the vanishing lift. The normalized $`v`$ is smooth in this core and

```math
            v_\sigma-k\tau_\sigma=\tfrac12\|w\|^2\tau_\sigma
```

extends continuously and nonnegatively. The product on the right is interpreted by the left side at a binary.

Choose small open neighborhoods of each incoming central rest in shape, shape velocity and scaled spin, and require $`|k|`$ small there. Use all rotations in each neighborhood. There are at most a constant number of unit $`\sigma`$ intervals, in a partition, that are not wholly inside one such neighborhood. Indeed each of those intervals costs a uniform positive integral of $`(|k|+\|w\|^2)\tau_\sigma`$. Otherwise by compactness there is a limiting interval with zero cost and a point outside. On an ordinary open part it must have $`k=w=0`$ and constant central shape, with incoming sign since $`v\le0`$. This central segment continues on the whole interval, a contradiction. Compactness in this argument can be taken in the scale-free variables of (2) with $`ER`$ computed from the core. Ordinary normalized equations hold at $`k=0`$ by rescaling before taking limits. Consecutive good intervals merge. Thus each record leg has a bounded number of central visits and bounded leftover length. The leftover loss of $`\log R`$ is bounded. On a central visit, log-radius loss is comparable to both $`\tau`$ and $`\sigma`$ length.

## Replacing a long visit by a real collapse

Consider one central visit of log-radius length $`l`$ beginning at physical time $`t`$, radius $`r`$ and ordinary shape. In the coordinates of AM straighten the stable graph. There is a true collapsing state at this same radius, same frame and energy with normalized error at entry at most

```math
                              C e^{-c l}.                       \tag{CD5}
```

Indeed in the unstable coordinates the derivative of the squared norm is at least a positive multiple of that norm squared in the inward clock, by using an adapted inner product and sufficiently small neighborhoods. Their entrance norm has the indicated exponential bound. Replace them by zero, keeping the stable coordinates and $`k`$ unchanged. This is an exact collapsing tail. At Euler the stable graph is entirely collinear. The spectral splitting and estimates are uniform locally in the masses including a repeated unstable root. Use a finite cover of the compact parameter ranges.

The time of the resulting collision, if this corrected tail is started at $`t`$, is at most

```math
                            H+C r^{3/2}e^{-c' l}.               \tag{CD6}
```

For the first $`\eta l`$ units of log-radius time, ordinary continuous dependence in the central charts costs a factor at most $`C e^{C\eta l}`$. Choose $`\eta>0`$ small. Integrate the difference of the physical time elements $`r^{3/2}e^{-3s/2}/(-v(s))`$ there. The rest of the corrected tail takes at most $`C r^{3/2}e^{-3\eta l/2}`$. The original visit lasts at least through this comparison and ends no later than $`H`$.

Set $`Z(t)=B+\int_0^t R^{-3/2}du`$. For a record visit as above, we have the implication, with fixed constants and $`p\ge1`$,

```math
                 l\ge C(Z(t)+p)\quad\Longrightarrow\quad
                                      d_H\le 2^{-p}.             \tag{CD7}
```

The issue is transporting the correction back through the whole past. At the beginning of the visit all gaps are comparable to $`r`$, the speeds are $`O(r^{-1/2})`$ and $`\log^+(1/r)\le C Z(t)`$ by (AL9). Use the uniform perturbation estimate of (AF2), in the units of (AL3), **in reverse time** for the elapsed interval $`t`$. It bounds the required log precision for survival through that interval and uniform error $`2^{-p'}`$ in the positions by $`C(Z(t)+p')`$. This is a bound for nearby states in the same chosen overlapping charts. It holds for real elapsed times by the physical clock collar argument. The original endpoint in this reversed calculation has gaps at least $`\ell_0`$. To see explicitly that the velocities there are controlled too, on a terminal reversed interval of length $`2^{-C B}`$ the reference gaps stay above $`\ell_0/2`$ by the initial ordinary bounds. A visit below $`b`$ cannot be reached from the original start sooner than that. The perturbed positions preserve a quarter of the gap if $`p'`$ is sufficiently large. A difference quotient over this interval and integration of the acceleration difference cost a factor at most $`2^{C B}`$ in position error for terminal velocity error. The center may be kept fixed throughout.

Take $`p'=p+C B`$ with slack. Converting (CD5) to physical units costs at most $`2^{C Z(t)}`$, so the correction fits in this estimate for sufficiently large $`C`$ in (CD7). The corrected state now gives a near start with a first total collision within the upper time bound (CD6). If this time exceeds $`H`$, advance its relative starting point by the excess. This still gives an ordinary start, since the shift is exponentially small compared to the available initial ordinary interval. This costs at most $`2^{C B}`$ times the excess, and preserves energy. Resupply the given center data. With slack these changes total at most $`2^{-p}`$, proving (CD7).

## How many times can the cost multiply?

Divide $`[0,H]`$ into $`N\le C(1+\Gamma)`$ consecutive blocks as in the deterministic estimate of Theorem AT. Take one for $`E\ge0`$. In negative energy take equal lengths at most $`\kappa/(2E_-^{3/2})`$ with the least possible number. There is a radius $`a`$, comparable to the two-thirds power of the block length up to mass constants, such that the part of each block below $`a`$ is connected, with at most one minimum, and

```math
 \int_{\rm block} R^{-3/2}\,dt
       \le C(1+\log^+(a/m_{\rm block})),                        \tag{CD8}
```

where $`m_{\rm block}`$ is the minimum on that block. The same estimate holds on any partial block with its own minimum and the **same** $`a`$. For example use $`a=(\sqrt\kappa\,\Delta/4)^{2/3}`$ for physical block length $`\Delta`$. On the low part $`\dot D_r\ge\kappa/(2R)`$, so $`D_r^2\ge\kappa(R-m_{\rm block})`$ on each leg. This gives the logarithm by integration. Connectedness follows from the time for a return in (AP4), as in AT. We can assume $`b<a`$ whenever $`M_H<b`$ by increasing $`C_0`$. Indeed in the multiblock case $`\Delta\gtrsim\kappa/E_-^{3/2}`$, and in the one-block case reaching $`b`$ requires at least $`2^{-C B}`$ physical time by the initial ordinary interval.

Write $`L_i=\log^+(1/M_i)`$ for the running minimum $`M_i`$ at the end of block $`i`$, with $`L_0`$ given by the initial radius. Use a common logarithm base for estimates up to constants. In block $`i`$ the new record portion below $`b`$ is part of a single decreasing leg. By (CD4) it consists of a bounded number of visits and a bounded log loss outside them. At a visit beginning after additional log loss $`z`$ below $`\min(b,M_{i-1})`$ in the block, (CD8) gives

```math
                 Z(t)\le C\left(iB+\sum_{j < i}L_j+z\right).
```

If necessary the previous record term $`L_0=O(B)`$ is absorbed here. By the contrapositive of (CD7) with $`p>D`$ just above $`D`$, the length of this visit is at most $`C(Z(t)+D+1)`$. Iterating only a bounded number of times on this block gives

```math
                 L_i\le C\left(D+iB+\sum_{j < i}L_j\right).
```

This also holds if no new small record occurs. Induction now gives $`B+L_N\le C^{1+\Gamma}(B+D)`$ after enlarging $`C`$. This is the second inequality in (CD2).

Conversely the uniform survival neighborhood in (AF2), or (AL3) and (CD8), contains the ball of radius $`2^{-C(1+\Gamma)(B+L)}`$. The cap in (CD1) is at least $`2^{-C B}`$. This proves the first inequality. Strict survival is open and the failed starts themselves have zero distance, including at the deadline. The claims about powers follow immediately. All constants in the estimates for a compact parameter range may be bounded by finite searches. For the central estimates use rational local boxes for the stable and unstable split with strict matrix inequalities for exponential decay in adapted norms. In the unit-interval compactness step one can enclose all core starts by the closure of the bounded normalized ordinary states, an effective compact semialgebraic set with the indicated lower bound on $`h_c`$. Subdivide the variables and the closed unit time interval, certifying containment in a central neighborhood or a positive integrated cost. The proof gives an open cover by these tests. In particular the argument makes no assumption of a uniform separation of binary times in physical units.

## The input precision statement

Theorem AL with (CD2) and (CD8) proves (CD3). With $`D`$ defined by (CD1), the estimate is independent of any particular way of presenting a near collapse. For the lower bound, use nearest dyadic roundings for the answers on the given survivor, leaving half of each certified error as slack. If the distance is below both caps and sufficiently small, take a failed start within $`2d_H`$. By part 1 a surviving start within $`3d_H`$ of the given input can have positions at $`H`$ differing by more than twice the prescribed tolerance. Any transcript asking for accuracies no finer than $`8d_H`$ can be identical on these two starts. A correct algorithm cannot stop on it. If a cap is active, $`D=O(B)`$ already. When the initial location of the center is also supplied with uncertainty, a common translation separately forces $`n-O(1)`$ places for absolute positions. On a compact ordinary domain of bounded horizons this gives matching upper and lower orders $`1+n+D`$ up to additive and multiplicative constants.

Allowing variable energy or center in the definition of $`\mathcal C_H`$ gives the same upper comparison in (CD2), since it only decreases the distance. The lower comparison still follows from open survival with its quantitative radius, and the argument for necessary precision uses starts in the allowed family. In contrast, a discrete equality decision at the singular set remains necessary for some output formats. A bit bound on the surviving side does not extend the Newton equations through the singularity. $`\square`$
