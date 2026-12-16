# Prediction with very different masses

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [BT · When a light body needs exceptional precision](light_scattering.md)

</details>

An asteroid between two stars and two planets orbiting one star can have very different prediction costs, even if the ratio of largest to smallest mass is the same. We allow every positive mass ratio and retain the analytic binary continuation. There is a sharp worst-case precision law on bounded physical scales.

## Statement

Keep the length unit. With $`M`$ the sum of masses, use mass unit $`P`$ and time unit $`(GM)^{-1/2}`$, where

```math
 P=\frac{\sum_{i < j} m_i m_j}{M},\qquad
 \Lambda=\sqrt{P/m_{\min}}\asymp\sqrt{m_{\rm middle}/m_{\min}} .
                                                               \tag{BS1}
```

Indeed $`m_{\min}\le P`$ and $`m_{\rm middle}/3\le P\le 3m_{\rm middle}`$. From now on write the variables in these units, so $`P=1`$, $`GM=1`$ and the equilateral shape potential $`\kappa=1`$. Use centered energy and angular momentum, and put $`\ell_0=\min r_{ij}(0)`$, $`R=\sqrt I`$,

```math
 \begin{split}
 B_g&=2+\left\lceil\log_2(2+H+R(0)+1/\ell_0+E_++1/\min_{[0,H]} R)\right\rceil,\\ \Gamma&=H E_-^{3/2},\qquad \mathcal T=\int_0^H R^{-3/2}\,dt .
 \end{split}                                                    \tag{BS2}
```

Let $`B`$ include $`B_g`$ and the bit lengths of the scales of the original positions, velocities, $`G`$, masses and reciprocal $`G`$ and masses. For a list of positive scales one may just add $`\lceil\log_2(2+\text{sum of scales})\rceil`$, taking magnitudes for vectors. No bounds on pair proximity along the run are used. Query times are rational in the original units. Include their encoding lengths in the work.

**Proposed theorem BS.** Take arbitrary positive masses and gravity, ordinary initial states in a fixed plane or in space, and any strict prefix $`[0,H]`$ before total collision. For all three tasks in Theorem AA, including extrema on closed windows, the bit work is polynomial in

```math
                   n+B+\Lambda(1+\Gamma)
```

with absolute constants. The following more precise bounds use $`m`$ large steps. The bit work is polynomial in $`n+B+m`$, the number of input places after the point needed in any real datum is $`O(n+(1+m)B)`$, and

```math
             m\ \lesssim\ 1+\Lambda\min\{(1+\Gamma)B_g, B_g+\mathcal T\}.
                                                               \tag{BS3}
```

In $`B_g`$ one can replace $`1/\min R`$ by $`1/|J|`$ for $`J\ne0`$. One can also replace $`B_g+\mathcal T`$ by $`B_{g,0}+\mathcal T`$ in (BS3) and in the resulting work and precision bounds, where $`B_{g,0}`$ omits $`1/\min R`$. No sign or zero test on $`J,E`$ is required by the algorithm.

In particular the positive and zero energy polynomial-time theorem for nonzero angular momentum on ordinary rational data holds if the middle-to-smallest mass ratio is polynomially bounded in the input length. The largest mass may be exponentially larger than both others. At bounded $`H,R(0),1/\ell_0,|E|,1/|J|`$ and $`B=O(\log(2+\Lambda))`$, we have $`m=O(1+\Lambda)`$ and the sufficient input precision is

```math
                    O(n+\Lambda\log(2+\Lambda)).               \tag{BS4}
```

Theorem BT gives the matching necessity in the real-name model at fixed output tolerance. This precision obstruction does not assert a time lower bound for short rational encodings.

## Mass-independent size bounds

Write $`D=\max r_{ij}`$ for diameter. The potential and inertia have the same weights,

```math
 w_{ij}=m_i m_j/M,\quad \sum w_{ij}=1,\quad
 U=\sum w_{ij}/r_{ij}\ge1/R,\qquad R^2=\sum w_{ij}r_{ij}^2 .
```

For any selected pair set $`x=q_j-q_i`$, $`r=|x|`$, let $`y`$ point from its center of mass to the remaining body, and write $`\mu,\nu`$ for the two reduced masses. Put $`p=G(m_i+m_j)`$, so $`0<p\le1`$. We have

```math
 \tfrac1{2\Lambda^2}\le\mu,\nu\le1,\qquad
 R^2=\mu r^2+\nu |y|^2,\qquad R\le D\le\sqrt2\Lambda R .
                                                               \tag{BS5}
```

The upper bounds follow from $`\mu p=w_{ij}`$, $`\nu=1-w_{ij}`$ and $`\mu\le P=1`$ by the reduced-mass formula. Use the diameter pair for the upper bound on $`D`$. In particular we need no lower bound on $`p`$ independent of the masses.

Here is a useful strengthening of (AA2). If $`R\ge b`$ so far and $`0<b\le \ell_0`$, we have

```math
 |I'|+|J|\lesssim \sqrt R+R\sqrt{E_++1/b}.                     \tag{BS6}
```

Where all gaps are at least $`b/8`$, this follows by the energy and mass Cauchy inequalities. On each episode with gap $`r<b/8`$ the other distances and $`|y|`$ are at least $`7b/8`$ and comparable to one another. Here $`|\ddot y|\le C/|y|^2`$, also through binary collision. At entry $`u=\sqrt\nu|\dot y|\lesssim\sqrt{E_++1/b}`$. It stays so. On an excursion with $`u>A=C_1\sqrt{E_++1/b}`$ for sufficiently large $`C_1`$, $`(|y|^2)''\ge A^2/\nu`$. Integrating on either side of the minimum on any closed part of the excursion shows that the change in $`\sqrt\nu\dot y`$ is bounded by $`C_2\nu/(bA)<A/2`$. Thus $`u`$ cannot reach $`2A`$.

For the inner term, use

```math
 h=\mu\left(\tfrac12|\dot x|^2-p/r\right)
    = E+U_{\rm out}-\nu|\dot y|^2/2 .
```

The right side defines $`h`$ at a binary. As $`U_{\rm out}\lesssim 1/b`$, both inner contributions are bounded using
$`\mu r|\dot x|\lesssim\mu\sqrt{pr}+\sqrt\mu r\sqrt{E_++1/b}`$. We have $`\sqrt\mu r\le R`$ and $`\mu\sqrt{pr}\le\sqrt R`$, proving (BS6). Integrating the bound on $`|R'|`$ at $`b=\min(\ell_0,\min R)`$ gives $`R+1/R+|I'|\le 2^{O(B_g)}`$. The same argument bounds $`u`$ for a pair within a fixed factor of the shortest at any step start, by energy if no gap is small and by using a smaller $`b`$ to allow the fixed factor. At a first touch $`R=b`$, the right side of (BS6) is $`O(\sqrt b+b\sqrt{E_+})`$. This proves the spin substitute in (BS2), uniformly in the masses. In particular an initial nonzero spin excludes finite total collision.

## Time allowance for a local map

Use comparable gaps if every gap exceeds a sufficiently small fixed fraction of $`D`$. Otherwise take the unique short pair in a hierarchy. The two tests have a fixed overlap. In the following formulas $`R,D`$ on the right are frozen at step start. Put $`u=\sqrt\nu |\dot y|`$ in the hierarchy, and use $`u=0`$ at a comparable start. Define

```math
        V^2=E_++1/R+u(0)^2,\qquad S=D/(\Lambda V),\qquad
                S\lesssim R/V,\quad S^2/D^3\le 1 .               \tag{BS7}
```

All the scales in (BS5)–(BS7) that are used for division, including $`p`$, and their reciprocals are at most $`2^{O(B)}`$. This statement omits $`u`$, which can be zero. Constants in the estimates below are absolute.

For time $`\delta S`$ with a sufficiently small fixed $`\delta`$, we claim that the diameter and weighted radius stay comparable to their initial values and

```math
 |I'|\lesssim RV,\qquad 4E_++2U\gtrsim V^2 .                   \tag{BS8}
```

At comparable gaps, the relative speeds are at most $`C\Lambda V`$ by energy, $`|\ddot q_i|\lesssim 1/D^2`$, and the claim follows immediately by small displacement and $`U\ge1/R(t)`$. The scaled analytic field in length unit $`D`$ and time unit $`S`$ is uniformly bounded on fixed complex neighborhoods. Common translation is always handled separately.

In the hierarchy (AA7) holds with $`D`$ in its force bounds and with absolute constants. In fact both exterior accelerations are bounded by $`C/D^2`$, their difference by $`Cr/D^3`$. We have $`|\dot y|\lesssim\Lambda V`$ initially and this persists with $`|\sqrt\nu(\dot y(t)-\dot y(0))|\lesssim\delta V`$. Also $`r|\dot x|\lesssim\sqrt{pr}+r\Lambda V`$ by the exterior formula for $`h`$. Integration of $`(r^2)'`$ gives a change of $`O(\delta D^2)`$. These estimates close the small-displacement conditions on $`y`$ and $`r`$ by choosing the hierarchy threshold sufficiently small and then $`\delta`$ small. The weighted estimate in (BS6) with $`1/b`$ replaced by $`C/D`$ in the inner term gives $`|I'|\lesssim\sqrt{R(t)}+R(t)V`$. Stopping at a factor-two change of $`R`$ shows this is impossible in time $`\delta S`$ for small $`\delta`$, since $`S\lesssim R/V`$. Finally $`u(t)^2/2\le E_++U`$ and $`U\ge1/R(t)`$, giving (BS8). The estimates extend through binary times by regularization. Existence for this short interval also follows from the positive lower diameter and binary continuation.

We choose a full step to have duration bounded above by $`\delta S`$ and below by $`c S`$ for a small absolute $`c>0`$. The integral in (AA5) is bounded by $`C(1+\Gamma)B_g`$ with absolute $`C`$, by (BS6) and the proof of (AA4)–(AA5) with $`\kappa=1`$. Each full step uses at least

```math
                  c'\frac{S V^2}{RV}=c'\frac{D}{\Lambda R}
                                 \ge c'/\Lambda               \tag{BS9}
```

of that integral by (BS8). This proves the first count in (BS3).

## The bound using the running size

For $`E\le0`$, or on a region $`E_+R\le C_0`$, we use a weighted version of the fast-ray argument. Whenever the maximum gap is $`D`$, consider **every** pair with $`r<\epsilon D`$, using a sufficiently small fixed $`\epsilon`$ containing the hierarchy test. At most one exists. Define $`U_y=\sqrt\nu |\dot y|`$ there and set it to zero elsewhere. Suppose that at a point with $`E_+ R\le C_0`$ we have $`u_*^2 R>A`$ with $`u_*=U_y`$, for sufficiently large $`A`$ depending only on $`C_0`$. Then $`h\le -c u_*^2`$, so $`r\lesssim u_*^{-2}`$ and $`\sqrt\nu |y|\asymp R`$. In any direction of time with $`y\cdot\dot y\ge-|y||\dot y|/4`$ in that direction, the whole ray at elapsed time $`s`$ satisfies

```math
 \sqrt\nu |y(s)|\asymp R+u_*s,\quad
 \sqrt\nu |\dot y(s)-\dot y(0)|\le u_*/4,\qquad
                r(s)\lesssim u_*^{-2}.                        \tag{BS10}
```

Here $`R`$ is the starting size. The free line in $`\sqrt\nu y`$ has magnitude at least $`\sqrt{3/8}(\sqrt\nu|y(0)|+u_*s)`$. As long as the position error is less than one tenth of the expression in parentheses, the velocity error is at most $`u_*/4`$ and the pair stays short, the energy bound again gives $`r\le C/u_*^2`$. The weighted acceleration is at most $`C\nu^{3/2}/(R+u_*s)^2`$. Its integral is at most $`C'/(Ru_*)`$. This strictly improves the bounds on velocity, position and relative gap and proves (BS10). In particular the same pair stays short.

For $`E\le0`$, the integral of $`U_y/R`$ on the set $`U_y^2 R>A`$ is $`O(B_g)`$. Use the forward estimate on points with $`y\cdot\dot y\ge0`$ starting arbitrarily close to their infimum in time and the backward estimate on the others starting arbitrarily close to their supremum. Indeed on either entire ray cut to the run, the integral is bounded by $`C\log(1+Hu_*/R)`$, which suffices by (BS6) and its proof. On the rest of the run $`U_y/R\lesssim R^{-3/2}`$. In a hierarchy step where $`u(0)^2R`$ exceeds a sufficiently large constant, the pair stays below the larger threshold for $`U_y`$, which remains comparable to $`u(0)`$ by the displacement estimates. At all other steps $`V\lesssim R^{-1/2}`$. Charging each such step to $`\int (R^{-3/2}+U_y/R)\,dt`$ as in (BS9) gives the second count in (BS3). For $`E>0`$ it follows from the first count.

Finally choose $`R_*=2^{-C B_{g,0}}`$ well below $`R(0)`$ with $`E_+ R_*\le1`$. At $`R\le R_*`$ and $`I'\le0`$ the high-speed alternative of (BS10) is impossible. Indeed $`\mu r|\dot x|\lesssim 1/u_*`$ by $`h<0`$ and the gap bound. Thus $`\nu y\cdot\dot y\le C'/u_*`$ and the backward direction obeys the hypothesis of (BS10). Its velocity at the original start would contradict the initial kinetic bound $`E_++1/\ell_0`$. On this decreasing part of the run $`|I'|\lesssim \sqrt R`$ by the inner estimate and $`U_y\lesssim 1/\sqrt R`$, or directly by energy if all gaps exceed $`\epsilon D`$. Integrating $`|\dot R|/R\lesssim R^{-3/2}`$ just on decreasing portions below $`R_*`$ gives $`B_g\lesssim B_{g,0}+\mathcal T`$ as asserted.

## The small Kepler coefficient

It remains to construct the large steps with the stated precision. A very massive distant body can make the pair coefficient $`p`$ extremely small even for $`\Lambda`$ close to one. Replacing the constants of (AA9) by lower mass bounds would lose the result. We use true Kepler units for the inner pair. Put $`e=h/\mu`$ and define

```math
 a=(pS^2)^{1/3}\le D,\qquad
 Z=\max\{a,r(0),S\sqrt{e(0)_+}\}\lesssim D .
```

Use the exterior energy formula even at a binary. On the allowance in (BS7), reducing $`\delta`$ if necessary, we have

```math
 r\le2Z,\qquad
 |e-e(0)|\lesssim\delta Z^2/D^3,\qquad
             |r^2-r(0)^2|\lesssim\delta Z^2 .                  \tag{BS11}
```

In fact while $`r\le2Z`$ and $`e_+\le 2Z^2/S^2`$ we have
$`r|\dot x|\lesssim\sqrt{pr}+r\sqrt{e_+}\lesssim Z^2/S`$. Integration gives the third estimate and $`e'=\dot x\cdot f`$ gives the second, which closes the assumptions since $`S^2/D^3\le1`$. Step starts can be normalized to dyadic scales within small fixed factors in this argument.

In length unit $`b`$ and time unit $`t_b=(b^3/p)^{1/2}`$ the inner dynamics have unit Kepler coefficient and specific energy $`\eta=be/p`$. In (AA9) set $`p=\mu=1`$, $`h=\eta`$, and use the scaled perturbing acceleration

```math
                 f_b=b^2 f/p=O(b^3/(pD^3))=O(t_b^2/D^3)         \tag{BS12}
```

on bounded scaled inner states in a hierarchy. We always restrict to a neighborhood where the exterior gaps stay separated on scale $`D`$. The bound holds on a fixed complex enlargement in scaled variables. For clarity, writing the two exterior vectors in units $`D`$ as $`Y+c_1(b/D)X`$ and $`Y+c_2(b/D)X`$, the difference of their inverse-cube vector fields has a factor $`b/D`$. To remove it algebraically, factor the difference of the two cubes of lengths and write the length difference as the squared-length difference divided by the sum. That sum is bounded away from zero on the enlargement. All remaining factors are bounded on the needed charts. Thus (BS12) uses small **coefficients** as well as a small real force. Use $`y/D`$, $`\dot y S/D`$ as exterior state throughout. The scaled exterior acceleration in time $`S`$ is bounded by $`C S^2/D^3`$. Fix a sufficiently small absolute $`\rho_0>0`$ for the fast passage below, then take $`\delta`$ sufficiently small. We discuss the cases in turn.

* If $`Z\le C_3 a`$ and $`e(0)\ge -A p/a`$, use $`b=a`$, $`t_b=S`$. Both $`\eta`$ and $`r/a`$ are bounded and (BS12) applies. The scaled lift and its derivative are bounded by (AA9). Fixed short parameter pieces advance time by at least a fixed fraction of $`S`$ by its cubic clock estimate. Here $`C_3`$ is sufficiently large and then $`A`$ sufficiently large, both absolute.
* If $`Z>C_3 a`$ and $`r(0)\ge \rho_0 Z`$, then $`r\asymp Z`$ and $`|\dot x|\lesssim Z/S`$ by (BS11). Use an ordinary analytic step in length $`Z`$, time $`S`$. The inner Kepler coefficient is $`(a/Z)^3`$ and the tidal coefficient is bounded by $`C S^2/D^3`$.
* For $`Z>C_3a`$ and $`r(0)<\rho_0 Z`$, $`e(0)=Z^2/S^2`$ and $`e(t)\asymp e(0)>0`$. Put $`b=p/e(0)=a^3/Z^2`$, $`t_b=bS/Z`$. At $`r\le 2b`$ use (AA9) in these units with bounded $`\eta`$ and (BS12). At $`r>2b`$ use ordinary short pieces with length unit the current gap $`d`$ and time unit $`dS/Z`$. The speed is bounded in these units, the Kepler coefficient is $`b/d\le1`$, the tidal coefficient at most $`C(dS/Z)^2/D^3`$. A fixed small fraction of this time unit is admissible. On the allowance $`(r^2)''=4e+2p/r+2x\cdot f\ge c Z^2/S^2`$, since $`r^2/Z^2`$ can be kept small by the choice of the starting ratio and $`\delta`$. Indeed $`2|x\cdot f|\le 2Cr^2/D^3\le 2C(\rho_0^2+C'\delta)e(0)`$ by (BS11) and $`S^2/D^3\le1`$. It follows as in (AA10) that there are boundedly many lift pieces and boundedly many ordinary pieces per dyadic gap range. There are $`O(B)`$ ranges. Stop upon reaching a small fixed fraction of $`S`$, allowing a fixed band before the end of the allowance.
* In the remaining case $`e(0)<-A p/a`$ use $`b=p/|e(0)|`$ and $`d=t_b/S=(b/a)^{3/2}`$. Now $`e`$ remains negative, $`\eta`$ stays near $`-1`$ by (BS11) and $`r\lesssim b`$. Use the phase of (AA11), $`\omega=\sqrt{-\eta/2}`$, in the scaled lift. The terms perturbing the inner oscillator and $`\eta`$ are $`O(d^2)`$ by (BS12). Exterior changes and changes of $`(t-t_0)/S`$ per unit phase are $`O(d)`$. These estimates hold on fixed complex neighborhoods. The unperturbed phase map over $`2\pi`$ is the identity even for the nearby states with different $`\eta`$. The proof of (AA12)–(AA13) now applies with this $`d`$, giving one interpolated block of duration comparable to $`S`$ inside the allowance. Its cost has polynomial dependence on $`\log(2+1/d)`$ and working precision. No estimate of the number of revolutions from an averaged force is involved.

In the first case an enlarged bounded inner chart need not have every exterior gap separated at **all** points of the chart. The fixed complex neighborhood is taken about the actual states, where exterior separation is uniform and $`b\le D`$. In the compressed case $`b/D\le 1/A`$ gives the needed clearance around the whole model oscillator.

Here are the precision details. Reserve fixed slack in all tests, replacing the case thresholds by overlapping pairs and taking larger bounds in the short maps. In the third case the ordinary scales $`d`$ at successive short pieces are comparable. Changes to and from a lift occur at $`r\asymp b`$, so the normalized section and changes between the two representations have bounded derivatives. Each short flow has a uniform analytic enlargement in its scaled coordinates, since the coefficients just listed are bounded. Thus even $`O(B)`$ such pieces cost just $`2^{O(B)}`$ in the Lipschitz factor for a **large** step. One compressed block has a bounded state derivative on a smaller neighborhood by (AA13). Coefficient sensitivity adds at most $`2^{O(B)}`$ by the same argument as (AA14), since the number of cycles has $`O(B)`$ bits and the true derivative through any remaining sub-block is bounded. The rational rewriting in (BS12) also permits the polynomial-field Taylor algorithm of AA for small $`p`$.

Across a large-step boundary allow a factor $`2^{O(B)}`$. All algebraic scales and their reciprocals satisfy that bound. An arbitrarily short gap uses the same pair on both sides and keeps its lift, with a rescaling of $`u`$ and the energy as in AA. In this sentence $`u`$ denotes the lift vector in (AA9). Its scaled derivative uses $`w=L(u)^t\dot x/2`$ for **scaled** velocity. Under a pure change of $`b`$ with $`p`$ fixed this $`w`$ is unchanged. For an ordinary conversion the necessary gap is at least $`2^{-O(B)}`$. The same bounds hold at initialization. The unit change in (BS1) and the final reversal of units cost $`O(B)`$ bits. Accumulating the errors as in (AA14) gives $`O(n+(1+m)B)`$ input places, including the clock and position errors. The readout proof of AA applies since $`t_b`$ and $`S`$ are bounded above and below by $`2^{\pm O(B)}`$ and the scaled lift has unit Kepler coefficient. In particular the clock can have an exact stationary point at the queried time.

To retain the precision bound without knowing either scale, double a cap on the **sum** of the current bit costs of the maps, using their actual dyadic scale bounds and the short piece count in the error accumulation. At each map charge a fixed constant for a normalized short flow, $`O(B_{\rm local})`$ for a change of large step or a compressed block, with $`B_{\rm local}`$ a dyadic log range bound for its scales, and reserve a fixed multiple of $`n`$ for final accuracy. A cap exceeded or a local margin too small for this precision permits restart with doubled sum cap. The preceding estimates guarantee success at a sum cap $`O(n+(1+m)B)`$. This procedure uses no guesses about later steps. The overlap and final continuation rules in AA ensure correctness whenever it stops. This proves Theorem BS. $`\square`$
