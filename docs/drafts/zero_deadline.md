# Sensitivity with zero angular momentum

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [K · How the number of launches changes](collapse_count.md)
* [M · Deciding eventual collapse](negative_decision.md)
* [O · Evaluating at a possible final instant](endpoint_evaluation.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)
* [AN · Probabilities when collapse velocities merge](singular_tails.md)
* [BX · Changing only the starting velocities](endpoint_phase.md)
* [BY · Sensitivity where two launches merge](merging_endpoint.md)
* [CD · How close is a starting state to a failed prediction?](condition_distance.md)

</details>

One might require the velocity errors in an observation to respect both integrals exactly. Does this restore continuity at a known collapse time? We construct a family where the positions can converge, have a finite nonzero error, or diverge, while the placement, energy and angular momentum in each experiment are fixed.

## A one-parameter experiment

Use the isosceles system of (M2) with unit base masses, apex mass $`a`$, $`G=1`$, zero energy, zero angular momentum and fixed center at rest. Take $`r(0)=1`$. For each of the indicated masses let $`\theta_*`$ be the positive first maximum of $`\theta`$ on the ejection from $`-L`$ after the first line-up. Use this configuration as the initial placement. Write $`T_*`$ for the duration of the ejection and reverse the motion. In the incoming time direction the reference launch has shape speed zero. Give it the angular speed $`w`$ instead, using the exact radial speed

```math
              v(0)=-\sqrt{2V(\theta_*)-w^2}.
```

In Cartesian coordinates, with $`x`$ the full base and $`Y`$ the signed altitude, the initial data are

```math
 \begin{aligned}
   x&=\sqrt2\cos\theta_*, &\dot x&=\sqrt2(v\cos\theta_*-w\sin\theta_*),\\ Y&=\sin\theta_*/\sqrt{\nu}, &
       \dot Y&=(v\sin\theta_*+w\cos\theta_*)/\sqrt{\nu},
              && \nu=2a/(2+a).
 \end{aligned}
```

Take horizontal and vertical axes and split both vectors and velocities at the center. A physical velocity error is comparable to $`|w|`$.

**Proposed theorem BZ (with an interval lemma).** For $`a=1,5/2,13/5`$, as $`w\downarrow0`$ the trajectories survive forever under standard binary continuation. There are strictly positive constants $`C_i`$ depending on $`a`$ with

```math
 \begin{split}
        M&\sim C_1 w^{2/\gamma},\qquad
        T_*-t_{\min}\sim C_2 w,\qquad
        r(T_*)\sim C_3 w^{1-1/\gamma},\\ \gamma&=\frac{1+\sqrt{1+36/(2+a)}}4 .
 \end{split}  \tag{BZ1}
```

Thus the actual position error at the specified time decreases to zero for $`a=1`$, tends to a nonzero finite value for $`a=5/2`$ and grows without bound for $`a=13/5`$. For the latter two fixed choices, evaluating the endpoint under the promise that it exists is equivalent to one $`\mathrm{LPO}`$ decision, even on this one-dimensional family with nonnegative kicks. The assertions are about the point-mass equations. The small distances and high escape speeds can be physically unrealistic for bodies of positive radius.

## The incoming and outgoing branches

On the ejection from $`-L`$ toward the Euler line the angular speed is positive up to the line since $`V_\theta>0`$ on $`(-L,0)`$. It must cross. Indeed it stays between the two poles by $`v>\ell=\sqrt{2V(L)}`$. The same compactness argument as for (K4) forces the Euler equilibrium at late times. There the transverse linearization within the meridian is a focus for all three masses, since $`a<55/4`$. The real linear coordinates of a focus have angular speed bounded away from zero also in a small nonlinear neighborhood. There is a first strict maximum after crossing, at some $`\theta_*\in(0,L)`$ with $`V_\theta(\theta_*)<0`$. Similarity normalizes the final size to one.

Parameterize the ejection near this maximum by $`\tau`$, restoring unit final size each time. In the reversed launch coordinate $`w`$ the exact collapse curve and duration satisfy

```math
 \begin{aligned}
  \theta_{\rm col}(w)&=\theta_*+\frac{w^2}{2V_\theta(\theta_*)}
                                             +O(w^3),\\ T_{\rm col}'(0)&=\frac{1-3v_*T_*/2}{-V_\theta(\theta_*)}<0 ,
                      \qquad v_*=\sqrt{2V(\theta_*)}.
 \end{aligned}  \tag{BZ2}
```

Indeed $`dw/d\tau=-V_\theta`$ at the maximum, and $`(t/r^{3/2})'=1-3v(t/r^{3/2})/2`$. The sign follows by integrating $`1/v`$ with weight $`e^{3s/2}`$ over log radius $`s\le0`$, since the ejection speed $`v`$ has been strictly increasing.

Use the incoming chart near $`-L`$. Its single growing exponent in log-radius loss is $`\gamma`$ of (BZ1) since $`V''(L)/V(L)=9/(2(2+a))`$. The mismatch on a fixed section is a local defining function of the meridional collapse curve. Indeed $`r`$ decreases strictly along the reference after launch, so transport between radial sections is an ordinary diffeomorphism. Thus at the given placement the mismatch has a nonzero constant times $`w^2`$ as its leading term. The sign chooses the incoming unstable branch toward the negative base binary. For a direct check, the change at fixed $`w`$ from the collapse curve to the given placement is in the direction of increasing $`\theta`$. Its oriented area with the meridional flow vector first at the turn has sign $`-V_\theta>0`$. This sign is preserved under finite flow, including a positive time change, or by taking sections in the autonomous shape plane. At $`-L`$ the reference tangent points toward decreasing $`\theta`$ and increasing angular speed. The unstable line has positive slope. Positive area therefore selects decreasing $`\theta`$ on the unstable branch.

Take a small fixed exit value of the mismatch. In (AD4) restricted to the meridian its logarithmic derivative is $`\gamma+O(|x|+|h|)`$, with $`h`$ the scalar mismatch. The end estimates (AD6) show that the integral of the error has a finite limit as exit recedes. Indeed the entrance and translated terminal orbits converge on bounded lengths and the middle integral is uniformly exponentially small as the two collars grow. Thus the exit size $`\rho`$ divided by $`w^{2/\gamma}`$ tends to a strictly positive number. Compared with the exact member of the collapse curve at the same $`w`$, the entrance changes by $`O(w^2)`$ and the growth up to exit costs at most $`C e^{\gamma s}`$ in the meridian as in (AM2). The clock weight $`e^{-3s/2}`$ makes the time error $`O(w^2)`$, including the omitted tail of order $`\rho^{3/2}`$. This proves the time estimate in (BZ1) with $`C_2=-T_{\rm col}'(0)`$, provided the normalized limiting exit turns at finite time.

The following escape test proves that turn and gives positive final binding. By (BX3) and (BX4) it follows that $`M/\rho`$ tends to a positive number and $`r(T_*)\sqrt\rho/w`$ tends to $`C_2 |V_\infty|>0`$ in the exit normalization. This proves (BZ1).

## A scalar escape test

At $`a=1`$ use the outward calculation of Theorem O. For the other two masses use (M4) on $`[-m,0],[0,m],[m,p]`$, beginning on the unstable branch from $`-L`$. At $`p`$ the angle has reached $`L`$ moving toward the positive binary. Reflect the angle, keeping the radial speed. In this chart repeat $`[-m,0]`$ and then use $`[0,m]`$. The latter interval is still in the **outer** sector. The same strict scalar barriers as for Theorem M justify every cell. The rational calculation (`verify_spiral_return.py`) with 4096 cells per piece gives the following outward bounds for $`1000v`$.

| $`a`$ | First binary | First $`m`$ | $`p`$ | Second binary | Cell |
|:--|--:|--:|--:|--:|--:|
| $`5/2`$ | $`(-2970,-2963)`$ | $`(-1641,-1632)`$ | $`(1731,1742)`$ | $`(3043,3053)`$ | 3434 |
| $`13/5`$ | $`(-3043,-3036)`$ | $`(-1711,-1702)`$ | $`(1739,1750)`$ | $`(3066,3075)`$ | 3794 |

The last column gives a cell with lower bound above $`\ell`$. The upper barriers through the second binary are strictly below $`\ell`$, and the final crossing is strictly before the reflected $`m`$. A regular turn on this last piece already requires $`v>\ell`$. An ordinary asymptotic stop away from the poles would require a central shape, which does not occur on this piece. As in Theorem O the orbit is then confined to an outer sector and $`v`$ is unbounded. At a sufficiently large value of $`v`$ the short pair is the base, the exterior speed is strictly positive in the outward direction and bounded below permanently in units of the normalized exit. This follows either by (AD2)'s escape estimate or by the scalar estimate below. The strict escape persists at the nearby normalized exits. This completes the dynamical proof.

For the decision assertion use a computable reference and search for arbitrarily small positive kicks with $`r(T_*)`$ separated from zero by a common positive rational. Such a rational exists by (BZ1), and may be hard-coded in a reduction for the fixed physical problem. Strict survival and the open test of the radius are semidecidable. Use the first nonzero digit of a stream to select a kick as at the end of Theorem BY. The converse again uses the strict-survival question. In particular fixing the value of angular momentum to zero does not provide a general algorithm for the promised endpoint.

## A computable reference with its physical clock

Here are the numerical certificates for the experiment. They also specify the reference without a shooting guess for an exact collapse. We use [deadline.py](../../checks/src/deadline.py). First reflect the ejection so its angle begins at $`L`$ and put $`x=1-\tan\theta/\tan L`$, $`s_L=\sin L`$, $`c_L=\cos L`$. Until the first line-up,

```math
 \begin{split}
 A^2&=1-2s_L^2 x+s_L^2 x^2,\qquad B^2=1-3x/2+3x^2/4,\\ g&=2 A^2/(s_L c_L),\quad 2V=(\sqrt2/c_L)A(1+2a/B),\\ (g v_x)^2+v^2&=2V,\quad v_x>0,\qquad
       g^2 v_x d_x+3v d=2,\quad d=t/r^{3/2}.
 \end{split}  \tag{BZ3}
```

Indeed $`x_\tau=-g\theta_\tau/2`$ and $`-g v_x=\theta_\tau`$. The initial $`v,d`$ are $`\ell,2/(3\ell)`$. Form polynomials $`P,D`$ of degree $`n`$ by matching these equations, taking $`P_1=0`$ and the positive root for $`P_2`$. With $`Q=gP'`$, the divisors at degree $`j`$ for $`P_j`$ ($`j\ge3`$) and $`D_j`$ ($`j\ge1`$) are $`2\ell+2j g_0 Q_1`$ and $`3\ell+jg_0 Q_1`$, respectively.

On $`[0,x_0]`$, $`x_0=1/64`$, verify $`P>0`$, $`Q\ge q x`$ with $`q>0`$ by coefficients. Bound $`|2V-P^2-Q^2|\le e x^2`$ by absolute coefficients starting at degree two and Cauchy's bound on the analytic tail of $`2V`$. On the complex disk $`|x|\le1/4`$ the triangle inequality gives $`|A|<2`$, $`|1/B|<2`$, so the upper bound used is $`2(\sqrt2/c_L)(1+4a)`$. As in the proof following (AN12), $`g>1`$ and positive damping give $`|v-P|\le b x^2`$ with $`b=e/(2q)`$. Rationalizing the square then gives

```math
             |g v_x-Q|\le [e+b(2\|P\|+b x_0^2)]x/q .
```

Use the coefficient sum for $`g Q D'+3P D-2`$ and the two errors above to bound $`|g^2 v_x D'+3vD-2|\le e_d`$ over the interval. Then $`|D-d|\le e_d/(3\ell)`$ by scalar comparison, since $`v\ge\ell`$. These estimates use the actual orbit on the real segment and do not assume convergence of the formal series. Integrate the resulting enclosure by the angular equations (M2) with zero energy and the clock equation in (BZ2), testing the order and transversality of the first line-up and turn. A polynomial system uses $`s=\sin\theta,c=\cos\theta,c^{-1},H=(1+2s^2/a)^{-1/2}`$ in addition to the two speeds and $`d`$. Reflect back at the turn.

## Certifying the measurement without counting every binary

For the incoming perturbation set $`z=c\theta_\tau`$, $`b=\sqrt r`$ and $`d\tau=c\,d\sigma`$. Along with $`s,c,H`$ as above the polynomial equations are

```math
 \begin{split}
 s'&=cz,\quad c'=-sz,\quad H'=-2scz H^3/a,\qquad b'=bvc/2,\quad t'=b^3 c,\\ z'&=-s/\sqrt2-4\sqrt2\,a s c H+s c v^2-4\sqrt2\,s c^3 H^3-cvz/2,\\ v'&=1/\sqrt2+2\sqrt2\,a c H-c v^2/2 .
 \end{split}                                                    \tag{BZ4}
```

These follow by differentiation and the energy identity. At a base binary $`c=z=0`$, $`c''=1/\sqrt2`$, so this gives the same returning gap and cubic clock as ordinary analytic regularization. The minimum is the unique zero of $`v`$. A change in angular direction from toward the binary to away from it while the orbit stays in an outer sector requires a binary there by the sign of $`V_\theta`$ at an ordinary turn. Enclose this change between two ordinary parameter values. The polynomial residual and variational transport use the same certified engine as the all-pairs flow.

At a later ordinary test point $`t_0<T_*`$ let $`Y_0`$ be the absolute altitude, with outward speed $`V_0`$. These are obtained from $`b^2 |s|/\sqrt{\nu}`$ and $`\mathop{\mathrm{sgn}}\nolimits(s)(v s+z)/(b\sqrt\nu)`$. Put $`m=2+a`$. A positive $`V_0`$ with $`W=V_0^2-2m/Y_0>0`$ guarantees permanent escape, since

```math
             Y''=-m Y/(Y^2+x^2/4)^{3/2}\ge-m/Y^2
```

with $`x`$ now the full base. Thus $`Y'\ge\sqrt W`$, and energy gives $`x\le X=2/(\nu W)`$. In detail the inner energy is $`x'^2/4-1/x`$, the outer kinetic energy $`\nu Y'^2/2`$, and the remaining potential magnitude is at most $`2a/Y=\nu m/Y`$. Its subtraction leaves binding at least $`\nu W/2`$. Moreover

```math
      0\le \frac{d}{dY}(Y'^2-2m/Y)\le\frac{3m X^2}{4Y^4}
```

by $`1-(1+q)^{-3/2}\le3q/2`$. Therefore with $`\Delta=T_*-t_0`$,

```math
 \begin{split}
 Y_0+\sqrt W\Delta\ \le\ Y(T_*)\ \le\ Y_0+\sqrt{W+mX^2/(4Y_0^3)}\Delta
             +\frac mW\log(1+\sqrt W\Delta/Y_0).
 \end{split}  \tag{BZ5}
```

Use the upper bound on $`Y'^2-2m/Y`$, concavity of the square root, and integrate the remaining $`m/(\sqrt W Y)`$ term with the lower bound on $`Y`$. Finally $`r^2=\nu Y^2+x^2/2`$. Every contact-free subinterval has length at most $`2 X^{3/2}`$ since $`x''\le-2/x^2`$ and the midpoint base is at most $`X`$. Thus at least $`\lfloor\Delta/(2X^{3/2})\rfloor-1`$ further base collisions are guaranteed without stepping through each of them. The estimate also applies when a binary occurs at the instant of measurement.

## Numerical enclosures

The verification (`verify_deadline.py`) makes all tests before decimal printing. With $`\nu=2a/(2+a)`$, unit initial mass radius and $`w=0`$, the respective pairs (altitude divided by base, time to collision) are approximately

```math
 \begin{array}{rll}
  a=1 & (0.133145780280610,&0.253452958674165),\\ a=5/2 & (0.067040595907444,&0.169374790053547),\\ a=13/5 & (0.064336300659944,&0.166343297264811).
 \end{array}
```

All displayed entries are within $`3\cdot 10^{-15}`$. In the following table the entries are **lower and upper bounds on $`10^9 r(T_*)`$** at $`w=2^{-k}`$.

| $`a`$ | $`k=16`$ | $`k=32`$ | $`k=64`$ |
|:--|--:|--:|--:|
| $`1`$ | $`6033480,6033530`$ | $`1403860,1403880`$ | $`75990,75991`$ |
| $`5/2`$ | $`2714110,2714250`$ | $`2713380,2713510`$ | $`2713380,2713510`$ |
| $`13/5`$ | $`1090490,1090580`$ | $`1181500,1181580`$ | $`1390250,1390350`$ |

For $`a=13/5`$, $`k=128`$ the same tests give

```math
 \begin{split}
  1.157\cdot10^{-80} < M<1.158\cdot10^{-80},\\ 0.00192491 < r(T_*)<0.00192505 .
 \end{split}
```

There are more than $`10^{74}`$ base binaries after the last integration cell and before measurement. This count is a lower bound by concavity, with no individual times returned. The exponent of divergence here is quite small. The asymptotic conclusion follows from the dynamical argument, with the interval lemma supplying the strict escape.

For the first three columns the two clock calculations use 384 and 448 fractional bits and degrees 72 and 80 in (BZ3). The incoming cells have widths $`1/40,1/46`$ in (BZ4) and orders 64 and 68. For the last case use 704 and 736 bits, degrees 135 and 142 for the initial series, incoming widths $`1/42,1/48`$ and orders 101 and 106. The two passes use 3963 and 4529 incoming cells. The enclosures of the minimum, its time and the final radius intersect in each pair of tests. As an additional check at $`k=16`$ the same initial states are embedded on tilted axes in three-space with a moving center. The all-pairs flow using the three Cartesian position and velocity vectors, without the symmetry reduction, gives overlapping enclosures of the minimum and its time in 96, 137 and 139 cells, respectively.

Finally consider the change of placement permitted by Theorem CD. Take the unit equilateral triangle with unit masses, positive altitude and $`G=1`$, and the inward radial motion collapsing at $`T=2/(3\sqrt6)`$. First change angular speed to $`2^{-k}`$ at the exact same energy in the formula above. Then multiply the positions relative to the center by $`b^2`$ and velocities by $`1/b`$, $`b=1-2^{-k/4}`$. Evaluate at the **unchanged** $`T`$, using (BZ5) at time $`T/b^3`$ before multiplying the answer by $`b^2`$. At $`k=48`$ the size lies between 646 and 647. At $`k=112`$ it lies between 2291899 and 2291912. In the latter experiment the change in the initial size is less than $`2^{-27}`$, and more than $`10^{35}`$ binary returns separate the escape test from the final observation. These particular numerical examples include binary collisions.
