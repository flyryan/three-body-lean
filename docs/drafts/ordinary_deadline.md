# Large errors without any collisions on nearby paths

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AN · Probabilities when collapse velocities merge](singular_tails.md)
* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)
* [BL · An error bound throughout a fall](direct_history.md)
* [BX · Changing only the starting velocities](endpoint_phase.md)
* [BY · Sensitivity where two launches merge](merging_endpoint.md)
* [BZ · Sensitivity with zero angular momentum](zero_deadline.md)

</details>

Consider three point masses falling into one another at a known time. Keep the initial triangle, energy, angular momentum and center motion **exactly fixed**. Even if we require the nearby motion to remain an ordinary solution of Newton's equations forever, arbitrarily small errors in the starting velocities can send a body arbitrarily far by that very time. This happens for three distinct masses as well.

## A fixed experiment

Use masses $`(1,1,10)`$, gravity $`G=1/(21\sqrt7)`$ and a stationary center. Set the initial mass radius $`r=\sqrt I`$ to one and the energy and angular momentum to zero. For positions in a plane use the two mass-normalized columns

```math
 X_1=(q_2-q_1)/\sqrt2,\qquad
 X_2=\sqrt{5/3}\,(q_3-(q_1+q_2)/2).
```

Use the shape $`n`$ of (BA1) and $`dt=r^{3/2}d\tau`$. On the isosceles meridian $`X/r=(\cos\theta\,f,\sin\theta\,g)`$ for two orthogonal unit vectors $`f,g`$. Eject from the upper equilateral pole toward the collinear configuration with the heavy mass in the middle. Stop at the **first minimum** of $`\theta`$ after crossing the line, normalizing $`r`$ there to one. This determines a computable ordinary initial placement $`q_*`$ and, by time reversal, a velocity $`p_*`$ collapsing at time $`T_*`$. The same scalar construction as (BZ3) applies, with the reflection retained and time converted to the specified gravity. At this placement write $`c=\cos\theta`$, $`s=\sin\theta<0`$. With $`V=rU`$ use the velocity sphere coordinates

```math
 \begin{split}
  X&=(c f,s g),\\ \dot X&=v X+w_1(s f,-c g)+w_2(s g,c f),\\ v&=-\sqrt{2V-w_1^2-w_2^2}.
 \end{split}                                                     \tag{CA1}
```

The three terms are orthogonal in the mass metric. The two contributions to spin in the last direction cancel. The reference has $`w_1=w_2=0`$. Write $`\delta`$ for the mass norm of the velocity change. Let $`M`$ be the first minimum of $`r`$ near $`T_*`$, zero on a collapse. At zero or positive energy it is the global future minimum.

**Proposed theorem CA (with an interval lemma).** For this experiment the following assertions hold.

1. All sufficiently small $`\delta>0`$ give survival past $`T_*`$ under isolated binary continuation. For some constants $`C_i>0`$,

```math
    M\ge C_1\delta^{8/3},\qquad
                    r(T_*)\le C_2\delta^{-1/3}.                \tag{CA2}
```

For **every** sufficiently small positive $`\delta`$ there is a choice in (CA1) with the simultaneous reverse bounds up to constants. These choices have no binary or triple collision at any future time. One body escapes with strictly positive asymptotic speed and the other two stay bound.
2. On this two-dimensional velocity sphere take a continuous probability density positive at the reference, supported in a sufficiently small patch. For positive constants $`C_M,C_R`$,

```math
 \begin{split}
 \Pr(M\le m)&\sim C_M m^\alpha,\qquad
 \Pr(r(T_*)>D)\sim C_R D^{-\zeta},\\ \alpha&=(5+2\sqrt{22})/8,\qquad \zeta=5+2\sqrt{22}.
 \end{split}                                                     \tag{CA3}
```

Here $`m\downarrow0`$ and $`D\to\infty`$. The part of either event that consists of ordinary trajectories forever has at least a positive fraction of its probability in the limit inferior.
3. These statements extend to continued folds at nearby masses and small signed energies. In terms of $`w=\gamma_1`$, $`W_f=\gamma_2`$ in (AD1), replace $`8/3,-1/3,\alpha,\zeta`$ by $`2/w,1-1/w,W_f+w/2,2\alpha/(1-w)`$, respectively. There are scalene placements with all masses different. By similarity one may prescribe any energy of the chosen sign, allowing the scale of the placement to change. At negative energy use the local definition of $`M`$.

For the first part no binary continuation is needed for the lower examples. In particular, even the restriction of endpoint evaluation to ordinary trajectories together with the reference collapse is discontinuous. The singular endpoint decision has degree $`\mathrm{LPO}`$ also with this restriction in the example, with the same name construction as for Theorem BY. The proof below gives strict finite tests for an open set of the large departures at arbitrarily small scales, so the search for the positive kicks can require those tests.

## A test in physical coordinates

Here temporarily use masses $`(m_0,m_1,m_2)`$ in **outer, inner, inner** order and set

```math
   x=q_2-q_1,\quad y=q_0-\frac{m_1q_1+m_2q_2}{m_1+m_2},
   \quad Y=|y|,\quad K=G\sum m_i,\quad C=Gm_1m_2.
```

Write $`\mu=m_1m_2/(m_1+m_2)`$ and $`\nu=m_0(m_1+m_2)/\sum m_i`$. Take any ordinary sample, denoted by subscript 0 in quantities depending on time. Use elapsed time from this sample. Suppose $`|x_0|<X<Y_0`$, $`\dot Y_0>0`$, and

```math
 \begin{split}
 W&=\dot Y_0^2-2K/(Y_0-X)>0,\qquad B=\nu W/2-E>C/X,\\ J&=\mu x\times\dot x,\qquad
 j=|J_0|-\frac{\mu G m_0 X^2}{\sqrt W(Y_0-X)^2}>0.
 \end{split}  \tag{CA4}
```

One may use the magnitude of any one fixed unit component of $`J_0`$ instead of the norm. In that case the corresponding absolute component will remain at least $`j`$.

For as long as $`|x|\le X`$ we have $`\ddot Y\ge-K/(Y-X)^2`$, so $`\dot Y^2\ge W+2K/(Y-X)`$ with positive derivative of distance. The outer potential is at most $`\nu K/(Y-X)`$ in magnitude. Hence the inner energy $`\mu|\dot x|^2/2-C/|x|`$ is at most $`-B`$, improving the bound on $`|x|`$. The norm of the derivative of $`z/|z|^3`$ is $`2/|z|^3`$. Taking the force difference and using $`\dot Y\ge\sqrt W`$ gives

```math
     |\dot J|\le\frac{2\mu Gm_0 X^2}{(Y-X)^3},\qquad |J|\ge j .
```

Thus there is no collision, since $`|x|\ge j^2/(2\mu C)`$, and the ordinary solution exists forever. The outer acceleration is integrable, so the outer velocity has a limit of norm at least $`\sqrt W`$. A strengthened upper separation bound is the larger root of $`B l^2-C l+j^2/(2\mu)=0`$. Any smaller upper bound obtained this way may be used again to improve $`W,B,j`$ without retesting $`B>C/X`$ at the new value. For a fixed nonvanishing component the projected pair rotates through at least $`j\,t/(\mu X^2)`$ radians in elapsed time $`t`$, by its angular speed formula.

## Certifying the exit from the equilateral neighborhood

For $`(1,1,10)`$ write $`A=n_1`$, $`b=n_2`$. The three squared gaps at $`r=1`$ are

```math
    1+A,\quad (11-A)/20+\sqrt{6/5}\,b/2,\quad
                     (11-A)/20-\sqrt{6/5}\,b/2.
```

The pole $`p`$ has $`p_1=-3/7,p_2=0,p_3>0`$. The common gap there is $`l=2/\sqrt7`$. Put $`D_i=l r/|q_j-q_k|`$ in pair order $`12,13,23`$. Thus $`D_i=(1+\beta_i\cdot(n-p))^{-1/2}`$ with the slopes in the squared-gap formulas divided by $`l^2`$. In (BA1) use

```math
    V=(D_1+10D_2+10D_3)/42,\qquad g=4\nabla V,\qquad h=0.
```

Put $`u=n'`$ and $`v=r'/r`$. On the invariant face $`r=0`$ at $`(p,0,-1)`$ use the growing directions in $`A,b`$ with rates

```math
                    w=3/4,\qquad W_f=(1+\sqrt{22})/4<2w .
```

These follow by differentiation or (AD1). The meridian has the smaller rate. Normalize the tangent displacement of $`n`$ by $`\Delta n=(a_1,a_2,-p_1 a_1/p_3)`$, multiply each mode by its rate for $`\Delta u`$, use $`\Delta v=0`$ and $`\Delta D_i=-\beta_i\cdot\Delta n/2`$. Use the amplitude parametrization with linear motion as in (BA10), with these two rates. Indeed the backward convergence argument still works since $`2w>W_f`$. The radial and tangent constraint errors in the linearized $`n,u`$ equations have rates $`0,1/2`$, and the linearized $`D_i`$ errors and $`v`$ variation are constant. Hence the redundant system also has no resonance at any degree at least two.

**Interval lemma.** The unstable trajectory specified by the two amplitudes

```math
                   a_1=-2^{-15},\qquad a_2=(13/20)2^{-28}       \tag{CA5}
```

has no binary up to $`\tau=199/10`$ from that chart point. At the end, normalize the position to radius one and the velocity by the corresponding similarity. Use the first body as the outer body and take $`X=1/4`$ in (CA4). The following intervals and inequalities hold.

```math
 \begin{split}
      1.49 < v<1.50,\quad 0.112<|x|<0.114,\qquad 1.93 < W<2.01,\\ B-C/X>0.16,\qquad j>0.11 .
 \end{split}  \tag{CA6}
```

Thus one whole open set of nearby directions with negative first amplitude escapes without binary contact.

Here and below the check is verify_zero_escape.py with the motion and escape equations (`zero_escape.py`). The degree-18 and degree-20 polynomials use 280 and 320 fractional bits. For (BA10) take the slower rate $`w`$, $`e=2^{-14}`$ and the same larger radius and Lipschitz ball. In both passes the derivative bound is below 4, the omitted part below $`3\cdot10^{-54}`$. The 682 and 1364 finite cells use Taylor degrees 45 and 47. The $`D_i`$ stay finite on every cell, which rules out a pair collision. The mutual consistency of the two paths is checked at the terminal point. To read off the two physical columns, take any unit horizontal section $`Y`$ above $`n`$ at this point. The scaled velocity is $`vY+\mathcal A(u)Y/2`$ with the symmetric Hopf matrix of (BL4). This reconstructs a zero-energy physical orbit at unit radius. Normalization at a finite point on the face means solving for the radius with the specified value there. It gives no rule for continuing a triple collision.

## Which exit directions can be reached?

We show that (CA5) lies strictly inside the set of available directions. This is important because altering the initial velocity at fixed placement need not allow every departure from a collision neighborhood.

First there is an ordinary fold at the specified launch. The first turn exists by the same argument as for (BZ2), since $`10<55/4`$. In the ejection picture the transverse derivative $`z`$ of $`b`$ off the meridian satisfies

```math
           z''+v z'/2=(4V_{bb}-4A V_A-|u|^2)z .
```

The leading coefficient on the right is positive up to the first turn. In fact on $`-3/7\le A\le1`$, with $`d^2=(11-A)/20`$, we have

```math
 \begin{split}
 4V_{bb}&=18G/d^5,\quad 0\le V_A=(G/2)(d^{-3}-(1+A)^{-3/2})\le\sqrt2 G,\\ |u|^2&\le8\left(G(1/\sqrt2+20\sqrt2)-1/2\right)<(18-4\sqrt2)G.
 \end{split}
```

Here $`v\ge1`$ and $`V`$ is maximal at $`A=1`$ along this strip of the meridian. We may start with $`z,z'>0`$ near the pole by the transverse mode of the ejection chart. Equivalently take a local section of the unstable ejection surface near the pole where the transverse component and its derivative have the sign of the corresponding positive eigenvector. Such a section exists by reflection symmetry and the tangent plane there. The integrating factor for the displayed equation preserves both strict signs. At the first turn the derivative along the meridian vanishes simply and the transverse derivative is nonzero. The time derivative in the kernel direction is nonzero by (BZ2) and the reflected kick $`w_1>0`$ has the earlier arrival sign. This argument uses the two rates at **ejection** only for their signs, not for the incoming exponents in (CA2).

Use a fixed small entry radius $`r_0`$, and the zero-spin coordinates of (AN4) on the inward leg. At fixed placement let $`d`$ be the fast amplitude at entry and let $`\lambda`$ be a kernel coordinate on the starting velocity sphere. The fast differential does not vanish. Along the meridian the transverse variational equation decouples by symmetry. Its collapsing line has nonzero transverse **position** component at the starting section by the preceding positivity. Hence a pure transverse velocity there has nonzero growing component. The slow coordinate is independent of that direction to first order by the same reflection. In the entry change of variables one can respect the reflection by using its two invariant lines along the reference. The flag construction in (AN4) then has no mixing there. The zero set of both mismatch coordinates in the enlarged placement and velocity space is a submanifold cut out transversely, by ordinary flow transport to the entry section. The fold test therefore gives

```math
      u_f=d,\qquad
      u_s=c_0\lambda^2+O(|\lambda|^3+|d\lambda|+d^2),\qquad c_0<0 .
                                                                    \tag{CA7}
```

For the sign use the oriented meridian argument of (BZ2). After reflection the unstable direction has increasing angle at the upper pole, hence decreasing $`A=\cos(2\theta)`$. Normalize $`\lambda`$ to point in the direction $`w_1>0`$ along the kernel.

For nearby folds the same statement holds with a linear term $`c_1 d`$ in the slow equation. Indeed the order-two test and the fast differential persist, and the slow second derivative on the fast zero set retains its sign. To see that such nearby folds exist, use the Jacobian of the two-dimensional placement projection at fixed endpoint radius, as in the proof of (BY8). Its derivative along the meridian is nonzero at the turn. The implicit function theorem continues its zero set in the transverse variable, energy and masses. For the base masses held equal, the transverse derivative changes the two legs differently and the base is distinct from either. Thus arbitrarily close continued folds have three unequal sides, which persists on a further perturbation to three unequal masses. The time derivative along the kernel remains nonzero. All this takes place on a compact ordinary portion and in a hyperbolic chart at the pole. The passage through the line is a regular physical event.

Take $`\epsilon=e^{-S}`$ and set

```math
                 \lambda=\epsilon^{w/2}L,\qquad
                 d=\epsilon^{W_f}F .
```

In a small neighborhood $`1/2<w<1<W_f<2w`$. There is no quadratic resonance, and (AN5) gives the limiting amplitudes $`(c_0L^2,F)`$. The convergence is uniform on bounded sets, and a bounded set of rescaled amplitudes gives bounded $`L,F`$, by absorbing the small higher terms of (CA7). In particular each sign of $`L`$ realizes the entire open half-plane with negative first coordinate.

To identify these amplitudes with (CA5), set the tangent basis in (AN4) to the two unit changes in $`A,b`$ specified above. The scaling limit of (AN6) approaches the negative rest point in translated log radius loss $`\sigma`$ as $`\sigma\to-\infty`$. Its growing coordinates have leading terms $`a_i e^{\gamma_i\sigma}`$ by the integral proof of (AN6). On this limiting unstable surface the stable components are quadratic and the coordinate change is tangent to the identity. The quadratic error is $`O(e^{2w\sigma})`$ before the change of clock. Moreover $`d\sigma/d\tau=-v=1+O(e^{2w\sigma})`$. Choose the additive constant of $`\tau`$ so that $`\sigma-\tau\to0`$ there. Since $`W_f<2w`$, the identical amplitudes give the leading two terms in the analytic chart for (CA5). They determine that trajectory uniquely. A different choice of additive constant changes the amplitudes along their common scaling orbit and preserves the accessible half-plane.

The finite part of this limiting trajectory has no binary, and the last test (CA6) is strict. Both properties persist under normalized perturbations of its initial data, masses and energy. The infinite incoming tail up to the finite part is contained in a pole neighborhood free of binary shapes, using the compact convergence and middle estimates of (AN6). The prefix up to entry is close to the reference and contains no binary. The physical energy in the exit normalization tends to zero also at fixed nonzero energy. This proves that for the indicated choice of $`L>0,F`$, and an open set about it, the actual orbits at all sufficiently small $`\epsilon`$ are collision-free forever.

## The clock and the exponents

For clarity we give the change of clock and the tail calculation. At the fixed entry radius the norm of the mismatch is at least $`c\delta^2`$ by (CA7), and at most $`C\delta`$. Apply the growth and clock estimates in the zero-spin proof of (BY4). With $`\rho`$ the radius at a fixed small mismatch exit sphere they give

```math
   c\delta^{2/w}\le\rho\le C\delta^{1/W_f},\qquad
   M\asymp\rho,\qquad |t_\rho-T_*|\le C\delta.
```

These estimates only use $`w>0`$ and $`W_f<3/2`$ in the clock integral, and remain valid for signed bounded energies in this neighborhood. The uniform survival and linear upper bound of (BX4) yield (CA2), including the time before exit. More precisely $`r(T_*)\le C(1+\delta/\sqrt M)`$ off the reference.

On a compact annulus of limiting amplitudes we can instead cut at a common sufficiently negative translated log radius $`\sigma=b_0`$. This gives radius $`R\epsilon`$, $`R=r_0 e^{-b_0}`$ fixed. The timing error relative to the collapse with the same local graph parameters is $`O(\epsilon^w)`$ by the backward estimate preceding (BY4). One may compare by using the same stable entrance coordinates, setting just the unstable coordinates to zero. Indeed their entrance change is $`O(\epsilon^w)`$, and its effect at log radius loss $`s`$ is at most $`C\exp(-w(S-s))`$ by the backward growth integral and stable contraction. The clock weight is $`\exp(-3s/2)`$. The missing tail costs $`O(\epsilon^{3/2})`$. The change of comparison time along the kernel is linear to first order and dominates these errors for $`L\ne0`$. Thus

```math
 \epsilon^{-w/2}(T_*-t_{\rm cut})\to c_2 L,\qquad
 \epsilon^{(1-w)/2} X(T_*)\longrightarrow
           (c_2 L)_+\,\mathcal V(c_0L^2,F),\quad c_2>0 .       \tag{CA8}
```

Here $`\mathcal V`$ is the asymptotic velocity of the limiting motion normalized to radius $`R`$ at the cut, in the corresponding axes. It is independent of the chosen early cut, by time translation. The second limit follows from (BX4), including zero clock coefficient by its uniform linear bound. A time before the cut gives zero in these units. Similarly $`M/\epsilon\to r_0 m(c_0L^2,F)>0`$ by (AN6). On the open ordinary escape set the velocity in (CA8) is nonzero. Since $`\delta\asymp\epsilon^{w/2}`$ on a selected such ray and the velocity varies continuously down to the reference, every small positive distance is attained. This proves simultaneous sharpness.

The probability element in these variables divided by $`\epsilon^\alpha`$ converges on bounded boxes to a positive constant times $`dL\,dF`$. For the minimum set $`\epsilon=m`$. By (AN6) the relevant box stays bounded. For the position set $`\epsilon=D^{-2/(1-w)}`$. Indeed (CA2) forces $`\delta\le C\epsilon^{w/2}`$ and the stronger upper bound using $`M`$ then forces $`M\le C'\epsilon`$. This again puts both variables in a bounded box. The limiting level sets at the two thresholds have area zero. Under $`(L,F)\mapsto (t^{w/2}L,t^{W_f}F)`$ the limiting minimum scales by $`t`$ and the norm on the right of (CA8) by $`t^{(w-1)/2}`$, directly from their definitions by changing $`\epsilon`$. A positive level on each such ray is attained at most once. Bounded convergence gives the two equivalents. The open ordinary escape set, dilated if needed, gives strictly positive contributions in both, and the strict tests persist on a smaller compact box of positive area. This proves (CA3) and finishes Theorem CA. $`\square`$

## Position bounds that do not require the inner orbital phase

Here is how the actual position vectors at $`T_*`$ are estimated. Return to the notation of (CA4). In an outgoing state set

```math
  a=\dot y,\quad n=y/Y,\quad s_\infty=\sqrt{|a|^2-2K/Y},\quad
  z=a+s_\infty n,\qquad
               P(y,a)=a-\frac{2K z}{Y|z|^2} .
```

Under the Kepler acceleration $`-K n/Y^2`$, $`s_\infty`$ is constant and
$`\dot z=(s_\infty z-|z|^2 n/2)/Y`$. Hence the derivative of $`z/(Y|z|^2)`$ is $`-n/(2Y^2)`$ and $`P`$ is constant. Its norm is $`s_\infty`$ by squaring. In the three-body field the acceleration differs from this Kepler value by at most

```math
             3K\eta X^2/(Y-X)^4,\qquad
             \eta=m_1m_2/(m_1+m_2)^2 .
```

In fact the first-order offsets of the two inner points cancel about their center. The norm of the second derivative of $`z/|z|^3`$ on a repeated unit vector is at most $`6/|z|^4`$. Its squared norm times $`|z|^8`$ is $`9(1-2t+5t^2)`$, where $`t`$ is the squared cosine with the radial direction.

On the whole tail $`s_\infty\ge\sqrt W`$, $`|z|\ge2\sqrt W`$ and $`|a|\le U=|a_0|+K/(\sqrt W(Y_0-X))`$ by integration of the force bound. Since inversion in the unit sphere has derivative norm $`|z|^{-2}`$, the derivative of $`P`$ in $`a`$ has norm at most $`L=1+K(1+U/\sqrt W)/(2Y_0 W)`$. Only the perturbing acceleration contributes to the derivative of $`P`$ along the actual orbit. Thus with $`P_0=P(y_0,a_0)`$,

```math
 \begin{split}
  e&=\frac{L K\eta X^2}{\sqrt W(Y_0-X)^3},\qquad
                    |a(+\infty)-P_0|\le e,\\ |y(t)-y_0-tP_0|&\le et+\frac K W\log(1+\sqrt W\,t/Y_0).
 \end{split}                                                     \tag{CA9}
```

For the last inequality $`|P-a|\le K/(\sqrt W\,Y)`$ and $`|P-P_0|\le e`$. This controls a vector, so we can recover all three positions in fixed axes by adding the bounded offsets of the two inner bodies to their center. A bound on $`r`$ alone also follows from $`r^2=\nu Y^2+\mu |x|^2`$.

## Ordinary initial data and numerical checks

For (CA1) the absolute starting altitude divided by the base is within $`2\cdot10^{-17}`$ of $`0.001181536419842067`$, and

```math
    0.652594742700643 < T_*<0.652594742700645,\qquad
    1.02156306779423<|v_*|<1.02156306779424 .
```

These decimals describe the reference. Its exact values are specified by the first-turn construction. In the table $`w_1=2^{-k}`$, and $`\delta/w_1`$ lies between 1 and 1.0001. In the first calculation we use (BA1) with the changed masses and gravity, adjoining $`\sqrt r`$, time and the horizontal lift in (BL4). The initial $`u`$ equals $`(2n_3 w_1,2w_2,-2n_1 w_1)`$. Each experiment passes (CA4) in units of its final integration radius $`R`$ with $`X=2/5`$. The remaining elapsed time is divided by $`R^{3/2}`$ in these units. Equation (CA9) is applied after eight tightening steps or earlier stabilization of the upper separation bound. The revolution count is a **lower** bound from that test point to $`T_*`$. The minimum is bracketed by the unique sign change of $`v`$, using monotonicity and interval subdivision. To bound all separations before the escape test use $`M l/\max_{i,\tau}D_i`$, with the maximum bounded on whole cells. Use (CA4) on the remaining infinite tail.

| $`k`$ | $`w_2`$ | Interval for $`M`$ | Lower bound on every gap for all time |
|:--|:--|:--|--:|
| 20 | $`(9/8)2^{-92}`$ | $`(1.2413,1.2414)10^{-19}`$ | $`8\cdot10^{-21}`$ |
| 40 | $`(17/16)2^{-168}`$ | $`(9.0348,9.0349)10^{-36}`$ | $`9\cdot10^{-37}`$ |
| 80 | $`(81/64)2^{-320}`$ | $`(6.9984,6.9985)10^{-68}`$ | $`6\cdot10^{-69}`$ |
| 128 | $`(151/128)2^{-502}`$ | $`(2.0443,2.0444)10^{-106}`$ | $`8\cdot10^{-108}`$ |

| $`k`$ | Interval for $`r(T_*)`$ | Completed revolutions exceed |
|:--|--:|--:|
| 20 | $`(0.14436,0.14469)`$ | $`3\cdot10^{16}`$ |
| 40 | $`(19.364,19.372)`$ | $`10^{35}`$ |
| 80 | $`(201711,201761)`$ | $`2\cdot10^{71}`$ |
| 128 | $`(13554400000,13554800000)`$ | $`7\cdot10^{114}`$ |

For instance at $`k=80`$ the two components of the **first body's position** in the initial axes lie in $`(-153853,-153805)`$ and $`(116778,116826)`$. The source returns enclosures for each body. These trials have different ratios between rescaled amplitudes. No exponent is inferred by fitting them.

Two meshes are used for each experiment. The first passes use 448, 448, 688 and 1024 fractional bits. The second add 32 bits, increase the starting series and integration orders and shorten the cells. A second calculation at $`k=20,40`$ sets $`G=1`$, converts all velocities and times accordingly and takes

```math
              f=(3/5,4/5,0),\qquad g=(-4/13,3/13,12/13).
```

It constructs the physical initial data in space and uses the 29-variable all-pairs equations with no symmetry assumption. The minimum calculations take 337 and 646 cells. From their last endpoints integrate 140 additional cells in each case to **different** escape test points, using only the third component of the inner spin in (CA4). Check positive separations on every cell. The resulting bounds for $`r(T_*)`$ are contained in $`(0.14445,0.14456)`$ and $`(19.358,19.377)`$ respectively. All coordinate bounds for the three predicted positions intersect the results of the first calculation after the change of axes. The asymptotic outer velocity bounds agree as well. The two calculations share interval arithmetic, the Taylor validation engine and the tail estimates.
