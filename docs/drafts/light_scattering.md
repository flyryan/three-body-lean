# When a light body needs exceptional precision

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The scattering data and programs named below, including `verify_scattering.py`, belong to the original research project. They are outside this repository.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [BS · Prediction with very different masses](mass_scales.md)

</details>

The mechanism is a sequence of nearly reversing gravitational deflections. In the limit of a very small mass the point passes back and forth between two centers. In the real motion the centers themselves move. Their transverse motion keeps the close passes clear of actual collision. Each passage can amplify the effect of a small aiming error by a factor comparable to the reciprocal of the light mass.

Scattering at high energy and shadowing by paths close to collision chains have a substantial history. See [Knauf on fixed centers](https://arxiv.org/abs/math/0702013), [Bolotin on degenerate billiards](https://arxiv.org/abs/1612.08907) and [Bolotin and Negrini on the planetary problem](https://arxiv.org/abs/1104.2288). We give a local proof with two moving primaries, positive masses throughout, fixed ordinary starting positions, exact integral constraints and a growing number of encounters. We need the scale of the dependence on input precision.

## A worst case on a bounded time interval

Use the plane with its positive quarter turn $`i`$ and signed area product $`x\wedge y`$. Take $`G=1`$. Use labels $`A,B,C`$, with $`C`$ light. Write the letters also for the positions. Choose

```math
 \begin{gathered}
    (m_A,m_B,m_C)=(2,1,\epsilon^2),\\ A_0=(2/3,0),\quad B_0=(-4/3,0),\quad C_0=(-46/75,24/25).
 \end{gathered}                                                  \tag{BT1}
```

The three distances are $`2,8/5,6/5`$.

**Proposed theorem BT.** There is a fixed positive rational time $`H`$ and constants $`c,c_1,c_2>0`$ such that for every sufficiently small $`\epsilon>0`$ there are two sets of velocities at (BT1) with the following properties.

* Both have center velocity zero, centered energy $`4/3`$ and centered angular momentum $`4/3`$. Neither has any collision up to $`H`$.
* Their difference is at most $`\exp[-c\,\epsilon^{-1}\log(1/\epsilon)]`$ in every component. At $`H`$ their light body positions differ by at least $`c_1/\epsilon`$.
* Each light body makes at least $`c_2/\epsilon`$ alternating close passes. Its minimum distance to either primary over the run is of order $`\epsilon^4`$, with constants independent of $`\epsilon`$.

Moreover along a sequence $`\epsilon\asymp2^{-N}`$ the masses and starting velocities can all be rational, maintaining the same assertions. It follows that even at fixed output tolerance the worst-case number of places needed from real names in (BS4) is

```math
                           \Omega(\Lambda\log\Lambda).
```

The result holds even if the masses, positions, angular momentum and energy are supplied exactly and only the velocities are read by approximation. In particular there is no general polynomial bound in just the log scales of the data and the accuracy bits. In the rational version the denominators of velocities can be very large. This is a lower bound for precision, with no claim of superpolynomial work in the full length of a fraction encoding.

## Entry and exit from an encounter

Use fast time $`s=t/\epsilon`$ and primes for $`s`$ derivatives. Heavy-body velocities $`U_A,U_B`$ will be measured in physical time. At the current primary $`P`$, denote the other primary by $`Q`$, put

```math
 x=C-P,\quad w=x',\quad V=|w|,\quad n=w/V,\quad
       \delta=\epsilon^2(m_P+\epsilon^2),\qquad b=(x\wedge w)/\delta .
```

Use the incoming and outgoing sections

```math
        x\cdot n=\mp a,\qquad x=\mp a n-(\delta b/V)i n,
               \qquad a=\sqrt\epsilon .                         \tag{BT2}
```

Here $`b`$ is a signed, scaled angular momentum. Use $`Z=(A,B,U_A,U_B,V,n)`$ for the remaining section state. In the estimates the primary positions and velocities stay in a small fixed neighborhood of their starting values specified below, $`V`$ stays close to 2, and $`b`$ is bounded by a fixed constant. We bound derivatives in these incoming coordinates on fixed charts, holding $`\epsilon`$ fixed.

**Encounter estimate.** With analytic binary regularization if necessary, the short entry-to-exit map exists. It takes $`O(a)`$ fast time and satisfies

```math
 \begin{split}
    b^+&=b+O_{C^1}(\epsilon^{3/2}),\qquad
    V^+=V+O_{C^1}(\epsilon^{3/2}),\\ n^+&=\frac{(V b+i)^2}{1+V^2b^2}\,n+O_{C^1}(\epsilon^{3/2}).
 \end{split}                                                     \tag{BT3}
```

The heavy positions change by $`O_{C^1}(\epsilon a)`$ and velocities at the two sections differ by $`O_{C^1}(\epsilon)`$. If $`|b|\ge c_0\epsilon`$ at entry for any fixed $`c_0>0`$, then for sufficiently small $`\epsilon`$ there is no hit and the closest distance is comparable to $`\delta b^2`$.

Here are details of the uniformity in (BT3). The relative equation is

```math
 x''=-\delta x/|x|^3+f,\qquad |f|\le C\epsilon^2 |x|.
```

The tidal term is smooth also at zero gap. Use the center of mass of $`P,C`$ and the distant body for the exterior positions, with physical exterior velocities. Their fast derivatives are $`O(\epsilon)`$ with bounded derivatives of that order when written in these exterior and relative position coordinates. The primary is recovered by subtracting $`\epsilon^2 x/(m_P+\epsilon^2)`$ from the pair center, with the corresponding derivative $`\epsilon w/(m_P+\epsilon^2)`$ in physical velocity.

On the annuli $`L\delta\le r=|x|\le 2a`$, for a sufficiently large **fixed** $`L`$, use $`r`$ as variable on each leg and $`z=x/r`$, $`\mathcal E=|w|^2/2-\delta/r`$. Then

```math
 \begin{split}
 r' &=\pm\sqrt{2\mathcal E+2\delta/r-\delta^2 b^2/r^2},
           \qquad w=r'z+(\delta b/r)i z,\\ z_r&=\delta b\, i z/(r^2r'),\qquad
 b_r=(x\wedge f)/(\delta r'),\qquad
                  \mathcal E_r=w\cdot f/r'.
 \end{split}                                                     \tag{BT4}
```

Here $`r'`$ stays bounded away from zero. The last two fields and their first two state derivatives are respectively $`O(r^2)`$ and $`O(\epsilon^2 r)`$. The fields for the direction, time and exterior variables and their first two state derivatives are bounded by $`C(1+\delta/r^2)`$, of bounded integral. All bounds hold on fixed enlarged neighborhoods with $`|b|`$ bounded and $`\mathcal E`$ close to 2. Integration closes those conditions. Comparison with the unperturbed relative motion costs $`O(a^3)`$ in the relative variables in $`C^1`$, by integration of the equations and their first variations with this bounded integral. One may retain the same exterior equations in the comparison, deleting just $`f`$.

For $`r\le L\delta`$ divide length and fast time by $`\delta`$. The Kepler coefficient becomes one and the scaled tide is $`O_{C^2}(\delta^3)`$ on bounded scaled position sets. This part has a compact regularized entry-to-exit transit. To see this use the planar restriction of (AA9), or $`x/\delta=u^2`$ in complex coordinates with scaled clock derivative $`|u|^2`$. For the unit Kepler problem the positive specific energy is separated from zero. The lift solves $`u''=\mathcal E u/2`$ in the regular parameter. On entry to the scaled circle $`L`$ its scaled radial speed is strictly negative and on return strictly positive, bounded away from zero by (BT4). Return takes uniformly bounded regular time. Indeed the growing coefficient of the lift cannot vanish, since $`2|u'|^2=1+\mathcal E|u|^2`$, and the entry states are compact. These statements include $`b=0`$. Smooth dependence in the regular chart and the transverse exit give $`O_{C^1}(\delta^3)`$ change from the pure Kepler relative transit. The exterior variables have bounded regular equations, with their rates multiplied by $`\delta |u|^2`$. Local choices of the square root on entry suffice by compactness.

Returning to (BT4), the small tidal comparison therefore holds across the whole passage. The actual incoming radius is $`\sqrt{a^2+(\delta b/V)^2}`$. At the outgoing section it is the same expression using the outgoing values. These cuts preserve the estimates. For example write the cut equation as $`r=\sqrt{a^2+(\delta b(r)/V(r))^2}`$ at $`r\asymp a`$. The state derivatives on the right are $`O(\delta^2/a)`$ and its total $`r`$ derivative is $`o(1)`$ by (BT4). Evaluation on moving cuts introduces only bounded factors, since $`\delta/a^2`$ and $`\delta/a^3`$ are bounded. The exterior position change and its first derivatives are $`O(\epsilon a)`$ by integration, including the section time derivative of order $`O(a)`$ or less. The velocity claim follows by converting back from the pair center on the sections.

Pure Kepler scattering from infinity has the multiplier in (BT3). The constant eccentricity vector $`-i b w-z`$ has limits $`(1-i b V_\infty)n^-`$ and $`-(1+i b V_\infty)n^+`$ for the two asymptotic directions. The formula extends by continuity to $`b=0`$. Replacing infinity by (BT2) costs $`O_{C^1}(\delta/a)`$, since the radial speed is bounded away from zero and the angular and velocity tails and their derivatives integrate bounds $`C\delta/r^2`$ outside the cut. This proves (BT3) as $`\delta/a=O(\epsilon^{3/2})`$.

For the last assertion about closest distance we also need control **within** the passage. In the annuli (BT4) gives the same $`O(a^3)`$ variation of $`b`$. In the regular core the torque integral, including the clock factor, changes $`b`$ by $`O(\delta^3)`$. Thus $`b`$ cannot vanish on the indicated entries. Neither can the angular momentum at a collision be nonzero, by the lift relation. There is an interior minimum, and there $`2\mathcal E r^2+2\delta r=\delta^2 b_{\rm min}^2`$, using $`b_{\rm min}`$ at that point. The energy remains between fixed positive constants, by (BT4) and the regular equation for energy. This proves the claimed two-sided distance bound. Also $`(r^2)''=4\mathcal E+2\delta/r+2x\cdot f>0`$ across these ordinary transits.

## A chain of moving targets

For an exit from $`P`$ aimed in a small fixed cone about the direction of $`Q-P`$, continue until $`x_Q\cdot n_Q=-a`$, with subscripts indicating relative quantities for $`Q`$. This cut makes sense even when the miss is much larger than $`\delta_Q`$. Keep the **unscaled** angular momentum

```math
      F=x_Q\wedge w_Q .
```

The flight takes a fast time bounded above and below by positive constants. Its end data $`Z_{\rm next}`$ and $`F`$ have uniformly bounded first derivatives. As $`\epsilon\to0`$,

```math
                 F=(P-Q)\wedge V^+ n^+ + O_{C^1}(\epsilon),     \tag{BT5}
```

with the heavy positions taken on leaving $`P`$. In this formula it is important that the displacement $`a n^+`$ in (BT2) is parallel to the velocity. In particular no transverse error of order $`\sqrt\epsilon`$ occurs. At the next cut the speed $`|w_Q|`$ differs from $`V^+`$ by $`O(\epsilon)`$, and the physical heavy velocities and positions have changed by $`O(\epsilon)`$ over the leg.

To justify this, the initial distance from the source is at least $`a`$ and the last distance to the target at least $`a`$. On this flight the source distance is bounded below by $`c(a+s)`$ and target distance by $`c(a+s_1-s)`$, writing $`s`$ from exit and $`s_1`$ for arrival. For a direct continuation proof, while the velocities are near their starting values the projection on the outgoing direction gives the source estimate. Before arrival the target distance is at least $`a`$ by definition of the cut. All fast light accelerations are then $`O(\epsilon^2/a^2)`$, so on any bounded flight time the velocities stay close, and the derivative of $`x_Q\cdot n_Q`$ is bounded below by a positive constant. This gives arrival, the target estimate and transversality. The cone and primary separation bound give the lower bound on flight time. Now integrate $`C\epsilon^2/r^2`$ and $`C\epsilon^2/r^3`$ over the two distance bounds. These integrals are respectively $`O(\epsilon^2/a)`$ and $`O(\epsilon^2/a^2)`$. The heavy physical velocity equations have bounded primary part of order $`\epsilon`$ and light part $`O(\epsilon^3/r^2)`$ with the corresponding derivative bounds. The first variation equations therefore have bounded propagators and differ from free-flight variations by $`O(\epsilon)`$ in the stated units. The terminal time has bounded derivatives by transversality. A free straight line has constant angular momentum and $`w_Q(0)=V^+n^++O_{C^1}(\epsilon)`$, proving (BT5). The same argument from a fixed ordinary starting point applies to an initial leg directed toward $`A`$ that stays away from $`B`$.

Choose the starting velocities before center subtraction as

```math
         (0,W/3),\qquad(0,-2W/3),\qquad V_0 n(\theta)/\epsilon ,
        \qquad n(\theta)=(\cos\theta,\sin\theta).
```

With $`\nu_0=3\epsilon^2/(3+\epsilon^2)`$ the integral constraints are

```math
 \frac{W^2}{3}+\frac{\nu_0 V_0^2}{2\epsilon^2}
         -1-\frac{25}{12}\epsilon^2=\frac43,\qquad
 \frac43 W+\frac{\nu_0 V_0}{\epsilon}(C_0\wedge n(\theta))=\frac43 .
                                                               \tag{BT6}
```

The initial velocities of the heavy pair have center zero and their center is the origin. Thus (BT6) gives the centered integrals also after subtracting the common velocity. At $`\epsilon=0`$ the extended equations have a nonsingular solution $`(W,V_0)=(1,2)`$. Use its smooth branch, with both corrections $`O_{C^1}(\epsilon)`$ for $`\theta`$ near $`\theta_0`$ satisfying $`n(\theta_0)=(4/5,-3/5)`$.

At first arrival $`F=(C_0-A_0)\wedge 2 n(\theta)+O_{C^1}(\epsilon)`$ has derivative bounded away from zero, with simple limiting zero at $`\theta_0`$. The limiting first scatter sends $`n(\theta_0)`$ toward $`B`$ when $`b=-1/6`$ by (BT3). Parameterize the initial angles by solving $`F=\delta_A b`$ for $`b`$ in a fixed small interval about $`-1/6`$. There is such a branch with $`\theta=\theta_0+O(\epsilon)`$, $`|d\theta/db|\lesssim\epsilon^2`$, and the remaining arrival state satisfies

```math
                           |dZ/db|\lesssim\epsilon^2 .           \tag{BT7}
```

For all later visits use a small fixed interval $`[-b_0,b_0]`$ about zero. Here is the induction extending (BT7). After the first visit the incoming direction at the current $`P`$ is within $`O(\epsilon)`$ of $`(P-Q)/|P-Q|`$, since the preceding flight goes between the two cuts with both impact parameters bounded. In detail the relative velocity to the source is nearly constant to $`O(\epsilon^{3/2})`$ in flight, changing to the target frame costs $`O(\epsilon)`$, and $`F=\delta_P b`$ at entry gives the transverse error as in (BT5). The flight is toward the target. At $`b=0`$ the limiting relative direction reverses. The value of $`F`$ for the next target, as a function along the graph, is $`O(\epsilon)`$ at this center, or at the center $`-1/6`$ for the first visit. Its derivative on the whole small interval is bounded away from zero by (BT3), (BT5), (BT7) and

```math
           \frac{d}{db}\arg\!\left(\frac{(V b+i)^2}{1+V^2 b^2}\right)
                         =-\frac{2V}{1+V^2 b^2}
```

at fixed $`V`$. All flights stay within the cone where the estimates were made. Consequently there is a subinterval mapping onto the full next interval by $`F=\delta_Q b_{\rm next}`$. The inverse has derivative at most $`C\epsilon^2`$. Since the remaining state has bounded derivatives under the map before dividing $`F`$ by $`\delta_Q`$, (BT7) holds again. One can choose a fixed bound in (BT7) by first letting the incoming graph derivative be at most a small constant, bounding the inverse and output derivatives on that domain, then taking $`\epsilon`$ sufficiently small.

All constants here are independent of the visit number. Each pair of encounter and flight changes primary positions, primary physical velocities and relative fast speed at the cuts by at most $`C\epsilon`$. Thus for $`k=\lfloor c_3/\epsilon\rfloor`$ visits, small enough fixed $`c_3>0`$ keeps these states in the required compact neighborhoods, including a positive lower bound on transverse primary velocity. The direction condition is restored by the arrival constraint each time. This is an induction on **restricted** intervals. There is no requirement that nearby untuned initial data follow the chain.

## Excluding an actual collision

At every intermediate encounter $`2\le j\le k-1`$ put

```math
       d=(P-Q)/|P-Q|,\qquad U=U_P-U_Q
```

using the incoming heavy state. The signed transverse component $`d\wedge U`$ stays positive and separated from zero at either primary. On arrival,

```math
      d\wedge n=-\frac{\epsilon}{V}\,d\wedge U+O(\epsilon^{3/2}).
                                                               \tag{BT8}
```

Indeed throughout the preceding flight the angular momentum relative to $`Q`$ changes from $`O(\epsilon^2)`$ by at most $`C\epsilon^2/a`$ by the acceleration integrals. Now use $`x_Q=|P-Q|d-a n+O(\epsilon^2)`$ and $`w_Q=Vn+\epsilon U`$. On leaving, since the next target is again $`Q`$, the same argument in reverse gives (BT8) for $`n^+`$ with the **same** right side. Replacing the heavy data by their entry values here costs $`O(\epsilon^{3/2})`$ by (BT3) and the position and velocity bounds. Since $`n=d+O(\epsilon)`$ and $`n^+=-d+O(\epsilon)`$, first $`b=O(\epsilon)`$ by (BT3). Expanding that formula gives $`n^++n=2i V b n+O(\epsilon^{3/2})`$. Taking its area product with $`d`$ yields

```math
             b=-\frac{\epsilon}{V^2} d\wedge U+O(\epsilon^{3/2}).
                                                               \tag{BT9}
```

Thus the miss parameter has size comparable to $`\epsilon`$, with fixed sign. The encounter estimate gives ordinary paths with closest distances of order $`\epsilon^4`$. The first visit has $`b=-1/6+O(\epsilon)`$.

Take two different terminal choices $`b=+\beta,-\beta`$, for a small fixed $`0<\beta<b_0`$. The terminal and first distances are of order $`\epsilon^2`$. Flights and the initial leg have the lower bounds already proved. The centers stay separated even during the innermost passages, by the pair-center description. The analytic continuation used in constructing the intervals has therefore produced two entirely ordinary histories.

## Readout at a common time

At the last exit the two directions differ by a fixed positive amount. In fact by (BT7) all other incoming data differ by $`O(\epsilon^2)`$, and (BT3) gives distinct deflections separated on opposite sides of the line toward $`Q`$. Both miss that other primary by a fixed positive distance on the ensuing straight lines. The true light paths leave the heavy pair. To see this first take a fixed sufficiently long fast-time interval. The source distance grows at least as $`c(a+s)`$ and the other distance stays bounded below by a positive constant, by continuation from the two straight rays with velocity error $`O(\epsilon^2/a)`$ in inertial fast units. At the end the light body is beyond a large fixed ball about both primaries with an outward velocity bounded below. Choose a small positive rational $`H`$, independent of $`\epsilon`$, so the separated primaries with these bounded initial velocities stay close on the remaining physical interval. This follows by bounding their mutual acceleration and integrating the force from the distant light body. The light acceleration in fast time is then bounded by $`C\epsilon^2/(1+s)^2`$ while the distance increases at least linearly. Its integral preserves the outward inequality, closing the continuation. The flight from last exit to $`H`$ is therefore within velocity error $`o(1)`$ of the outgoing fast ray, uniformly in that flight.

Decrease $`c_3`$ so the last exit always occurs before $`H/2`$, using the uniform flight bounds. Each displacement to the time of observation is now a vector of magnitude at least $`c'/\epsilon`$ with direction $`o(1)`$ from the respective outgoing direction. The two exit positions are bounded. It follows that the observed positions differ by at least $`c_1/\epsilon`$ even without matching the two exit times. Center subtraction changes the fast velocities by $`O(\epsilon^2)`$ only. The initial choice of $`\theta`$ for the two entries differs by at most $`2\beta(C\epsilon^2)^k`$ by the inverse derivatives of the chain and the first flight. The initial velocities cost at most another factor $`C'/\epsilon`$ by (BT6), proving the exponential bound.

For the rational assertion take rational $`z>\sqrt6`$ with $`z-\sqrt6\asymp2^{-N}`$, and $`\epsilon=(z-6/z)/5`$. Allow a heavy relative radial component $`u`$, replacing the first two velocities before center subtraction by $`(u,W)/3`$ and $`-2(u,W)/3`$. Write $`(X,Y)`$ for the fast light velocity. The angular constraint determines $`W`$ affinely in $`X,Y`$ over the rationals. The energy constraint becomes the ellipsoid

```math
          u^2+W^2+\frac{3\nu_0}{2\epsilon^2}(X^2+Y^2)
                                      =7+\frac{25}{4}\epsilon^2 .
```

It has a rational point at $`X=Y=0`$, $`W=1`$, $`u=(z+6/z)/2`$. Rational lines through it give dense rational points, since the second intersection is rational and the chord to any distinct point is transverse. For each fixed $`\epsilon`$ both paths are ordinary on the compact interval and every required strict bound with slightly relaxed constants is open. Approximate on the ellipsoid as closely as necessary. The relative-gap order, the passes, the integrals and the exponential separation estimate are preserved. All three velocities after center subtraction are rational.

Finally $`P`$ and $`GM`$ of (BS1) stay between fixed positive constants, $`\Lambda\asymp1/\epsilon`$, $`B_g=O(1)`$ using spin, and $`B=O(\log(1/\epsilon))`$. The input pairs admit identical dyadic answers at every precision smaller than $`c_4\epsilon^{-1}\log(1/\epsilon)`$ by rounding in the overlapping error allowances. The differing positions require distinct outputs at fixed tolerance. This proves the claimed lower bound. $`\square`$

## Finite certificates through sixteen deflections

Here is a check on the mechanism at particular, fully specified positive masses. Use (BT1) and take $`H=3/16`$ for all rows. For each pair of initial conditions, the table gives the interval for the maximum absolute component change in starting velocity and the light-body separation between outcomes at $`H`$ rounded to six decimals. Distances and times are in the units of (BT1).

| Passes | $`\epsilon`$ | Change in velocity | Separation at $`H`$ |
|--:|--:|:--|--:|
| 4 | $`1/64`$ | $`(2.50,2.51)10^{-17}`$ | 12.630260 |
| 8 | $`1/128`$ | $`(1.65,1.66)10^{-40}`$ | 24.922413 |
| 12 | $`1/128`$ | $`(1.40,1.41)10^{-61}`$ | 18.387785 |
| 16 | $`1/128`$ | $`(1.21,1.22)10^{-82}`$ | 12.115966 |

The light-body coordinates at $`H`$ in the last row round to $`(13.800422,-5.417239)`$ and $`(13.182260,6.682948)`$. Each trajectory comes within $`(1.16,1.17)10^{-10}`$ of a primary at its closest. The last passage occurs at a separation of order $`10^{-7}`$. The examples have no collision. The two intervals in each launch pair are separate, so these results are consistent with continuous dependence at **each** ordinary trajectory.

For exact reproduction use the rational inputs (`scattering_inputs.json`), the initialization (`light_inputs.py`), the lift (`kepler_segment.py`) and the verifier (`verify_scattering.py`). The file contains an $`\epsilon`$, two half-angle parameters and the proposed lengths of regular-time charts. There are no orbit coefficients in the file. For a parameter $`z`$ use $`n=((1-z^2),2z)/(1+z^2)`$. Set $`D=3\nu_0(C_0\wedge n)/(4\epsilon)`$, $`A_*=D^2+3\nu_0/(2\epsilon^2)`$. Solve (BT6) exactly using

```math
   V_0=\frac{D+\sqrt{D^2+A_*(6+25\epsilon^2/4)}}{A_*},
             \qquad W=1-DV_0 .                                \tag{BT10}
```

In particular these finite examples use algebraic velocities. The rational approximation assertion of Theorem BT is separate. In addition to the exact two center states, the table of outcomes holds on every independent perturbation of their twelve planar position and velocity entries by at most $`2^{-100-20k}`$, with $`k`$ the number of passes. The integral constraints are imposed on the centers only. The check of input separation allows for both perturbations.

Here is the differential equation used in the calculation. It alternates the pair $`(P,C)`$ between the two primary labels at ordinary times. Put $`x=C-P=u^2`$ using a complex scalar, take $`y`$ from the current pair center to $`Q`$, and use fast velocity $`v=dy/ds`$, specific energy $`e`$ of $`x`$, $`ds/d\lambda=r=|u|^2`$, $`w=du/d\lambda`$. The symbol $`w`$ here denotes the regular velocity. Let $`\alpha=m_C/(m_P+m_C)`$, $`d_1=y+\alpha x`$, $`d_2=y-(1-\alpha)x`$, $`z_i=1/|d_i|`$, $`g_i=d_i z_i^3`$. With subscripts for derivatives,

```math
 \begin{split}
 f&=\epsilon^2m_Q(g_2-g_1),\qquad x_\lambda=2uw,\quad t_\lambda=\epsilon r,\\ w_\lambda&=(e u+r\bar u f)/2,\qquad e_\lambda=x_\lambda\cdot f,\\ y_\lambda&=rv,\qquad
 v_\lambda=-\epsilon^2 r M((1-\alpha)g_1+\alpha g_2),\\ (z_i)_\lambda&=-z_i^3 d_i\cdot(d_i)_\lambda .
 \end{split}                                                   \tag{BT11}
```

These are polynomial equations in real components, obtained by subtracting the Newton accelerations, using the relative energy and the Levi-Civita lift. In particular $`2|w|^2=\delta+er`$. The reciprocal variables retain $`z_i^2 |d_i|^2=1`$ by differentiation, so no exterior singularity can be concealed by the polynomial extension. The origin and uniform velocity of the mass center are carried through every change of pair.

Each cell uses the integer polynomial residual and Jacobian test of Section 72. For clarity about that dependency, for a proposed polynomial $`P(z)`$ over $`0\le z\le1`$, the verifier bounds the residual $`P'-hF(P)`$ componentwise by polynomial coefficient sums, including rounding in all graph operations. Here $`h`$ is the cell width in $`\lambda`$ and $`F`$ is (BT11). With a nonnegative matrix $`A`$ bounding $`|hDF|`$ throughout a tube, the error satisfies the integral inequality obtained by adding the initial error, the integrated residual and the integral of $`A`$ times the error. A componentwise supersolution strictly inside the tube proves existence and the error bound by first exit. One may divide a cell for this estimate. The physical time readout uses the last polynomial and its error, with two one-sided bisections as in AA.

At each proposed pass the signs of $`r_\lambda`$ at the two ends are strictly negative and positive, respectively. We check throughout

```math
             r_{\lambda\lambda}=\delta+r(2e+x\cdot f)>\!0
```

using $`2e>1+r\epsilon^2 m_Q(z_1^2+z_2^2)`$. Thus there is a single minimum in this chart. One-sided inversion of $`r_\lambda=2u\cdot w`$ brackets it and proves $`r>0`$ there. Each of the intermediate minima satisfies $`\epsilon^4/40<r<\epsilon^4/12`$ and $`-\epsilon/3<b<-\epsilon/5`$, where $`b=2\mathop{\mathrm{Im}}\nolimits(\bar u w)/\delta`$ is taken at the minimum. At the first and last minima $`\epsilon^2/1000<r<\epsilon^2/10`$. Both exterior gaps exceed $`1/4`$ on every chart and all three exceed $`1/4`$ on the final continuation from the last chart to $`H`$. Each switching gap is an exterior gap in the neighboring chart. In particular the table counts **all** distance minima below $`10^{-4}`$, with the relative topology on the closed interval.

Run **python3 research/verify_scattering.py --refine**. The first enclosure uses $`190+20k`$ fractional bits, and degree $`77+9(k-j)`$ on the passage indexed by $`j`$ starting at zero. The last row uses 864 cells per path including the continuation. The refined center calculation raises precision by 48 bits and degree on the passages by 18, changes the step sizes and subdivides the derivative tests. It uses 1,048 cells per path on that row. The clock, gap and angular enclosures at every minimum and the endpoint coordinates must overlap. The verifier additionally takes two ordinary instants bracketing each closest approach, with distance in time comparable to the local Kepler time. It restarts in Cartesian coordinates from the first enclosure. The independent calculation of Section 157 crosses the minimum with a positive separation bound and checks the final positions and velocities against (BT11). This checks all 80 passages using 1,040 Cartesian cells. It is a local check with a shared starting enclosure, not an independent integration from time zero. The finite examples check the claimed behavior at the indicated scales. The limiting argument and its uniform estimates are mathematical ones.

For the optional search, the shooting script (`aim_scattering.py`) uses unchecked fixed-point proposals (`shoot_segments.cpp`) with a Kepler estimate of each regular interval and scalar secant iteration. Use the defaults for four visits. For the other three pairs use **--epsilon 1/128 --count 16 --bits 384 --degree 192 --pace 16 --decrement 7 --levels 8 12**. The search need not succeed in order to verify the supplied data.
