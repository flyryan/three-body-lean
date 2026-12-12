# Escape, bounded motion and repeated returns

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [M · Deciding eventual collapse](negative_decision.md)

</details>

At negative energy a body can return from arbitrarily far away. We determine the information needed to classify the motion on the promise of a complete future, and to compute the limiting mean velocities. The obstruction persists with **fixed nonzero angular momentum** and **a uniform positive distance from every collision**.

Use the real-name model of Theorem M, with ordinary input and binary continuation. Let $`\mathrm{FIN}`$ decide whether a binary stream contains only finitely many ones, and $`\mathrm{LPO}`$ whether it contains any one. Reductions allow computable processing before and after one use of the indicated output. We specify a four-way operation on a stream over $`\{0,1,2\}`$. A two takes precedence whenever it occurs.

| Stream property | Physical class at $`E<0`$ | Label |
|---|---|---|
| A two occurs | A body escapes at positive limiting speed relative to the pair | H |
| No two and finitely many ones | A body escapes with limiting speed zero | P |
| No two, infinitely many ones, bounded gaps | All mutual distances remain bounded | B |
| No two, infinitely many ones, unbounded gaps | Arbitrarily far excursions with infinitely many returns to a bounded region | O |

Bounded gaps means every sufficiently long block contains a one. Any finite initial delay is immaterial. Velocities here are relative to the affine center of mass.

**Theorem AI.** With $`E<0`$ and a complete future, classification into these four types and evaluation of the stream operation are computably equivalent. In particular,

* Escape with either speed and boundedness, as separate yes-or-no questions, each have degree $`\mathrm{FIN}`$. The positive-speed question and the vector $`V_\infty=\lim X(t)/t`$ each have degree $`\mathrm{LPO}`$.
* The four-way classification is strictly stronger than one $`\mathrm{FIN}`$ and strictly weaker than two independent parallel $`\mathrm{FIN}`$ calls. Two such calls suffice.
* For complete motions in both directions the two classifications are equivalent to **independent** copies of the stream operation. Four parallel $`\mathrm{FIN}`$ calls suffice and fewer cannot suffice.

For one direction the lower bounds hold with a fixed noncollinear rational starting placement, $`G=1`$, fixed positive rational masses $`(1,1,\epsilon)`$, fixed $`E=-1/4`$, fixed nonzero angular momentum and one real velocity parameter. The motion is spatial, with isosceles symmetry, and every mutual distance stays uniformly positive. In two directions we also vary the initial placement. No undecidability for finite tuples of rational velocities is inferred.

The classical foundations include [Chazy's description of final motions](https://www.numdam.org/item/ASENS_1922_3_39__29_0/), [Alekseev's quasirandom oscillations](https://www.mathnet.ru/eng/sm3540) and [McGehee's parabolic manifold construction for the three-positive-mass Sitnikov system](https://www-users.cse.umn.edu/~mcgehee/publications/McGehee1973/McGehee1973JDiffEq14p70.pdf#page=17). For a related computational lower bound using the restricted problem with a massless particle see [Vasiliev and Pavlov](https://arxiv.org/abs/1704.08762). We include the effective coding argument. Existence of a symbolic itinerary without control of its initial real data, or without a way of handling an infinite waiting time, would be insufficient for this application.

## Reading a stream from arbitrary complete motions

Write $`E=-H<0`$. At all times $`U\ge H`$, so some gap is bounded by $`L=\sum c_i/H`$ in the notation of AH. For sufficiently large $`R`$ there is only one such pair, fixed on each connected distant excursion. Write $`x,y`$ for its inner and outer Jacobi vectors and $`\rho=|y|`$. On this region $`R\asymp\rho`$ and $`h=E+U_{\rm out}-\nu|\dot y|^2/2<0`$. Thus the inner angular momentum is bounded by $`\sqrt{2\mu c_i L}`$. The angular component of $`\dot y`$ has magnitude at most $`C_J/\rho`$ by conservation of total angular momentum. The outer acceleration is $`-G M_t y/\rho^3+O(L/\rho^3)`$ by the mean value inequality for the force. Consequently for all sufficiently large $`\rho`$

```math
                   -C/\rho^2\le \ddot\rho\le-c/\rho^2<0 .       \tag{AI1}
```

All constants and cutoffs can be chosen effectively, including across inner binaries. For instance take $`\rho\ge 2L`$, bound the vector force error by $`16G M_t L/\rho^3`$, and add at most $`C_J^2/\rho^3`$ for tangential speed in the radial acceleration. Increase the threshold until the sum is at most $`G M_t/(2\rho^2)`$. At high $`\rho`$ the close pair cannot switch without $`\rho`$ first decreasing below threshold. In particular an outward leg satisfying

```math
                          \dot\rho>\sqrt{2C/\rho}                \tag{AI2}
```

well inside this region continues forever with a positive speed floor, by integration of (AI1). Its exterior velocity limit can be computed to any accuracy by integrating the bound on the remaining acceleration along that linear lower estimate for $`\rho`$. The inner vector stays bounded. Thus $`V_\infty`$ is computable after such a witness.

Use a fixed threshold $`R_b`$ so large that $`R\ge R_b`$ always puts the motion in this region for its selected pair. A future that remains above this threshold must eventually have $`\rho\to\infty`$, since (AI1) precludes a bounded increasing tail or an infinite decreasing leg in this region. The speed has a nonnegative limit, positive exactly if (AI2) eventually holds. The remaining motions are bounded or have unbounded returning excursions. In the absence of a witness, an increasing high leg satisfies $`\dot\rho\le\sqrt{2C/\rho}`$, so $`\rho=O((1+t)^{2/3})`$ by integration from its entrance or time zero. The same upper bound holds on its subsequent decreasing part. This proves that $`V_\infty=0`$ in all three other cases. Test (AI2) with strict room in the height cutoff at ordinary times by the regularized flow. This gives the $`\mathrm{LPO}`$ upper bounds.

Compute a stream with a one if the minimum of $`R`$ in a successive unit time window is below $`R_b`$ and a zero if it is above $`2R_b`$, allowing either output in the overlap. The minimum can be approximated by AA on the complete future. In parallel, on a successful strict witness search issue a two. Eventual departure gives finitely many ones. Conversely finitely many ones implies eventual residence in the high region. If the orbit is bounded, each high excursion has uniformly bounded duration by (AI1) with $`\rho`$ bounded above. For example a concave function with second derivative at most $`-\delta`$ and range in $`[0,K]`$ has duration at most $`\sqrt{8K/\delta}`$ by the midpoint bound. If the orbit makes arbitrarily high returning excursions, its increasing legs under the no-witness speed bound must have arbitrarily long portions above $`2R_b`$. Hence exactly the required stream label is obtained.

This part of the argument also provides a three-call upper bound without the completeness promise when total collision is a fifth possible output. Use a $`\mathrm{FIN}`$ test for finite lifetime as in M. On all inputs the conditions of bounded $`R`$ over the entire parameter line in the future, and eventual $`R\ge R_b`$, are each effective countable unions of closed conditions, using integer bounds and all rational parameter samples of AE. The latter condition excludes total collision. To distinguish positive speed in two further parallel tests, use the union of the boundedness condition with the open witness event as one test and eventual $`R\ge R_b`$ as the other. On complete inputs the two affirmative answers together signify H. No sharpness of this fifth-output bound is required here.

## A positive-mass return system

The base masses are 1 and 1 and the axial mass is $`\epsilon>0`$. Use the spatial isosceles invariant subspace. The base positions relative to their center are $`\pm r(\cos\varphi,\sin\varphi,0)`$, the axial body is at height $`z`$ relative to that center, and we include the translation giving fixed center of mass. Write

```math
 m=2+\epsilon,\quad \nu=2\epsilon/m,\quad
 p=\dot z,\quad \ell=r^2\dot\varphi,\quad J_z=2\ell .
```

The exact reduced equations follow from

```math
 \ddot r=\ell^2/r^3-1/(4r^2)-\epsilon r/(r^2+z^2)^{3/2},\qquad
 \ddot z=-m z/(r^2+z^2)^{3/2},
```

```math
 E=\dot r^2+\ell^2/r^2-1/(2r)+
                  \nu\big(p^2/2-m/\sqrt{r^2+z^2}\big)=-1/4 .   \tag{AI3}
```

For fixed $`\ell>0`$, the energy inequality $`\ell^2/r^2-(1/2+\nu m)/r\le-1/4`$ keeps $`r`$ bounded above and away from zero. Thus all three gaps have a common positive lower bound **for all time**. There are no singular transitions in this construction.

Use these explicit rational parameters,

```math
    b=10^{-12},\quad e=\frac{2b}{1+b^2},\quad
             2\ell=\frac{1-b^2}{1+b^2},\qquad \epsilon=10^{-70}.
                                                               \tag{AI4}
```

The small numbers allow a short analytic proof of a transverse parabolic passage. No critical mass value is intended.

For the base Kepler motion at fixed angular momentum use the action $`L`$ and mean anomaly $`\theta`$. Explicitly,

```math
 e_L=\sqrt{1-4\ell^2/L^2},\quad u-e_L\sin u=\theta,\quad
 r=L^2(1-e_L\cos u),\qquad
 2\dot r=\frac{e_L\sin u}{L(1-e_L\cos u)} .
```

Here $`e_L`$ denotes the eccentricity at $`L`$, not a derivative. Substitution gives the base energy $`-1/(4L^2)`$ and differentiation gives $`dr\wedge d(2\dot r)=d\theta\wedge dL`$ at fixed $`\ell`$. The axial canonical pair is $`z,\nu p`$. In the energy shell solve (AI3) near $`L=1`$. On all real states used below $`|p|\le3`$ and the solution is unique near 1 with

```math
 \Omega=\dot\theta=\frac1{2 L^3}+
       \frac{\nu m r\,\partial_L r}{(z^2+r^2)^{3/2}}>0 .
```

Indeed the right side is uniformly near $`1/2`$, since $`\epsilon\ll e^2`$ and $`\partial_L r=O(1/e)`$ in this neighborhood. With $`\theta`$ as time the equations have Hamiltonian $`F=-L/\nu`$,

```math
             z_\theta=F_p=p/\Omega,\qquad
             p_\theta=-F_z=-\frac{m z}{(z^2+r^2)^{3/2}\Omega}.
                                                               \tag{AI5}
```

These equations and the use of the positive height $`|z|`$ on each excursion are periodic in $`\theta`$ with period $`2\pi`$. The base azimuth plays no role in them.

## A transverse connection, with explicit margins

In the section $`z=0,p>0`$ write $`\phi=\theta`$. We construct an outgoing parabolic velocity $`p_s(\phi)`$ with $`p\to0`$, $`z\to+\infty`$ and show

```math
              \left.\frac{d}{d\phi}\frac{p_s(\phi)^2}{2}
                        \right|_{\phi=0}<-e/100 .                \tag{AI6}
```

By time reversal and reflection of the height the incoming parabolic velocity is $`p_s(-\phi)`$. Thus at zero phase the two curves meet transversely. This is the feature needed to concatenate long excursions. A transverse meeting for zero axial mass alone would not prove (AI6) at a specified positive mass.

Take $`z\ge0`$ as independent variable and put $`R_z=(1+z^2)^{1/2}`$, a notation local to this proof. Write

```math
 p^2=\frac{2m}{R_z}\left(1+\frac{w(z)}{R_z^2}\right),\quad
 \theta=\phi+\tau(z)+\psi(z),\quad
 \tau(z)=\int_0^z\frac{R_y^{1/2}}{2\sqrt{2m}}\,dy .
```

For given functions $`w,\psi`$ solve the energy equation pointwise. At a fixed point of the following transformation the required equations and end conditions then hold,

```math
 \begin{split}
  w_{\rm new}(z)&=R_z^3\int_z^\infty y
    \left((y^2+r(y)^2)^{-3/2}-R_y^{-3}\right)\,dy,\\
  \psi_{\rm new}(z)&=\int_0^z\frac{R_y^{1/2}}{\sqrt{2m}}
   \left(\Omega(y)(1+w(y)/R_y^2)^{-1/2}-1/2\right)\,dy .
 \end{split}
\tag{AI7}
```

In fact these are the integral of $`d(p^2/2)/dz`$ from infinity and that of $`d\theta/dz`$ from zero. They give a positive $`p`$ on the real solution. The elapsed physical time diverges at infinity.

Here are bounds for contraction, including complex phases for control of a derivative. Use $`|\operatorname{Im}\phi|\le1/4`$, $`\|w\|_\infty\le100e`$ and $`\|\psi\|_\infty\le10^4 e`$. Enlarge the last two bounds separately or together to $`200e`$ and $`10^4e+1/8`$. The following estimates hold on this enlargement,

```math
 \begin{split}
 |L-1|&\le10^5\epsilon e R_z^{-3},\qquad
 |r-1|\le4e,\qquad |r-1+e\cos\theta|\le 20e^2,\\
 |\Omega-1/2|&\le10^4(\epsilon/e) R_z^{-3}.
 \end{split}
\tag{AI8}
```

For details, on $`|L-1|\le e^2/100`$ the eccentricity branch has $`|e_L|\le1.1e`$, $`|\partial_L e_L|\le3/e`$. Solve for $`u`$ by contraction on $`|u-\theta|\le3e`$, using the sine and cosine bound 2. This gives $`|r-1|\le4e`$, $`|\partial_L r|\le 50/e`$. Put $`g=p^2/2-m/\sqrt{z^2+r^2}`$. Then $`|g|\le700e R_z^{-3}`$ and $`|\partial_L g|\le500 R_z^{-3}/e`$ by the displayed bounds. The equation $`L=(1+4\nu g)^{-1/2}`$ is a contraction on the stated $`L`$ disk with image in the much smaller bound of (AI8). In that image $`|e_L-e|\le3|L-1|/e`$, giving the second-order estimate on $`r`$ by $`|u-\theta|\le3e`$. The estimate on $`\Omega`$ follows directly. All numerical margins here also follow from $`e<2.1\cdot10^{-12}`$ and $`\epsilon\le e^5`$.

Since $`|r^2-1|\le9e`$, the first output in (AI7) has norm at most $`6e`$, using $`2\cdot9e R_y^{-5}`$ to bound the integrand difference before the factor $`y`$. The second has norm at most $`151e`$, using $`\int_0^\infty R_y^{-3/2}dy\le3`$. Cauchy's estimate along one complex input direction at a time therefore gives the matrix of Lipschitz bounds on the original ball

```math
                     \begin{pmatrix}
                       0.06 &48e\\
                       1.51 &1208e
                     \end{pmatrix}.
```

In the norm $`\max(\|w\|_\infty,\|\psi\|_\infty/100)`$ this is a strict contraction with factor less than $`1/10`$. Iteration yields an analytic dependence on $`\phi`$ in the strip. The integrable tail bounds and pointwise contractions make values at finite arguments computable. Indeed any fixed finite number of iterations uses only compact quadrature after truncating each infinite integral by its displayed tail. The same holds for derivatives on smaller strips by Cauchy integration.

By (AI8) and the original bound on $`\psi`$, the leading term of $`r^2-1`$ is $`-2e\cos(\phi+\tau)`$ with error at most $`6\cdot10^4 e^2`$. Expanding the first integral at zero height gives

```math
   \frac{p_s(\phi)^2}{2}=
   m+3me\int_0^\infty y R_y^{-5}\cos(\phi+\tau(y))\,dy
                       +\mathcal E(\phi),\qquad
                      |\mathcal E|\le 2\cdot10^5 e^2 .
```

For example bound the second-order remainder in $`(1+v)^{-3/2}`$ by $`3|v|^2`$ on $`|v|\le9e`$ and use $`\int_0^\infty y R_y^{-5}dy=1/3`$. The derivative error at zero is at most $`8\cdot10^5e^2`$. The integral with sine in place of cosine at zero exceeds $`1/300`$. Indeed $`\tau(5)\le5\cdot26^{1/4}/4<\pi`$, and on $`[1/2,1]`$ the sine exceeds $`1/16`$ by $`\tau\ge 1/(4\sqrt6)`$ and the chord bound on the first quadrant. The integral of $`y R_y^{-5}`$ there exceeds $`1/10`$. The entire tail after 5 costs only $`1/(3\cdot26^{3/2})`$. This proves (AI6).

## Long excursions with prescribed endpoint phases

Fix a sufficiently large $`Z`$ and use positive height on an excursion, now denoted $`z`$. At $`z=Z`$ take an outward velocity, and at the next inward crossing take its signed velocity in the same height coordinate. Let $`\alpha,\beta`$ be the real, **unwrapped** mean anomalies of these crossings. All the following bounds are uniform in the two phases modulo their period.

In the region $`z\ge Z`$, $`|p|\le 1`$, differentiation of (AI5) gives

```math
    0<c<F_{pp}<C,\qquad -F_{zz}\asymp z^{-3}>0,\qquad
                          |F_{zp}|\le C |p|/z^2.                \tag{AI9}
```

For example at fixed $`L,\theta`$ the force derivative has leading term $`2m/z^3`$. At fixed energy, $`L_z=O(\nu/z^2)`$ and $`\Omega_z=O(\nu/z^2)+O(\nu/(e z^4))`$, so these terms in the derivative of $`-F_z`$ are $`O(z^{-4})`$. Also $`\Omega_p=O(\nu |p|)`$ for sufficiently large $`Z`$, and $`F_{pp}=1/\Omega-p\Omega_p/\Omega^2`$. The constants can depend on (AI4). In particular, along any outward and then inward passage the integral of $`|F_{zp}|`$ in mean anomaly is bounded by $`C'/Z`$, since $`|p|\,d\theta=\Omega|dz|`$ on either leg.

At each starting phase there is a single threshold between return and escape for the small velocities of interest. Here are details independent of any assertion about symbolic dynamics. On the upward leg

```math
     -C/z^2\ \le\ d(p^2/2)/dz=-m z/(z^2+r^2)^{3/2}\ \le -c/z^2 .
```

Thus small positive launches return, while sufficiently large multiples of $`Z^{-1/2}`$ escape at positive speed. All intermediate velocities stay in $`|p|<1`$ throughout the high passage by this inequality and its downward counterpart. For fixed initial phase, the variational equations for $`(\delta z,\delta p)`$ have positive off-diagonals by (AI9). Initial variation $`(0,1)`$ gives a positive second component bounded below by a constant and a first component at least $`c'(\theta-\alpha)`$, by the diagonal integral bound. These estimates hold also for ordered differences of two trajectories up to any earlier return. For the latter statement, preservation of order alone follows by the two scalar differential inequalities on the connecting rectangle. For the uniform difference bound, integrate the variational estimate over the ordered initial velocities, which remain in the region up to the earlier return. Thus increasing the launch velocity strictly postpones a return. The threshold escapes with speed tending to zero, by openness of return and of positive-speed escape. Two distinct zero-speed escapes are impossible by the uniform positive velocity difference. The graph of threshold velocities will be denoted $`P_+(\alpha)`$. Reversal gives the graph $`P_-(\beta)`$ for inward velocities asymptotic to rest in the past.

The first return phase increases continuously from $`\alpha`$ to infinity as the velocity increases to the threshold. At a finite maximum the velocity has a strictly negative derivative, and all finite returns cross inward, so the inverse is smooth. Denote the initial and terminal velocities prescribed by $`\alpha<\beta`$ by $`P(\alpha,\beta),Q(\alpha,\beta)`$. Writing $`K`$ for the maximum height and $`l=\beta-\alpha`$, integration from that height gives on either leg

```math
           p^2\asymp 1/z-1/K,\qquad l\asymp K^{3/2}
                     \quad(K\ge2Z).                            \tag{AI10}
```

The length comparison uses the integral of $`(1/z-1/K)^{-1/2}`$ and the upper and lower bounds on $`\Omega`$. Physical duration has the same comparison. In particular heights tend to infinity with $`l`$. A threshold trajectory from the same phase is above this maximum when the returning trajectory turns. Its speed there is at most $`C/\sqrt K`$ by the integral to infinity. The lower difference bound therefore gives

```math
 |P(\alpha,\beta)-P_+(\alpha)|+
 |Q(\alpha,\beta)-P_-(\beta)|\le C l^{-1/3}                     \tag{AI11}
```

for large $`l`$. This bound matters when a later return has yet to be observed in an input stream.

We also need uniform first-derivative convergence in both endpoint arguments. Let $`a_1,b_1`$ be the top row of the fundamental matrix in $`z,p`$ on a passage, started at the identity at $`\alpha`$. Its determinant is 1 by (AI5) and $`b_1(\theta)\ge c'(\theta-\alpha)`$. Therefore

```math
 \frac{d}{d\theta}(a_1/b_1)=-F_{pp}/b_1^2,\quad
 \partial_\beta P=-z_\theta(\beta)/b_1(\beta),\qquad
 \partial_\alpha P=p_\theta(\alpha)+
                      (a_1/b_1)(\beta)\,z_\theta(\alpha).        \tag{AI12}
```

The second and third formulas differentiate the fixed-height condition at arrival, keeping the other endpoint phase fixed. The first identity bounds the variation of the ratio after a length $`L_1`$ by $`C/L_1`$. On each fixed initial length the returning orbits converge uniformly to the threshold ones by (AI11), as do the fundamental matrices by ordinary dependence. Take that length large and then $`l`$ large. The derivative in the terminal argument tends uniformly to zero and the derivative in the initial argument has a uniform continuous limit depending only on the initial phase. By (AI11) that limit is $`P_+'`$. Time reversal proves the corresponding statement for $`Q`$ with endpoints exchanged. This proves $`C^1`$ convergence, including for shifts by whole periods. Evaluation at any finite pair of sufficiently separated phases is computable by monotone shooting with strict bracketing, including when a trial equality cannot be decided. For example enumerate two close, transverse returning trials on opposite sides of the desired phase. The limit functions are computable by (AI11). The graph derivatives can also be approximated by the ratio tail bound along the limiting orbit.

## Joining the excursions

Take the small section $`z=0,p>0`$ with coordinates $`c=(\phi,p)`$ near the crossing $`c_*`$ of (AI6). On a downward crossing use reflection in height and velocity to keep this convention. Follow the orbit from $`c`$ a finite distance in each direction to $`|z|=Z`$. Use signed velocities of the **positive height** $`|z|`$. Denote by $`(\alpha(c),u(c))`$ the future outward data and $`(\beta(c),v(c))`$ the past inward data, choosing smooth real lifts of the phases on this small section. Both maps are smooth local diffeomorphisms by transverse passage. The two scalar functions

```math
        L(c)=v(c)-P_-(\beta(c)),\qquad
        R(c)=u(c)-P_+(\alpha(c))                               \tag{AI13}
```

are coordinates centered at $`c_*`$. Indeed both graphs at the high section are regular, their inverse images contain the two smooth central parabolic curves of (AI6), and those curves have distinct tangents there.

Index central crossings by consecutive integers. Between $`c_j`$ and $`c_{j+1}`$ choose an integer $`n_j\ge N`$ with $`N`$ a sufficiently large fixed integer. The phases of the intervening excursion are

```math
                 \alpha_j=\alpha(c_j),\qquad
                 \beta_{j+1}=\beta(c_{j+1})+2\pi n_j .
```

The join requires exactly

```math
 \begin{split}
 R(c_j)&=P(\alpha_j,\beta_{j+1})-P_+(\alpha_j),\\
 L(c_{j+1})&=Q(\alpha_j,\beta_{j+1})-P_-(\beta_{j+1}).
 \end{split}                                                   \tag{AI14}
```

Indeed these impose equality at both ends of the unique passage, with periodicity in the phase. The overall azimuth of the base is obtained by integrating $`\dot\varphi=\ell/r^2`$ from an arbitrary initial value. It imposes no further matching equation.

Use a sufficiently small closed coordinate square centered at zero in (AI13). At a last or first crossing with no further join set the remaining coordinate to zero for parabolic escape in that direction. To prescribe positive escape instead, set the last $`R`$ to a small fixed positive rational, or first $`L`$ to its negative for the past. The threshold and ordering estimate show that this gives a **uniform positive lower bound** for the final speed. For example the velocity difference from the threshold stays at least a constant times the initial excess on every high interval, by (AI9). These perturbed graphs can be kept strictly inside the square.

The right sides of (AI14), evaluated at a proposed sequence of coordinates, and these endpoint prescriptions give a contraction of the product of squares in the supremum norm. By (AI11) the values are small and by (AI12) each row sum of derivatives can be made less than $`1/4`$ by increasing $`N`$. The coordinate changes are fixed with bounded derivatives. Each row uses at most two adjacent sites, so the same estimates hold for finite, one-sided and two-sided sequences. The fixed point supplies the actual motion, since every section and every join is along a unique smooth solution. Infinite sequences have unbounded elapsed time by (AI10). Uniformly bounded $`n_j`$ give bounded height and unbounded $`n_j`$ give unbounded height.

For the one-sided result one can fix the starting placement. At the first central crossing consider $`r`$ as a function of $`(\phi,p)`$ at $`z=0`$. It has zero $`\phi`$ derivative at $`c_*`$ by evenness. Its $`p`$ derivative is nonzero, since $`L_p=-\nu p/\Omega\ne0`$ for the base action and at $`\theta=0`$ the derivative of $`L^2(1-e_L)`$ is $`-L(1-e_L)^2/e_L`$. Therefore a fixed-$`r`$ curve is transverse to the outgoing parabolic graph by (AI6). This statement persists on a section at a small **positive rational height** $`z_0`$ by ordinary finite flow, and then for a positive rational base radius near the reference one. Pull this curve back to the first central section. On a small compact subarc the single coordinate $`R(c_0)`$ parametrizes it near its zero and the remaining coordinate is a smooth function of it. Use this arc at the first site of the contraction, increasing $`N`$ and shrinking the coordinate range there if necessary. At $`z_0`$ the elapsed time since the first central section is bounded, and the future joins are unchanged. Set the base direction to the first coordinate axis at this initial epoch. The three positions are fixed rational vectors with a nonzero height. The velocities vary by just one real parameter with the same angular momentum and energy. For example radial speed is a local parameter there, since at the original crossing its derivative along the fixed-$`r`$ curve is nonzero by the Kepler formulas.

## Encoding a stream without knowing its last mark

Starting at the central site, each one in the stream creates a new join. Use $`n_j=N+k`$ if the mark occurs after $`k`$ zeros since the last mark, or since the start. A two also creates a join with that rule and then ends the sequence on the positive-speed prescription. Ignore any subsequent input. If no further mark occurs, the last site has the parabolic endpoint prescription.

This prescription is computable although the last case cannot be detected in finite time. First, a finite coordinate problem with specified ends has a computable solution by contraction. All the chart inverses can be computed in smaller local boxes by ordinary inverse tests at nonsingular points, with (AI11) and (AI12) for the high graphs. The common constants, compact boxes and $`N`$ can be fixed once for (AI4). The assertions here are existence of computable reductions for fixed rational parameters. Equivalently, strict contraction margins for all large joins can be obtained by truncating the ratio tail in (AI12), bounding finite-length dependence there, then using (AI11) and compact inverse tests. No infinitely precise return time is used as advice.

Second, a site $`j`$ joins away from the initial site influences its coordinates by at most a constant times $`4^{-j}`$. Iterate both contraction maps from zero $`j`$ times before the more distant site can affect the answer. At a still undecided join with at least $`k`$ zeros already seen, replacing the unknown tail by a parabolic end makes an error at most $`C(N+k)^{-1/3}`$ there, by (AI11). This controls the initial error as well by the contraction inequality on the common prefix, with factor at most $`4/3`$. This works even if a two occurs immediately after the known zeros, because its positive-speed prescription is made **after** the long join. Thus to compute any specified precision, read until the stream terminates by a two, enough joins have occurred, or an undecided gap is long enough. One of these happens in finite time. Solve the finite problem with the indicated truncation. The proof applies independently to each side of a chosen central site for two-sided coding.

The resulting physical motions have exactly the labels in the table by (AI10), (AI13) and (AI14). In the positive-speed case the uniform gap in the limiting mean velocity is retained for every possible length of the last wait. Thus a stream where the first one of an arbitrary binary sequence is converted to a two, all earlier entries being zero, reduces $`\mathrm{LPO}`$ even to computing the limiting velocity. The two other decision lower bounds are simple specializations. Use no twos. Finitely many marks is then equivalent to permanent escape. For boundedness, for each successive input bit emit a one preceded by no zeros if the bit is zero and by the current index plus one zeros if the bit is one. Gaps are bounded exactly when the original stream has finitely many ones.

Finally the two sets of labels $`\{\mathrm B,\mathrm H\}`$ and $`\{\mathrm P,\mathrm H\}`$ are effective countable unions of closed conditions. For the first use the existence of a two or a uniform bound on all gaps, and for the second use the existence of a two or finitely many ones. Their two tests give the classification. The following finite-prefix argument proves the strict comparisons. On streams with no two, every cylinder admits each of the three answers P, B and O. A reduction with just one $`\mathrm{FIN}`$ bit is impossible. At an input with one answer preserve a finite prefix fixing the postprocessor's answer for the actual bit value. Inside this cylinder take an input with a second answer. It must use the other bit value. Fix its finite postprocessing prefix as well. The third answer in the smaller cylinder has no possible bit value. Conversely two independent $`\mathrm{FIN}`$ tests cannot reduce to the four-way operation. The preprocessor could never output a two on any input, since its finite witness would give an open cylinder of inputs with locally computable discrete answer, whereas both original bits are arbitrary on every cylinder. This leaves only three possible replies. Apply the same prefix argument with four answers. With two directions the no-two product has nine answers on every cylinder. Three parallel bits permit only eight replies. This proves all the stated comparisons. $`\square`$

## A finite-time lower bound with only the velocity varying

The same construction sharpens the scope of the precision obstruction in AA. Use the fixed rational placement, the first-site arc and a future with all join integers equal to $`N`$. Compare it with a future differing only at join number $`j`$, where it uses a **fixed** larger integer $`K_0`$. The contraction estimate bounds the difference of the initial velocities by $`C4^{-j}`$, also in the single radial-speed coordinate. The same energies, angular momenta and masses apply. All these motions are uniformly bounded in the future by (AI10) and have a common positive gap floor by (AI3).

For the all-$`N`$ motions the heights are bounded by a constant. By (AI10) choose $`K_0`$ so large that each exceptional excursion exceeds that bound by a fixed large margin. At the top of the exceptional excursion the other trajectory is therefore distinguishable at the **same physical time**, regardless of any phase slip in intermediate passages. The gap discrepancy persists at a nearest integer time by the uniform speed bound from (AI3), increasing $`K_0`$ first if necessary. These query times are comparable to $`j`$ as $`j\to\infty`$ by the positive lower and finite upper passage times. Hence linear input precision in physical duration can be necessary at a fixed tolerance, even with only one real starting velocity parameter unknown, no possibility of later singularities, and no unbounded excursions in the compared examples.
