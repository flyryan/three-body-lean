# Prescribed lineups from one fixed triangle

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../LineupSequences.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_lineup.py)

**Research draft.** The full argument has not been verified in Lean.

The [lineup check](../../checks/README.md#checking-prescribed-lineups) tests finite bounds on two meshes for two specific systems. The step from these bounds to arbitrary sequences is a mathematical argument. Compare the [separate argument for a range of masses](exact_syzygies.md).

<details>
<summary>Definitions and results used below</summary>

* [AV · Can every prescribed sequence of lineups occur?](exact_syzygies.md)

</details>

Consider a record such as $`3,1,1,2,3,\ldots`$. It specifies which body is in the middle every time the bodies line up. A single time series of this kind leaves out the sizes, velocities and time between successive line-ups. Nevertheless it is possible to compute **one particular motion** with precisely that record, on a set where the dynamics reacts sensitively to changes of velocity. We construct such a set here. The checks require only six short lists of rational numbers for each mass triple.

This proposed computer-assisted proof is independent of the limiting argument in Theorem AV. It addresses the first part of [Moeckel and Montgomery's Question 4](https://arxiv.org/pdf/1412.2263#page=17) for explicit nonzero angular momenta. The orbits have very close simultaneous approaches. No large lower bound on their distance from total collision is intended.

## Two examples

Use planar Newtonian gravity with center velocity zero and centered energy $`-1/2`$. The signed angular momentum is $`j`$. Denote the unequal mass vector by $`m_*=(1800,1875,1950)/1874`$. Choose one row.

| System | Masses | $`G`$ | $`j`$ | $`\omega`$ |
|:---|:---|:---|:---|:---|
| Equal | $`(1,1,1)`$ | $`1/6`$ | $`2^{-56}`$ | $`10^{-7}`$ |
| Unequal | $`m_*`$ | $`937/5625`$ | $`2^{-64}`$ | $`10^{-8}`$ |

Here $`\omega`$ is a parameter width in the proof. The sum $`M`$ of masses equals $`W=\sum_{i<k}m_i m_k`$, and $`GW=1/2`$. Consequently the common side of the equilateral shape of unit mass radius is one.

**Proposed theorem AW.** Each system has the following properties.

1. There is a compact uniformly hyperbolic set for the reduced return map from one small-radius minimum to the next. On it this map is conjugate to the two-sided full shift on three symbols with a sign which changes at every step. The symbols are **exactly** the middle bodies at successive syzygies. The sign is the orientation at the minimum. All the crossings are transverse. Each even cyclic word gives a motion periodic up to rotation, and every two-sided word occurs. Uniqueness applies within the specified coding boxes.
2. There is also a **single fixed scalene triangle**, with rational coordinates, from which every one-sided sequence of symbols occurs. Only the initial velocities change. One can use

```math
 \begin{split}
 L&=j^2(1+10^{-18}/4),\\ q_1&=(0,0),\qquad q_2=(L,0),\\ q_3&=L\left(\tfrac12+10^{-30},
         \frac{\lfloor\sqrt{3\cdot10^{80}}\rfloor}{2\cdot10^{40}}\right).
 \end{split}                                                    \tag{AW1}
```

Each coded future has a unique launch in the stated construction. A change of faraway letters has exponentially small influence on it. One can compute it to $`p`$ binary places in polynomial bit work given the first $`O(p+1)`$ symbols. The same computation works in the two-sided case given that many symbols on either side.
3. These motions are bounded and free of collisions throughout the indicated time direction or directions. With $`R=\sqrt I`$ the mass radius we have $`j^2\le R<4`$ and $`r_{ik}>0.69R`$ for every pair. At the small-radius minima $`R<(1.001j)^2`$. From any such minimum to either adjacent line-up takes between $`1.755`$ and $`1.757`$ units of physical time. The first launch in (AW1) starts just after a minimum.

Reflection yields the opposite signed momentum. Strict estimates also give persistence on a neighborhood of each example, with slightly relaxed bounds. The placement is very close to equilateral, but has three different side lengths. The positive masses, momenta, energies and small scales in this theorem are mathematical input data. The estimates make no claim of laboratory accessibility.

## Equations used in the check

Take the Jacobi vectors

```math
 X_1=\sqrt{\mu}(q_2-q_1),\quad
 X_2=\sqrt{\nu}\left(q_3-\frac{m_1q_1+m_2q_2}{m_1+m_2}\right),
 \quad \mu=\frac{m_1m_2}{m_1+m_2},\quad
 \nu=\frac{m_3(m_1+m_2)}M .
```

Then $`R^2=|X_1|^2+|X_2|^2`$. The unit shape sphere has coordinates

```math
     n=(|X_1|^2-|X_2|^2,\ 2X_1\cdot X_2,\ 2\det(X_1,X_2))/R^2 .
```

Put $`p=n`$ at the positive equilateral shape. In the order $`12,13,23`$, let $`(A_i,B_i)`$ be the coefficients expressing a gap as $`A_i X_1+B_i X_2`$. Define

```math
 \beta_i=((A_i^2-B_i^2)/2,A_iB_i,0),\quad k_i=Gm_lm_m
          \quad(i\text{ denotes pair }lm).
```

The identities $`d_i=R/r_{lm}=(1+\beta_i\cdot(n-p))^{-1/2}`$, $`\sum k_i\beta_i=0`$ and $`\sum k_i=1/2`$ follow from the mass metric. Set $`V=\sum k_i d_i`$. Use $`dt=R^{3/2}d\tau`$, primes in $`\tau`$,

```math
 v=R'/R,\quad w=n',\quad a=\sqrt R,\quad b=\frac{\text{signed momentum}}a .
```

Use the following polynomial system, with the last variable accumulating elapsed time.

```math
\begin{split}
 n' &=w,\qquad g=-2\sum k_i d_i^3\beta_i,\\ w' &=g-(n\cdot g+w\cdot w)n-vw/2-2b\, n\times w,\\ v' &=(b^2-a^2)/2+w\cdot w/8,\qquad
 a'=va/2,\quad b'=-vb/2,\\ d_i'&=-d_i^3(\beta_i\cdot w)/2,\qquad t'=a^3 .
\end{split}                                                     \tag{AW2}
```

The energy constraint is $`v^2+b^2+w\cdot w/4+a^2=2V`$. For example, in complex notation take
$`X=R e^{i\theta}(\cos(\eta/2),e^{i\psi}\sin(\eta/2))`$. The shape has coordinates $`(\cos\eta,\sin\eta\cos\psi,\sin\eta\sin\psi)`$. The angular kinetic energy in physical time is

```math
 \tfrac12 R^2\left[
  (\dot\theta+\sin^2(\eta/2)\dot\psi)^2+
  (\dot\eta^2+\sin^2\eta\,\dot\psi^2)/4\right].
```

Elimination of $`\dot\theta`$ at signed momentum $`J`$ gives the Routhian term $`J\sin^2(\eta/2)\dot\psi-J^2/(2R^2)`$. Its curvature gives $`-2b\,n\times w`$. The radial equation and the constraint give $`v'`$. This also gives reconstruction by one scalar integral in each chart. In the numerical checks the signs and constants are tested separately by differentiating the physical shape twice with Newton's three forces.

## Coordinates near a small-radius minimum

At $`v=0`$ take $`z=(n_1-p_1,n_2-p_2,w_1,w_2)`$. Work in the northern hemisphere, reflecting if necessary. Write $`s`$ for the sign of the momentum in the integration being performed. Start with

```math
 \begin{split}
 n_3&=\sqrt{1-n_1^2-n_2^2},\qquad
 w_3=-(n_1w_1+n_2w_2)/n_3,\\ F&=2V-w\cdot w/4,\qquad
 b=s\sqrt{(F+\sqrt{F^2-4j^2})/2},\qquad a=j/|b| .
 \end{split}                                                   \tag{AW3}
```

For the analytic extension take $`a=s j/b`$. Throughout the extension dot products are bilinear. The initial clock is zero.

**Launch estimate.** If $`\max |z_i|\le d\le10^{-3}`$, $`p_3\ge.9`$, $`|p_1|+|p_2|\le.1`$, $`\|\beta_i\|_1\le2`$ and $`0<j\le1/8`$, each initial coordinate differs from its affine expansion at zero by at most $`5d^2`$, even for complex arguments. The first two $`n,w`$ entries, $`v`$ and time are already affine.

Indeed $`|\Delta n_3|\le d/4`$ by rationalizing with $`n_3+p_3`$, using the principal root. Substitution into $`2p_3\Delta n_3+(\Delta n_3)^2`$ gives remainder at most $`1.2d^2`$. The formula for $`w_3`$ gives $`|w_3|<.12d`$ and remainder at most $`2.4d^2`$. For $`x=\beta_i\cdot(n-p)`$ and $`r=\sqrt{1+x}`$ use

```math
                 1/r-1+x/2=x^2(r+2)/(2r(1+r)^2).
```

Since $`|x|\le2d`$ and $`\Re r\ge.998`$, the bound is $`2d^2`$. Thus $`|F-1|\le3d^2`$ by the cancellation of the linear terms. On this disk $`\Re\sqrt{F^2-4j^2}>.96`$, $`|b|>.98`$ and the derivatives of $`b,a`$ with respect to $`F`$ have modulus below one. This proves the estimate.

For a letter $`i`$ between two consecutive minima give the left and right halves three parameters each, two amplitudes $`\alpha_i`$ and $`\rho_i`$ respectively and their two lengths in $`\tau`$. In the following formulas the index $`i`$ means site in the word, and $`l_i\in\{1,2,3\}`$ its letter. Both triples are centered at the same stored vector $`c_{s_i l_i}`$ with width $`\omega`$ in every coordinate. Write their six **normalized deviations** as $`\xi_i`$, so that an actual triple is its center plus $`\omega`$ times its deviations. All amplitude moduli are strictly below four for $`|\xi_i|_\infty\le1`$.

There are two rational four-by-two matrices $`H_s`$. Put $`F_0=\mathop{\mathrm{diag}}\nolimits(1,1,-1,-1)`$. The left and right initial data (AW3) for letter $`i`$ are

```math
  z_L=H_{s_i}\alpha_i+F_0 H_{-s_i}\rho_{i-1},\qquad
  z_R=H_{s_i}\rho_i+F_0 H_{-s_i}\alpha_{i+1}.                   \tag{AW4}
```

Here $`s_i`$ alternates. The second half is run **backward** from the next minimum. The reflection into the north and time reversal together give the same signed momentum $`s_i j`$ for both integrations. At their respective shared minima the forward and backward data match exactly, including the sign reversal in $`w`$. The check includes invertibility of $`[H_s,F_0H_{-s}]`$. The matrix choice is only for conditioning. It approximates the two pairs of directions that grow on opposite halves of a rapidly rotating passage.

The [rational centers](../../checks/research/lineup_centers.json) are read as untrusted data. The option to generate them solves a linear shooting problem on the equilateral ellipse, inverts the four by four map sending section data to the first two shape coordinates at each end, and then uses a three-variable approximate Newton iteration toward $`n_3=v=n_1 w_2-n_2 w_1=0`$. No assertion about the accuracy of that computation is needed.

## A local certificate that works for all words

At the two candidate line-ups take the residual

```math
 \Phi_i=\left(n_{3,L},n_{3,R},a_L-a_R,\ [C,n_L-n_R],v_L+v_R,\ [n_L,w_L]+[n_R,w_R]\right),   \tag{AW5}
```

where $`[u,v]=u_1 v_2-u_2 v_1`$ and $`C`$ is the nominal final shape of either half. The dot product of the two-coordinate projection of the shape with that of $`C`$ is verified positive at both ends. Thus (AW5) at zero matches the first two coordinates on the unit circle. The energy and signs match the remaining normal speed. In fact after the physical reversal and reflection the second leg has the same signed spin as the first, and the two terminal $`w_3`$ before those operations are both negative. This verifies all four reduced state coordinates on the line and the two equations putting the endpoints on it.

For each signed letter the checker gives a real invertible six by six matrix $`B_i`$ and proves the following bound on a **complex** polydisk:

```math
              \|\xi_i-B_i\Phi_i\|_\infty\le\sigma,\qquad
  \sigma<\begin{cases}.05&\text{equal},\\ .011&\text{unequal}.\end{cases}
                                                                  \tag{AW6}
```

The six normalized coordinates at this site have modulus at most one. The incoming amplitudes from the neighboring sites can be arbitrary complex numbers with modulus at most four, in their actual units. This is the part of the check that allows independent choices of the other letters.

We give the details of the enclosure. Constants and guesses are rational or enclosed using integer square roots. Scaled integers in the polynomial work represent multiples of $`2^{-b_*}`$ with $`b_*`$ the specified precision. The [driver](../../checks/src/lineup.py), [complex comparison](../../checks/src/lineup.hpp), [polynomial arithmetic](../../checks/src/global_taylor.cpp) and [differentiation rules](../../checks/src/global_variations.hpp) give the implementation.

### Fixed nominal length

Propagate one half to its nominal length. Keep a real polynomial $`P`$ in a real cell parameter $`x\in[0,1]`$ plus four real polynomial columns $`Q_k`$ multiplied by free complex numbers of modulus at most one. Two columns include the factor $`\omega`$ and the other two include the factor four. The launch estimate and rounding give componentwise radii $`u`$ around this affine parameterization at the initial point. Use each cell's terminal polynomial values and proved terminal radii to start the next.

Let $`f`$ denote the field, $`\Delta`$ the cell length. Bound the residual of the affine predictor in three terms.

* For $`P_x-\Delta f(P)`$ use the sum of the moduli of the coefficients, including discarded products. In evaluating the arithmetic graph, if polynomial inputs have coefficient norms $`p_i`$ and errors $`e_i`$, a product has error at most the discarded tail plus the rounding allowance plus $`p_1e_2+e_1(p_2+e_2)`$. The prediction rule itself need not give an accurate Taylor expansion.
* For each $`Q_{k,x}-\Delta Df(P)Q_k`$ do the same using the differentiated graph. Add all four bounds.
* For the terms beyond linear order use the whole sizes of the four columns. If $`p_i`$ bounds a nominal node, $`d_i`$ bounds its total increment and $`e_i`$ bounds its part beyond first order, propagate product increments by $`p_1d_2+p_2d_1+d_1d_2`$ and the parts beyond first order by $`p_1e_2+p_2e_1+d_1d_2`$. Inputs have zero part beyond first order. Multiply output bounds by $`\Delta`$.

Denote the sum by $`r`$. Split the unit cell into $`m`$ equal parts, rescaling each to $`[0,1]`$. Around the nominal polynomial range on the part take complex disks with extra radii equal to the four column bounds plus a guard $`2^{-18}`$. Evaluate the graph and its derivatives on them. For multiplication of disks with centers $`x,y`$ and radii $`r,s`$, use center $`xy`$ and radius $`|x|s+|y|r+rs`$, paying also for center rounding. On the diagonal of $`A`$ bound the **real part** of $`(\Delta/m)Df`$ from above, and off the diagonal bound its modulus. The upper right derivative of the modulus of each error component is bounded by the corresponding component of

```math
                             Au+r/m.
```

This follows by integrating the derivative along the segment between predictor and true state. At a zero component use its upper one-sided growth. The negative diagonal contribution is retained.

Take $`c\ge0`$ with $`D=A+c\,\mathrm{Id}`$ entrywise nonnegative and a downward rounded $`1\le S\le e^c`$ from the first nine exponential terms. The terminal error is bounded by

```math
                         e^D(u_{\rm in}/S+r/m).
```

Indeed apply the constant matrix comparison, using $`e^{-c}\le1/S`$ for the initial term and $`e^{D t}\le e^D`$ entrywise for $`0\le t\le1`$ in the source integral. Multiplying the displayed bound by $`S`$ bounds the error everywhere on the part. Check that all its components are strictly below the guard. This closes the first-exit argument and justifies holomorphic dependence on the parameters.

The positive exponential is bounded by summing upward. After term $`k`$, if $`\|D\|_\infty/(k+1)=q<1/2`$, a tail allowance is the largest component of that term times $`q/(1-q)`$. The alternative positive-vector test finds $`z`$ at least as large as term $`k`$ with $`Dz/(k+1)\le z/2`$, in which case $`z`$ itself bounds the tail. Neither test relies on floating point eigenvalues.

### Variable terminal length and the inverse matrix

At the nominal end the result has real center $`C_*`$, two own columns $`X,Y`$, two neighboring columns $`U,V`$ and error $`E`$. Include the full sizes of the columns and $`E`$ in a disk about $`C_*`$ and enlarge every component by $`32\omega`$. On this disk verify $`\omega \sup |f_i|<32\omega`$ and $`\omega\sup\|Df\|_\infty<1`$. For the second check propagate a direction of unit maximum norm by magnitude bounds in the graph. The Picard integral on a complex time disk of radius $`\omega`$ is a contraction there. Choose rational $`f_*`$ at the center and enclose $`|f-f_*|`$ on the disk by $`d`$. The three own columns are now $`X,Y,\omega f_*`$ and the remainder is bounded by

```math
                          E+|U|+|V|+\omega d .
```

In particular actual time belongs to the last component of the enlarged disk, also for these complex choices.

Apply the affine expansion to (AW5), using $`C`$ from $`C_*`$. Include the quadratic products of the full variations in the last row. For example the residual error beyond the linear contribution of the error radii to $`[n,w]`$ is at most $`|\Delta n_1||\Delta w_2|+|\Delta n_2||\Delta w_1|`$. Invert the resulting six by six linear part exactly over the rationals to get $`B_i`$. If $`d_0`$ is the residual constant and $`e`$ its componentwise remainder bound, the test for (AW6) uses
$`\|\,|B_i d_0|+|B_i|e\,\|_\infty`$.

### Geometric checks

On each whole real cell verify $`n_3>0`$ or $`w_3<0`$. On the time extension disk verify $`w_3<-.65`$. Thus a first zero cannot be followed by another one before the intended contact. At contact the reciprocal gap for the two outer labels must be strictly smaller than both others. The lower gap ratio in the statement follows by bounding all three reciprocals throughout. The positive real data $`a,d_i`$ remain positive by their equations, and $`ab=sj`$. In particular the real motions are ordinary throughout the legs.

Check $`a<2`$, $`|b|<2`$ and $`v'>0`$ at the initial turn. Through the last cell that may have $`a\le1/10`$, each cell has $`v>0`$ or $`v'>0`$. The terminal time disk has $`a>1/10`$. Thus the initial turn is the only section $`v=0,\ a\le1/10`$ on each leg, and on the part where the minimum size can occur $`a`$ increases from its initial value. The test for $`a`$ at the minimum uses the vanishing of the linear part in $`b`$ in (AW3) and $`ab=sj`$.

The [verification script](../../checks/research/verify_lineup.py) performs all the tests on the following meshes, dividing each nominal length into the least number of equal cells obeying the step cap. The last columns give rounded-up maxima over the six signed letters, with separate lower bounds for the minimum ratio.

| Model | $`b_*`$ | Step cap | Degree | $`m`$ | Cells per half at most | $`\sigma`$ below | $`r_{ik}/R`$ above |
|:---|---:|---:|---:|---:|---:|---:|---:|
| Equal | 320 | $`1/8`$ | 48 | 2 | 645 | .046 | .704 |
| Equal | 384 | $`1/10`$ | 46 | 3 | 806 | .042 | .705 |
| Unequal | 320 | $`1/8`$ | 48 | 2 | 733 | .0106 | .692 |
| Unequal | 384 | $`1/10`$ | 46 | 3 | 917 | .0097 | .693 |

The two meshes reuse the same proposed parameters and the same proof code. They use different precision, degree and subdivisions. Separate tests differentiate directly from the three physical accelerations at 80 ordinary states. They detect both a change of gyroscopic sign and a cyclic error in the order of the gap variables.

## Coding, uniqueness and instability

For a prescribed two-sided word and sign, let $`\mathcal F`$ be the simultaneous iteration $`\xi_i\mapsto \xi_i-B_i\Phi_i`$. On the sequence space with the supremum norm it maps the closed half-unit ball into itself. On that ball its Lipschitz constant is at most

```math
                           \lambda=2\sigma .                       \tag{AW7}
```

Indeed at any point restrict one output coordinate to a complex line in an arbitrary unit direction. The disk of radius $`1/2`$ stays in the unit ball. The one-variable Cauchy estimate gives (AW7) without any factor for the number of coordinates. Each output uses just three neighboring sites, so there is no infinite-dimensional holomorphy assumption here. Contraction gives a unique real fixed point. Any zero in the unit boxes must be there because of (AW6). Each row is a true solution segment by (AW2)–(AW5) and the sign checks. The lower time bound gives a two-sided complete orbit.

If words and the sign agree through distance $`k`$ of the central site, their normalized deviations there differ by at most $`\lambda^k`$. Indeed the same local iteration applies $`k`$ times to the two fixed points in the decreasing common window. This proves continuity of the coded minimum state, using also the adjacent site in (AW4). Conversely, that state in the rotation quotient determines the orientation, and ordinary dynamics in the two time directions determines all the successive returns and all letters. A continuous injection of the compact symbolic space into the section is a homeomorphism onto its image. This proves the conjugacy. Even periodicity gives equality of the reduced states after the prescribed period, and a single rotation between the actual endpoint states.

Here are details for uniform hyperbolicity. This is a property of the four-dimensional **reduced** return map, at fixed energy and spin. We include the argument since a continuous conjugacy alone would not give it.

* At the fixed point, $`D(B\Phi)=\mathrm{Id}-D\mathcal F`$ is invertible on bounded two-sided sequences by the Neumann series. An input supported at $`k`$ contributes to its inverse at $`i`$ with norm at most $`\lambda^{|i-k|}/(1-\lambda)`$ because each factor moves support at most one place. All statements concern real coordinates.
* Replace each pair $`(\alpha_i,\rho_{i-1})`$ by the minimum coordinates $`z_i`$. This is a uniformly invertible change by (AW4). Two lengths remain at each site. The two equations $`n_3=0`$ eliminate their variations with nonzero coefficients $`w_3`$. The remaining four equations identify the forward and backward hit states using local coordinates $`a`$, the tangent projection along the equator, $`v`$, and $`[n,w]`$, with the correct reversals. These are coordinates because of the strict dot product and the nonzero normal speed in the energy equation. Each map from the nearby minimum section to the crossing section is locally invertible by transversality at both ends and backward integration. Their derivatives and inverses are uniformly bounded along the compact coded set. The reduced return is smooth locally there, by the same strict section tests and the absence of intervening small turns.
* After these changes one obtains an invertible operator

```math
                    z_{i+1}-A_i z_i=f_i ,
```

on bounded tangent sequences, where $`A_i`$ is the derivative of the return. Here $`z_i`$ denotes the variation. More explicitly, eliminate the time block by row operations and multiply the residual of the two hit maps by the inverse derivative of the second. These transformations, the original $`B_i`$ and their inverses, and the change at the minima use only a bounded number of adjacent sites. Hence a unit impulse still gives a bound $`C\lambda^{|i-k|}`$.
* For an impulse $`f_{i-1}=u`$, let $`z`$ be this bounded solution. The vector $`z_i`$ propagates exponentially to zero forward and $`z_i-u`$ does so backward. This splits $`u`$ into stable and unstable components. Intersection would give a bounded two-sided homogeneous solution, hence is zero. The spaces are invariant by characterization as forward and backward bounded vectors. Their projections are continuous, since the Neumann series for an impulse can be truncated uniformly and every finite term uses only continuous data. These bounds give uniform hyperbolicity.

## A common starting triangle

For a one-sided word start in the north. The only missing data in the first row of (AW4) are two incoming amplitudes $`\eta`$ in place of $`\rho_{-1}`$. We select them to meet (AW1) at a very short positive time from the minimum. The launch constraint has to work even when the first outgoing amplitudes vary with the entire future.

Write $`\delta=10^{-9}`$. Use a bar for the shape and momentum coordinate $`b`$ determined by (AW1), and $`b_0`$ for (AW3) at $`z=0,s=1`$. Let $`H_\pm^x`$ consist of the first two rows of the respective matrices and $`D=(H_-^x)^{-1}`$. The following inequalities are checked with rational intervals:

```math
 \begin{gathered}
 \|D\|_\infty <5\cdot10^{25},\quad
 \left|\bar b-b_0+\delta^2/8\right|<10^{-8}\delta^2,\\ \left\|D\big(\bar n_{12}-p_{12}-H_+^x\alpha_0\big)\right\|_\infty<2.9,
 \qquad |z|_\infty\le 2\cdot10^{-21}.
 \end{gathered} \tag{AW8}
```

The subscript $`12`$ here means the first two components. The bounds apply for every first letter, the full complex amplitude widths and $`|\eta|_\infty\le4`$. For the affine expression with real coefficients the maximum modulus in each row on complex disks is attained on the real box by choosing signs. The radius calculation is done in units $`j^2`$ before squaring.

For clarity we verify the small-time analytic estimates that let us impose the placement. With $`d=2\cdot10^{-21}`$ and $`|\tau|\le2\delta`$ we have

```math
 \begin{split}
 \|n_{12}(\tau)-n_{12}(0)\|_\infty&\le 4d\delta,\\ |b(\tau)-b_0+\tau^2/8|&<10^{-7}\delta^2 .
 \end{split} \tag{AW9}
```

For a direct bootstrap take $`\|n-p\|_\infty<2d`$, $`\|w\|_\infty<2d`$, $`|v|<2\delta`$, $`|b-1|<10^{-16}`$ and $`|a|<2j`$. At zero these hold by the launch estimate, using $`a=j/b`$. Within these bounds $`|\beta_i\cdot(n-p)|\le4d`$ and $`|d_i^3-1|<8d`$. Thus $`|g|_\infty\le16d`$ by cancellation, $`\|w'\|_\infty<200d`$ and $`|v'-1/2|<10^{-14}`$. Integration on rays strictly improves all the bounds, using $`ab=j`$. In particular $`|v-\tau/2|\le10^{-14}|\tau|`$. Integrating $`b'=-vb/2`$ and paying $`5d^2`$ at zero proves (AW9).

Set $`\tau=\delta(1+u)`$, $`|u|\le1/4`$. On this circle $`|2u+u^2|\ge7/16`$. By (AW8)–(AW9), the equation $`b(\tau)=\bar b`$ differs from $`2u+u^2=0`$, after scaling, by less than $`10^{-5}`$. Rouché's theorem gives exactly one root, simple and holomorphic in the data by uniqueness. It is real for real data. At this time the remaining placement condition is

```math
 \eta=D\left(\bar n_{12}-p_{12}-H_+^x\alpha_0
                    -(n_{12}(\tau)-n_{12}(0))\right).
```

The last term including $`D`$ has norm at most $`.0004`$. Thus the right side maps the complex ball of radius three into itself, and is a contraction there by the unit extra margin in $`\eta`$ and Cauchy's estimate on that term. The fixed point is holomorphic in the outgoing amplitudes, by locally uniform convergence. In particular it has norm below three. This substitution preserves (AW6)–(AW7) for the sequence starting with site zero. The north shape and radius give precisely the specified positions after a single alignment and translation. The center velocity can be fixed to zero. The sign checks exclude any intervening alignment before that start. This proves the second construction.

## Cost of computing the coded orbits

To obtain $`p`$ places of the section data, use $`O(p+1)`$ iterations from the center, allowing a sufficiently small multiple of $`2^{-p}`$ error per iteration. The half-ball has strict image margin and errors form a geometric sum by (AW7). Only sites within that many steps are needed. Each row evaluates a polynomial ODE over a bounded time on a compact region. It costs polynomial bit work to $`p`$ places. One proof uses fixed short Taylor disks with a strict Picard bound. On their half disks geometric tails allow degree $`O(p+1)`$. The coefficients are found by polynomial convolution, with $`O(p+1)`$ or polynomially many guard places sufficient by the finite graph recurrences. For instance on a fixed rescaled disk the coefficients are bounded, so a polynomial number of operations with bounded inputs and at most polynomial local amplification costs only polynomially many guard places. The number of disks for a row is fixed, independently of accuracy. Real time for the placement equation can be computed by bisection with the derivative bounded away from zero there, or by contraction in $`u`$. The $`\eta`$ equation uses another $`O(p+1)`$ contraction steps. All square roots, normalizations and reconstruction operations are on fixed compact regular sets. This proves the cost claim.

All strict tests used here persist under sufficiently small parameter changes. Equivalently one can keep the finite charts, boxes and inverse matrices at their reference values. Analytic ODE dependence on the compact parameter disks preserves the strict mapping, section and small-time inverse estimates. An independent variation in energy $`h`$ changes the $`-a^2/2`$ term in $`v'`$ to $`h a^2`$ and the $`4j^2`$ in (AW3) to $`-8h j^2`$. For varying mass and gravity one uses the actual equilateral side $`\sqrt{M/W}`$ and exact pair coefficients. Thus the conclusions are robust, with no estimate here of the size of the open neighborhoods. $`\square`$
