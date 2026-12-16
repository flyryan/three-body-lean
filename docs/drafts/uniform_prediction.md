# Searching a whole range of initial states

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AF · How many input digits are needed?](linear_precision.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)
* [CD · How close is a starting state to a failed prediction?](condition_distance.md)

</details>

Fix bounds on the physical inputs and on the observation time. We give an algorithm for an **entire family** of three-body problems, allowing all orientations, zero or nonzero spin, either sign of energy, and exact binary and triple collisions. One application is to find the worst possible approach to total collision anywhere in an uncertainty region. Another is to measure how much the initial data must be changed, at the same energy, to make total collision occur by a deadline.

## Uniform approximation

Take rational constants $`A\ge2`$, $`0<a<1`$. Let $`\mathcal B`$ be the following domain, including its boundary. The masses and $`G`$ are in $`[a,A]`$, initial positions and velocities have each component bounded by $`A`$ in absolute value, all initial gaps are at least $`a`$, and $`0\le H\le A`$. We use ordinary initial data in dimension two or three. The variables $`M_H,d_H`$ are defined in (CD1), with isolated binary continuation and arbitrary first total-collision time. They are defined even if the dynamics has already terminated before $`H`$.

**Proposed theorem BV.** For every $`n`$ one can construct two functions on $`\mathcal B`$ with **rational semialgebraic graphs** approximating $`M_H`$ and $`d_H`$ to absolute error at most $`2^{-n}`$, uniformly. The bit work of construction and the total description length are polynomial in $`1+n`$ for fixed $`A,a`$. Here a rational semialgebraic description uses Boolean combinations of signs of polynomials with rational coefficients. The input coordinates, masses, gravity, energy as determined by the input, and horizon are variables, not a list of sample points. In particular:

* Over an arbitrary nonempty semialgebraic subfamily given by rational polynomial tests one can approximate the infimum or supremum of either quantity in time polynomial in $`1+n`$ and the size of the tests. Use the ordinary dense encoding of polynomials, or charge their degrees in addition to their bit lengths.
* One can construct a rational semialgebraic **outer approximation** containing every collapse by $`H`$ in $`\mathcal B`$. Each admitted state lies within $`2^{-n}`$ in initial positions and velocities of a real collapse by that very deadline with exactly the same masses, gravity, center data and energy. The witness can lie just outside the input bounds. The positions may change. Restricting the outer approximation to a fixed triangle does not imply that each surviving candidate has a nearby exact solution on that triangle.
* The two scalar values are computable on real inputs in polynomial time with $`O(1+n)`$ places after the binary point from each input. This applies also when $`H=0`$, interpreting $`\mathcal C_0`$ as empty.

The constants and polynomial degrees may depend strongly on the bounds. In particular a growing negative-energy horizon is not a fixed constant in a long-time cost question. The construction is a complexity bound. Using real quantifier elimination in many variables is expensive even when the number of variables is fixed. No test of exact membership in the zero set of either function is assumed.

We first build a relation describing motion in the part of phase space needed to set a record. A crucial issue is **the number of matching variables**. There can be excursions through arbitrarily many scales even on the given compact input set. Taking a new group of variables on every scale would not give the result.

## A bounded number of visits

Work in centered orthonormal mass coordinates and retain $`R,v,k,w,\tau,\sigma`$ of Theorem CD. Write $`J`$ for centered spin and $`D_r=R\dot R`$. A record prefix is one ending at some ordinary or binary time $`u`$ before total collision with $`R(u)=\min_{[0,u]} R`$. On every such prefix,

```math
              R+|v|+|J|/\sqrt R \le C,\qquad
               \int_0^u (R+\|w\|^2)\,d\tau\le C .              \tag{BV1}
```

For the first bound on $`R`$, use $`I''\ge-4E_-`$ and interpolate between its two bounded endpoint values. The quantity $`v^2/2-k`$ increases where $`v>0`$ and decreases where $`v<0`$, by (S1) or its derivative formula, which is valid also with spin. Each positive component ends at a zero of $`v`$, since $`u`$ is a record. Each negative component begins at a zero or at the initial state. This bounds $`|v|`$. The spin estimate follows at $`u`$ from the first-touch argument of (CD4) if the record is small, and holds on the whole prefix since spin is constant. Finally $`\int dt/R`$ is bounded by integrating $`\dot D_r=2E+U`$, using $`U\ge\kappa/R`$. Thus $`\int R\,d\tau=\int dt/\sqrt R`$ is bounded, and the $`v`$ identity gives the remaining estimate.

We will use also the following version. On **any** prefix with $`v\le V_0`$ for a fixed positive constant $`V_0`$, the same conclusion holds with constants depending on $`V_0`$. Indeed $`d(R^{3/2})/dt=3v/2`$ bounds $`R`$ from above, and the negative-component argument bounds $`v`$ from below. Apply the spin estimate at the smallest radius of the prefix. The rest of (BV1) is unchanged.

In both cases the normalized core of the all-pairs system is compact with $`h_c`$ bounded below, as in (CD4). Partition the regularized clock into unit intervals and one possible remainder. Charge each full interval by

```math
                   \int (R+\|w\|^2)\,d\tau .
```

Its integrand in $`\sigma`$ extends continuously by the $`v`$ equation. Unless the entire interval lies near one of the limiting central rests of **either** sign, the charge has a uniform positive lower bound. Indeed a zero-cost limiting interval must have $`R=0`$ and $`w=0`$ on every ordinary part in the normalized description. It is a central rest, since a stationary shape in these variables has zero rotation and vanishing shape gradient. Binaries in the compact limit are isolated. The same finite-cover test as in CD makes the bound effective. Here and below a rest includes all choices of its spatial frame.

Combine consecutive full intervals in the same small rest neighborhood. For any fixed sufficiently small choice of those neighborhoods, every prefix in (BV1) now has a bounded number of pieces of the following two kinds.

* A short piece uses at most one unit of the regularized clock. It may contain a binary, including at an end.
* A central piece is entirely ordinary. Read it towards smaller radius, reversing time and velocities if necessary. Its inward log-radius length is the absolute difference of the two endpoint log radii. Where $`R\ge\delta>0`$ this length is $`O(1+\log^+(1/\delta))`$.

Components that touch at endpoints can be classified using smaller neighborhoods inside the charts. The number of pieces is independent of $`\delta`$. There is no uniform bound on the number of line-ups **within** a central piece.

## An analytic relation for a long central piece

We describe its small variables explicitly to deal with rotations and with nonzero spin. Put $`Y=X/R`$, $`\|Y\|=1`$. Use the inward time $`s=\log(R_0/R)`$ from the larger radius $`R_0`$, and fix the physical energy. On the piece

```math
 \begin{split}
 v&=-\sqrt{2(V(Y)+k)-\|w\|^2},\quad k=ER_0 e^{-s},\quad
 d t/ds=R_0^{3/2} e^{-3s/2}/(-v),\\ Y_s&=w/(-v),\qquad
 w_s=(\nabla_S V-vw/2-\|w\|^2Y)/(-v).
 \end{split}                                                    \tag{BV2}
```

Here $`V=RU`$ and the last gradient is on the unit sphere. The time formula measures positive duration even on a reversed piece.

At an equilateral rest use the two normalized Gram coordinates, a frame obtained by orthogonalizing the two columns, and the components of $`w`$ in that frame subject to tangency. In space complete the frame by the oriented normal. At an Euler rest use the two column axes of AM, a frame whose first direction is the occupied physical column normalized, and no rotation among the perpendicular directions. As in AM, the other column, its velocity components and the perpendicular velocity components of the first column suffice. The positive first length and the remaining velocity entry follow from unit length and tangency. The frame rate follows by differentiating the orthogonalization at Lagrange, and by the skew rate in AM at Euler. In both descriptions the reduced equations are analytic and independent of the spatial frame by rotation invariance. On a plane allow both frame choices of orientation. These changes and the conversions at an ordinary endpoint are algebraic, including the mass dependence of the central points by the unique simple Euler gap root.

The reduced variables $`z`$, measured from a rest, satisfy $`z_s=F(z,k)`$ with $`F(0,k)=0`$. By (AD4) and (AM1) the linearization at zero is hyperbolic on these variables. In particular the axis speeds of Euler have positive root $`1/2`$, and both roots on each perpendicular second-column component have positive real part. On a small mass patch fix a **constant** linear transformation and stable and unstable matrices $`A_-,A_+`$ at its center, using algebraic data. Write

```math
 z=(x,y),\qquad x_s=A_-x+f(z,k),\qquad y_s=A_+y+g(z,k).
```

Use $`\|e^{s A_-}\|,\|e^{-s A_+}\|\le C_1 e^{-c_1 s}`$ on $`s\ge0`$. On a sufficiently small complex neighborhood, $`f,g`$ vanish at $`z=0`$ and have arbitrarily small Lipschitz bound in $`z`$, uniformly in small $`k`$ and in all parameters of the patch. The difference of linearizations has been included in $`f,g`$. One can take finitely many such patches with strict margins. In particular a multiple eigenvalue needs no varying choice of eigenvectors.

For length $`l\ge0`$, prescribe $`x(0)=b`$, $`y(l)=c`$, the initial frame, $`k_0=ER_0`$ and $`R_0`$. Use

```math
 \begin{aligned}
 x(s)&=e^{sA_-}b+\int_0^s e^{(s-u)A_-}f(z(u),k_0e^{-u})\,du,\\ y(s)&=e^{(s-l)A_+}c-\int_s^l e^{(s-u)A_+}g(z(u),k_0e^{-u})\,du .
 \end{aligned}                                                   \tag{BV3}
```

This is a contraction in the sup norm, uniformly in $`l`$, mapping a small closed ball strictly inside itself for sufficiently small prescribed data. Every true piece in a smaller neighborhood gives data in these domains and is the unique resulting solution. Conversely the prescription gives an ordinary Newtonian segment if the physical algebraic constraints and $`k_0=E R_0`$ hold. Integrate the frame equation and the duration multiplier in (BV2), accounting for $`R_0^{3/2}`$ separately. Return also $`e^{-l}`$ for the radius change.

The two endpoints, the rotation between them and the duration multiplier have uniformly bounded holomorphic extensions on parameter boxes with fixed complex margins, using fixed-width length boxes along the nonnegative real axis. Indeed allow $`l`$ a small complex displacement and use $`s=\lambda l`$, $`0\le\lambda\le1`$, integrating on the straight line. The bounded imaginary displacement costs a fixed factor in the semigroup estimates. The integral norms with respect to the absolute line element stay bounded, including as $`l\to0`$. The contraction still holds. Integrating (BV3) in absolute value also gives

```math
                 \int |z(s)|\,|ds|\le C(|b|+|c|),
```

by the same kernel bounds and absorption. The frame generator is $`O(|z|)`$ and its integral is bounded, which proves the holomorphic bound for reconstruction. The exponential weight in (BV2) gives the duration bound. This is a statement about a relation using entrance **and** exit variables. The forward derivative for a long stay may grow exponentially.

## Producing the polynomials

Here is the bit-cost detail for (BV3). For $`0\le l\le C_2 p`$, all the endpoint maps on each box can be approximated to $`2^{-p}`$ by rational polynomials in polynomial bit work in $`1+p`$, including uniformity in the parameters. We give the construction to avoid assuming that an analytic function specified implicitly comes with cheap coefficients.

Use interpolation in a fixed number of real parameters on the boxes, shrinking the boxes by a fixed subdivision to fit their complex enlargements. For one real coordinate in $`[-1,1]`$ a bound on a fixed ellipse with foci $`\pm1`$ gives geometric polynomial error. This follows by substituting $`(z+z^{-1})/2`$ and truncating the Laurent series on the circle using the larger annulus. Interpolation at the $`N`$ cosine nodes of angles $`(j+1/2)\pi/N`$ has sup norm at most $`2N`$ as a map from nodal values, by the discrete cosine coefficient formula. Hence interpolation preserves geometric accuracy up to a polynomial factor, also in a fixed tensor product. A sufficiently large multiple of $`p+1`$ nodes per variable suffices after reserving extra digits. The cosines, weights and coefficients can be replaced by rational approximations. The cosine recurrence has coefficient sums at most $`3^N`$ for the basis polynomials, so polynomially many bits suffice even for output in ordinary powers.

It remains to evaluate a single sample to that accuracy. Use $`O(1+p)`$ iterations of (BV3) starting at zero. For real data and real $`l`$, each **exact iterate** is uniformly analytic in $`s`$ in disks of fixed size along the real segment. To check this, extend the integrals at a real center along a short complex segment by the differential equations with forcing from the previous iterate. At the center the real values are in the smaller ball, and the fixed uniform bound in a larger ball and sufficiently short segment preserve the enlargement by induction. The same proof works at the two endpoints. Partition into $`O(1+l)`$ fixed-size or shorter intervals, using $`N_0`$ cosine nodes per interval. At each iteration interpolate the forcings from the preceding nodal values. Interpolation of the exact forcing costs at most $`C e^{-c N_0}`$ in error. With errors $`e_j`$ in the preceding nodal values, the next nodal error is at most

```math
                C N_0 e_j+C e^{-c N_0}+\epsilon_{\rm arith}.
```

Here the kernel integrals are bounded independently of $`l`$. The recurrence starts at zero. Therefore $`N_0=C_3(p+1)^2`$ and arithmetic errors at most $`2^{-C_3(p+1)^2}`$ for sufficiently large constants keep all approximate iterates in the indicated analytic neighborhoods and give the required final accuracy. In this argument the factor $`O(N_0)`$ is allowed to act on numerical errors at every iteration. It does not multiply the truncation bound for **ending** the exact contraction.

The integrals of interpolating polynomials against the constant matrix exponentials can be evaluated to these precisions by ordinary series. Matrix arguments are $`O(1+p)`$, so truncating the exponential series after polynomially many terms gives any of the required polynomial bit precisions, by the factorial bound. Polynomial integration and the cosine recurrence use only polynomially many operations and bits. For example coefficient sums are bounded exponentially in a polynomial even after shifting and rescaling over the $`O(1+p)`$ range. For a short final interval use its own unit coordinate with the Jacobian in the integrals, so no tiny length is inverted. Fixed-dimensional algebraic functions are evaluated away from their singularities on the chosen real boxes. For the frame, the exact solution is uniformly analytic on the same type of short disks, by the bounded real interval solution and local ordinary equation. One may interpolate its generator from $`z`$ and integrate the resulting linear equation by short-interval Picard iteration. On each cell the generator has bounded norm, and integration of successive polynomial products costs polynomial work for polynomially many terms. Even a factor $`e^{C(1+l)}`$ in propagating these errors is absorbed by taking the exact fixed point and arithmetic more accurately by $`O(1+l)`$ places. The time integral is simpler. These estimates prove the claimed construction. Internal arithmetic at higher precision only evaluates functions at prescribed sample points. It makes no call to an unknown exact initial state.

## Joining the pieces without false records

A short piece uses the compact polynomial system of (2), with the scale and clock included. On the compact ranges of its inputs its endpoint map is analytic on fixed boxes, uniformly in duration at most one. If needed subdivide at a fixed number of constant parameter times. Interval Picard bounds give uniform complex disks, and the ordinary Taylor construction of the global flow gives rational approximations of cost polynomial in $`p`$. One may leave the algebraic parameters of the field separate, including the two signs for the energy and the maximal pair coefficients. The semialgebraic constraints at the initial lift include the energy, frame, momentum and gauge equations. Every ordinary overlap has a lift. Phases do not affect the motion.

For clarity, the following details specify how application to an optimization avoids a hidden test of consistency at exponentially small scales. Fix $`\delta=2^{-n-c_4}`$ with fixed large $`c_4`$. Enumerate the lists of pieces up to the constant bound above, each central piece in a length box up to $`C(1+|\log\delta|)`$. There are polynomially many lists. Use endpoint data in the chosen chart boxes as real variables. At each central end use ordinary scaled columns and velocities, namely $`Y`$ and $`\sqrt R\,\dot X=vY+w`$, with the indicated reversal of velocity if needed. At a short piece use lifted coordinates. Include the scale and elapsed time. Use these rules.

1. Consecutive short pieces keep the same lift. Between two central pieces or between a short piece and a central one, compare in ordinary coordinates on the central overlap. Require the three gaps divided by $`R`$ there to be bounded below by a fixed positive constant. When converting a lift use its polynomial or algebraic projection with $`h_c`$ bounded below. A fresh lift at such an overlap is harmless. Given a nearby ordinary state there is a nearby lift in a phase chart about the chosen lift, by the square-root or Hopf section, with phase chosen freely. No change of lift is made at a binary.
2. Keep the larger fixed compact chart bounds, require endpoint radii at least $`\delta/2`$, and impose the maps and matches to component tolerance $`\epsilon=2^{-C_5(1+n)}`$, using polynomial errors smaller by a fixed factor. Algebraic conversions, sign choices and domain constraints can be imposed exactly on the independent variables where applicable. In particular use actual ordinary states or admissible lifts as junction data, allowing error when comparing the polynomial outputs to these data. At binary endpoints admissible lifts may be taken in the closure of the normalized ordinary constraints. Equivalently consecutive short pieces may be combined into one bounded-duration map. At a free end within such a piece use the polynomial position projection and its mass norm directly. These conventions never require exact polynomial agreement with a singular endpoint.
3. Accumulate positive physical durations with the same tolerance, starting at the given data. For a proposed approach before $`H`$, require the final approximate time to be at most $`H-\delta^3`$, and allow the initial radius as an additional candidate without any time test. Minimize the final radius over these candidates.

Every true prefix in the bounded charts with the stated radius floor $`\delta`$ and terminal time at most $`H-2\delta^3`$ is represented. Indeed use its exact junction data, and the truncation errors fit. For soundness, each accepted list shadows a true prefix from the given input with physical time and final position errors at most $`\delta^3/4`$, on increasing $`C_5`$. Here is a direct error proof. On each short piece, the normalized equations with scale and time on the enlarged compact sets give bounded sensitivity. On each central piece the specified mixed data give a **true segment** by (BV3), whose endpoints have the prescribed errors. Starting instead at the nearby encountered ordinary end costs at most $`e^{C(1+l)}`$ in forward propagation, including when that end was the smaller one. Indeed continue in the log-radius coordinate with the same length, in whichever direction is required. All normalized ordinary equations are Lipschitz in a slightly enlarged neighborhood with $`|v|`$ bounded below. A perturbation smaller than the neighborhood margin divided by this factor stays inside by the ordinary differential inequality. Use the same physical energy at the perturbed start, or charge its small change in these smooth equations. The radius itself changes by at most the same order of factor. Each chart conversion costs at most $`\delta^{-C}`$, by the overlap conditions and the positive radius floor. Coordinate speeds at a binary are never converted to physical velocities. The total log length is $`O(1+|\log\delta|)`$ and the number of conversions is bounded. Thus the total error is at most $`\delta^{-C}\epsilon`$ for fixed $`C`$, and stays within all enlargement margins. This proof follows the prescribed clocks, with no inversion at a binary. It applies also to a spurious proposed list that does not obey the record inequalities. In particular the true observation in the minimization is no later than $`H`$ and does not pass through a total collision.

The proposed minimum is therefore at least $`M_H-\delta^3/4`$. To bound it from above use the actual minimum time, or the first time reaching $`\delta`$ if $`M_H<\delta`$. This is a record prefix. Before this end, $`|\dot R|\le C/\sqrt\delta`$. Trim it if necessary to end at $`H-2\delta^3`$, using the initial point if this would be negative. The new radius is at most $`M_H+\delta+2C\delta^{5/2}`$. The bounds on any subprefix used here follow from (BV1) on the original record prefix. This proves the desired uniform approximation.

## The fixed dimension and the distance to real collapses

Use the infimum in the preceding construction if a chart uses open inequalities. Its graph has a bounded-variable first-order formula by the lower-bound and arbitrarily-close-witness conditions. Variables for different lists can be reused inside a disjunction, padding the shorter lists. There are only a bounded number of pieces in any list, with a fixed number of scalar parameters, output entries and algebraic conversions per piece. Polynomial arrays and the nodes used to compute them are **coefficients** in the construction and require no auxiliary real variables in its final tests. The formula has polynomial bit size and degree in $`1+n`$. Thus [Renegar's fixed-variable quantifier elimination theorem, in the form of Theorem 13 here](https://people.mpi-sws.org/~joel/publications/semialgebraic_orbit_problem19.pdf#page=20), gives a quantifier-free formula in polynomial time. Denote the resulting approximation at precision $`p`$ by $`\widehat M_p`$.

For the second assertion in (CD1), use a slightly larger ordinary domain containing the closed ball of radius $`b=\min(1,\ell_0/8)`$ about every start, at unchanged masses and gravity. In this domain

```math
                   d_H(y)\le C M_H(y)^\alpha                  \tag{BV4}
```

for effective $`C,\alpha>0`$, by (CD2). Choose $`p=C_6(1+n)`$ so that the right side for $`M_H\le 2^{1-p}`$ is strictly smaller than both $`2^{-n}`$ and the common lower bound on the cap. Test

```math
                          \widehat M_p(y)\le 2^{-p}.             \tag{BV5}
```

Every collapse by $`H`$ passes. Conversely every passing point is within $`2^{-n}`$ of an actual collapse by $`H`$ with the indicated equalities, by (BV4) and the slack in the choice of $`p`$. Take the infimum of $`\|x-y\|_\infty`$ for passing $`y`$ in the ball, requiring the exact energy and center constraints as in (CD1), and take the minimum with $`b`$. This underestimates $`d_H(x)`$ by at most $`2^{-n}`$. Indeed if a witness to (BV4) is outside the ball, the cap still applies. The equalities are semialgebraic on ordinary starts and the number of new variables is fixed. A second elimination proves the graph claim for $`d_H`$. For optimization, add the given subfamily constraints and use rational bisection on the value with a fixed number of extra places. Use (BV5) in the original domain to obtain the stated outer approximation.

Finally, uniform continuity with a power bound is needed when the data are supplied by approximation oracles. For $`M_H`$ at fixed $`H`$ use the uniform perturbation estimate of AG with (AF2). Its constants are uniform throughout a slightly enlarged domain, including in the masses and gravity. Equivalently follow the common valid charts up to the first small-radius stop, beyond which both running minima are small. In time the running minimum to the power $`3/2`$ is Lipschitz by (BV1) on the record set. On strict prefixes this follows by the running-minimum derivative rule for an absolutely continuous function, and at collapse by continuity. Thus $`M_H`$ is jointly Hölder.

To transfer the estimate to $`d_H`$, take a witness $`y`$ to a distance strictly below the cap for one input. For the second input first change the center data of $`y`$ to the indicated values, including the small correction due to the new masses. Correct the centered energy by dilating the relative positions while keeping the relative velocities. The derivative in the dilation factor at one is $`U(y)`$, uniformly positive in the enlarged domain. Thus the required change is bounded by a constant times the change in the data, even at rest. The corrected witness has small $`M_H`$ for the new masses, gravity and deadline by the first power estimate. Apply (BV4) to find a true witness, with error bounded by another positive power. All statements use sufficient slack in the enlargement of the domain. For larger changes the trivial bound suffices. The cap is Lipschitz, so one can take infima, switch the two inputs and obtain the uniform power estimate for $`d_H`$ too. Round the real inputs to $`O(1+n)`$ places and evaluate the constructed graphs there by bisection, using the enlarged domain and clipping the horizon at zero if necessary. This proves the real-input assertion. $`\square`$

The tests have a direct interpretation for finite measurement errors. Given a semialgebraic error region, they bound the smallest attainable size over the **whole** region. They also give arbitrarily tight absolute approximations to the amount of further input change permitting an actual failure by the deadline. At the boundary of exact feasibility, taking a finer tolerance need not yield a finite yes-or-no test.
