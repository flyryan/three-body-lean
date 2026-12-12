# A hard counting problem in a short time interval

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)
* [BV · Searching a whole range of initial states](uniform_prediction.md)
* [BW · A forecast for a region of starting data](family_positions.md)
* [CA · Large errors without any collisions on nearby paths](ordinary_deadline.md)
* [CI · What is the chance of ever entering a region during a time interval?](visit_law.md)

</details>

The visit in Theorem CI can be much harder than a single prediction. Here the number of bodies, masses, observation horizon and initial physical bounds are fixed. All motions used are collision-free, even between observations. A very small pair serves as a clock. Several readings can test the remainders of an unknown integer upon division by different primes.

**Proposed theorem CJ (using the interval lemma of CA).** The general visit probability problem of Theorem CI is $`\#\mathrm P`$-hard under a polynomial-time reduction with one probability query at polynomial absolute bit precision. More specifically this holds under the following restrictions.

* The motion is planar, $`G=1`$, with masses $`(1,1,10)`$, or fixed rational masses in a sufficiently small neighborhood, including three different ones. The observation interval is $`[0,3]`$.
* Each of the twelve initial Cartesian coordinates is uniform on its own positive-length rational interval, independently. The intervals lie in a fixed compact ordinary region. The whole box gives ordinary motion through time 3, with inverse minimum gap and inverse minimum mass radius bounded by numbers of polynomial bit length. The same rational noncollinear placement can be used as the midpoint of the position intervals in every instance.
* One may ask whether **one rational polynomial in the positions** is ever negative, with no explicit time dependence. One can instead ask if it ever vanishes. Alternatively use a list of rational observation times in $`[2,3]`$ with a ball or the exterior of a ball tested on one relative position at each time, asking for their union.
* The lower bound also holds with only one uniformly uncertain Cartesian velocity component, the other initial coordinates being fixed rationally. The full-dimensional version makes the comparison to CI possible.

The degree and length of the observation test are charged as in CI. The polynomial in the autonomous test varies with the instance. The errors in the input box may be very small. The theorem concerns absolute *bit* accuracy and does not rule out inexpensive coarse approximations. A deterministic polynomial-time general algorithm would give such an algorithm for counting satisfying assignments of Boolean formulas. This differs from the input-precision obstruction of AA and from the [restricted problem studied by Vasiliev and Pavlov](https://arxiv.org/abs/1704.08762). We do not suppose that a small error has made an individual trajectory impossible to predict.

We give details of the transfer from Newton's equations. In particular we need a direction in **ordinary Cartesian velocities** along which the clock frequency changes sufficiently fast, and an error estimate on an entire interval along that direction.

## A family entering a fast bound pair

Use the constants

```math
                \alpha=18/25,\qquad \beta=36/25 .
```

For a small dyadic $`\rho`$ use length and time units $`\rho,\rho^{3/2}`$ for the fast motion. We first establish the following facts.

There is a fixed rational triangle $`q^*`$, and a family of incoming velocities $`p_\rho`$ at $`q^*`$ with a specified common drift, such that the ordinary motion goes into a bound, escaping configuration of CA. The pair has nonzero internal angular momentum bounded away from zero in the new units. The time to an inward section of mass radius $`\rho`$ is $`t_\rho`$, in a fixed closed subinterval of $`(0,1)`$. At that section the subsequent normalized motion has a bounded finite passage followed by the escape. Let $`a`$ denote the ordinary initial positions and velocities, $`a_\rho=(q^*,p_\rho)`$, $`t_\rho(a)`$ the time to that section, and $`K_\rho(a)`$ the limiting **cycles per unit scaled time** of the inner pair. In particular $`t_\rho=t_\rho(a_\rho)`$. On a ball of radius $`c\rho^\beta`$ about $`a_\rho`$ the following bounds hold with fixed constants:

```math
 \begin{split}
  0<c_0\le K_\rho\le C,\qquad
  \|D K_\rho\|\le C\rho^{-\beta},\qquad
  \|D^2 K_\rho\|\le C\rho^{-2\beta},\\ \|D t_\rho\|\le C,\qquad
  \max_i|\partial_{p_i}K_\rho(a_\rho)|\ge c_0\rho^{-\alpha}.
 \end{split}                                                     \tag{CJ1}
```

The minimum of every gap, and hence of the radius, is at least $`c\rho`$ through time 3 on this entire ball. Derivatives are in the original coordinates, with the subscript on the section kept fixed.

**Construction.** Use the incoming equilateral rest at zero energy and spin of (CA5), rescaling velocities by the square root of the gravity ratio to set $`G=1`$. Take a sufficiently early point of its nonconstant unstable orbit so the whole earlier orbit lies in a small rest chart. Change radius by similarity so the chosen point is at unit radius. At this point the rest chart opens onto a finite ordinary passage and an escape satisfying the strict inequalities (CA4). These hold also in an open neighborhood by finite ordinary transport, and we may go further along this escape to use the tube (BW2). In fact the outer distance tends to infinity with positive radial speed, the inner binding is separated from zero and its angular momentum is separated from zero. The inner gap is bounded above and below positively. By increasing the fixed starting distance of the tube we have the estimates of BW with the exterior distance as $`D_0`$ up to fixed factors. Only real nearby starts have to satisfy physical constraints.

In inward log radius, on the planar zero-energy and zero-spin shape system, the growing rates are $`3/4`$ and $`(1+\sqrt{22})/4`$, both strictly between $`\alpha`$ and $`\beta`$. The negative rates are $`1/2`$ minus these rates. This is the linearization in (AD4), or (CA5) with the equilibrium clock change. Small changes of the masses preserve the strict inequalities, the saddle splitting and the indicated ordinary escape by continuous dependence of the local unstable graph and the strict tests.

Use local shape coordinates with the two stable and two unstable coordinates $`b,c`$ chosen linearly so the shape displacement is $`b+c`$. This is possible because each spectral subspace is a graph over the two shape components. Fix the unstable end coordinate $`c_*`$ of the chosen unstable point. At the start prescribe the shape of a fixed rational Cartesian triangle sufficiently close to equilateral in this chart, at small fixed radius $`R_*`$. Here $`R_*`$ is determined by the triangle, with no rationality requirement on $`R_*`$. Centering and choice of orientation cause no restriction. Use length $`l=\log(R_*/\rho)`$ and prescribe $`c(l)=c_*`$. Solve (BV3) with $`b(0)`$ equal to the prescribed displacement minus $`c(0)`$. This slight change of the boundary condition is a contraction as well. Indeed the unstable formula gives $`c(0)`$ with nonlinear Lipschitz constant as small as desired. Substitute that formula into the stable initial term before iterating. All prescribed quantities are small and the nonlinearities vanish to second order. Reconstruct the physical frame with the prescribed initial orientation. Take the center velocity to be $`(1,0)`$ and the initial center at zero, using a centered rational placement. The section time stays in a compact subinterval of $`(0,1)`$ because $`-v`$ stays between fixed positive bounds and the time integral is comparable to $`R_*^{3/2}`$ for large $`l`$. Choose $`R_*`$ small at the outset.

We give two estimates on this solution as $`l`$ grows. Its initial velocity is within $`O(e^{-\alpha l})`$ of the limiting stable launch at this placement, and the reduced exit state converges to the chosen unstable point. Both assertions hold on fixed small complex disks in $`l`$ about large real values. For the first compare to the contraction on the half-line with the same initial shape and the bounded stable solution. In the equations for the difference on $`[0,l]`$ the only boundary discrepancy is bounded and occurs at the unstable end. In the norm

```math
            \sup_{0\le s\le l} e^{\alpha(l-s)}|\Delta z(s)|
```

its propagated size is bounded. Both kernels have bounded weighted integral norms since the unstable rates exceed $`\alpha`$, and substitution of the initial condition has the same bound. Absorb the small nonlinear Lipschitz terms. For the second compare instead with the unstable solution translated to have exit $`c_*`$. The discrepancy is at the initial end. Use the weight $`e^{\epsilon s}`$ with $`\epsilon`$ positive and smaller than both stable decay rates. The same integral estimate applies. For complex lengths use the segment $`s=\lambda l`$, $`0\le\lambda\le1`$, with real parts in the weights. The two comparison solutions extend to this strip by the small analytic field near the rest, or the same integral equations. The kernel bounds change by fixed factors as in BV. By Cauchy's estimate the first bound also holds for the derivative in $`l`$, and the derivative of the reduced exit state tends to zero. In particular

```math
                         |\rho\,p_\rho'|\le C\rho^\alpha .         \tag{CJ2}
```

**Perturbations of the launch.** Now allow all ordinary components to vary. In the rest neighborhood use the analytic equations (BV2) with the energy variable $`k`$ and include rotation and angular momentum. Besides the shape rates, the rates at the rest are $`-1`$ for $`k`$, $`1/2`$ for the scaled spin and zero for the angle. The spin rate follows directly from $`J/\sqrt R`$ and the angle is cyclic. Thus the maximum real part is strictly below $`\beta`$. The linear semigroup is bounded by $`C e^{\beta_0 s}`$ for some $`\beta_0<\beta`$. On a sufficiently small complex neighborhood the difference from the constant linearization in the variational equation is uniformly small. Variation of constants and Gronwall give a bound $`C e^{\beta s}`$ on perturbation growth as long as this neighborhood is respected. The orientation can equally be kept as an unwrapped angle with analytic rate independent of it. Adjusting the entrance radius changes the terminal log length by a smooth bounded-derivative function. Consequently a ball of radius $`c\rho^\beta`$ stays within all allowed margins, with a complex enlargement of comparable radius by choosing $`c`$ smaller. The normalized exit coordinates have derivative bounded by $`C\rho^{-\beta}`$. The derivative of the physical time integral is bounded by a constant, since

```math
                          \int_0^\infty e^{(\beta-3/2)s}ds<\infty .
```

The factor $`R(0)^{3/2}`$ and upper-limit variation have bounded derivatives in the original units. All pre-section gaps are comparable to the radius, and the later lower bounds follow from the fixed ordinary passage and (CA4). These estimates are also valid for small signed changes of energy made by the perturbations.

**The asymptotic clock.** In the tube (BW2) the lifted oscillator amplitudes and inner energy converge with errors $`O((D_0+\theta)^{-2})`$, uniformly on the fixed complex enlargement. Their limits are holomorphic functions of the section data. Use the two-dimensional square-root lift $`x=u^2`$ in complex planar notation, with the real plane understood when using this shorthand. The limiting oscillator

```math
                   u_*(\theta)=A_1^*\cos\theta+A_2^*\sin\theta
```

has independent real columns. In fact the inner spin is proportional to $`\omega\det(u,z)`$, by differentiating $`u^2`$ and using the physical clock. The determinant in the limit is nonzero by (CA4). Thus $`x_*=u_*^2`$ is a regular embedded closed curve on $`\mathbb R/\pi\mathbb Z`$, since $`u_*^2`$ identifies exactly opposite points and has nonvanishing derivative there. The limiting clock density $`h(\theta)=|u_*|^2/\omega_*`$ is positive and $`\pi`$-periodic. In the scaled time $`\tau`$ measured from the inward section,

```math
                \tau=\int_0^\theta h(s)\,ds+C_*+O(1/\theta)
```

for large $`\theta`$, with the earlier finite passage absorbed in $`C_*`$. This follows by integrating the $`O((D_0+\theta)^{-2})`$ difference in clock densities. The constant depends analytically on section data, by uniform complex convergence using bilinear squares. Put $`K=1/\int_0^\pi h`$. The inverse clock of this limiting ellipse gives the following readout for the physical relative position $`x`$ of the inner pair. Denote the normalized state at the inward section by $`z_\rho(a)`$, including orientation. Then for $`2\le t\le 3`$,

```math
 \frac{x(t,a)}{\rho}
   ={\cal E}\left(z_\rho(a),
        \rho^{-3/2}K_\rho(a)(t-t_\rho(a))\right)+O(\rho^{3/2}).
                                                                  \tag{CJ3}
```

Here $`\mathcal E`$ includes the phase shift and is periodic of period one in its second variable. It has bounded first and second derivatives on the fixed real neighborhoods. Distances on its image for each fixed $`z`$ are comparable, with uniform positive constants, to the circular distance between the arguments. This follows from compactness, the nonzero tangent and injectivity on the circle. The scaled velocity $`\rho^{1/2}\dot x`$ is likewise $`K_\rho\,\partial_2\mathcal E`$ at the displayed phase up to $`O(\rho^{3/2})`$, by (BW1). The estimates hold also on a fixed enlargement of the time interval. The limiting energy and $`K_\rho`$ are independent of the section frame. The usual two-body period formula applies to the limiting ellipse, or follows by integrating $`h`$. For the gravitational parameter $`g`$ of the inner relative equation and specific energy $`\varepsilon<0`$ this gives cycles per unit time $`(-2\varepsilon)^{3/2}/(2\pi g)`$. In the scaled state at time 2 the error from substituting its current specific energy is $`O(\rho^3)`$ by the oscillator energy estimate.

The holomorphic bounds on the section neighborhood and Cauchy's estimate give the first two frequency derivative bounds of (CJ1). To prove the lower bound keep the measuring units $`\rho`$ **fixed** and vary the launch from $`p_\rho`$ to $`p_{a'\rho}`$ for $`a'`$ near 1. The frequency for the latter launch measured in its own units is a function of its reduced section data, so tends to $`K_*>0`$ with derivative in $`\log a'`$ tending to zero by the exit estimate. In the fixed units it is exactly

```math
        K_\rho(q^*,p_{a'\rho})
            =(a')^{-3/2} K_{a'\rho}(q^*,p_{a'\rho}) .
```

Both sections are reached in the same rest chart for $`a'`$ sufficiently close to 1. Differentiation at 1 thus gives a limit $`-3K_*/2`$. By (CJ2) at least one ordinary Cartesian velocity partial derivative has the stated size. This finishes (CJ1).

## Reading the clock with rational data

All the required data at scale $`\rho`$ can be computed to any fixed multiple of $`\log_2(1/\rho)`$ places in polynomial bit time in this logarithm. The unstable point may be chosen as a fixed backward shift of (CA5) by the linear amplitude motion. Its local series has a geometric tail on a smaller box by the same analytic construction as (BA10). For perturbed fixed masses use a fixed small unstable end coordinate in the open escape neighborhood, which can also be taken rational. The contraction with the changed initial condition above is evaluated by the interpolation and iteration argument for (BV3), with the same bounded analytic kernels. It returns the initial velocity and section time. Logarithms of length scales can be computed by range reduction and the convergent logarithm series on a fixed ratio range. Gravity and mass conversions are algebraic. Constants for the neighborhoods can be chosen once, independently of the Boolean formula. Existence of fixed sufficiently small neighborhoods suffices for a polynomial-time reduction. The choices can also be made by strict enclosure tests, since the spectral inequalities, contraction margins, finite passage and escape conditions are strict.

For nearby rational launches in the ball use AA on the fixed interval. The positive gaps and minimum radius found above give $`B=O(1+\log(1/\rho))`$ in (AA1). A short secant as in CH supplies velocities to the required accuracy. At time 2 the frequency from the scaled two-body energy therefore gives $`K_\rho`$ with error $`O(\rho^3)`$. Approximate its Cartesian velocity derivatives at $`a_\rho`$ by forward differences of step $`\rho^3`$. Each derivative error is bounded by $`O(1+\rho^{3-2\beta})=O(1)`$ using (CJ1). Rounding the reference launch to e.g. $`\rho^{20}`$ accuracy throughout costs less than this allowance. Choose the component of largest computed absolute derivative and write $`D`$ for its **signed** estimate. Thus $`|D|\ge c\rho^{-\alpha}`$ for sufficiently small $`\rho`$, and the relative error is $`O(\rho^\alpha)`$. Denote its coordinate unit vector by $`e_j`$.

Take a rational step $`\Delta`$ equal to $`\rho^{3/2}/((2-t_\rho)D)`$ up to relative error $`O(\rho^\alpha)`$. It can have either sign. For a parameter $`s`$ with $`|s|\le M+1`$ consider the launches

```math
                     a(s)=a_\rho+s\Delta e_j+O(\rho^{20}).        \tag{CJ4}
```

The error is uniform and can vary independently in every other coordinate. We will take $`M`$ large and $`\rho`$ a sufficiently small inverse power of $`M`$. Thus the whole box is in the ball of (CJ1). For $`t\in[2,3]`$ set $`\phi_t=\rho^{-3/2}K_\rho(a_\rho)(t-t_\rho)`$ and $`z_*=z_\rho(a_\rho)`$. Then

```math
 \frac{x(t,a(s))}{\rho}
      ={\cal E}\left(z_*,\phi_t+s\frac{t-t_\rho}{2-t_\rho}\right)
                 +O\big((1+M)^2\rho^{3/50}\big).                 \tag{CJ5}
```

Indeed the phase error from the quadratic remainder in $`K_\rho`$ is at most

```math
           C(1+M)^2\rho^{3/2+2\alpha-2\beta}
                 =C(1+M)^2\rho^{3/50}.
```

The time and slope errors cost $`O((1+M)\rho^\alpha)`$ by (CJ1). The section displacement costs $`O((1+M)\rho^{3/2+\alpha-\beta})`$, and the errors from numerical rounding in (CJ4) are smaller still. The clock value at $`s=0`$ need never be found as an unwrapped phase. Notice that the factor $`3/50`$ is positive for the indicated masses. This is why we kept both shape rates in the construction.

## Encoding an assignment

We reduce from counting satisfying assignments of formulas with at most three literals per clause, a [complete counting problem, as explained before Theorem 7.1](https://cse.buffalo.edu/~regan/papers/pdf/ALRch29.pdf#page=26). Give each variable a distinct odd prime $`p_i`$ and put $`M=\prod_i p_i`$. One may use the first such primes, found by sieving in polynomial time. Their values are polynomial in the number of variables by the prime number theorem. Only the bit length of $`M`$ is charged. Make a list of forbidden congruences

```math
                              k\equiv r\pmod P .
```

First forbid all individual residues except 0 and 1. For each clause forbid the simultaneous values falsifying it by the Chinese remainder theorem, using the product of the primes of its variables. Remove tautologies and repeated literals first. Empty clauses are immediate. The list length and each modulus are polynomial, $`3\le P\le M`$. In $`0\le k<M`$ the allowed integers are in bijection with the satisfying assignments.

Take $`\sigma=M^{-3}`$ and choose $`\rho`$ dyadic so small that the error in (CJ5) and the rounding allowances in the following tests are less than $`\sigma^5`$. For example use $`\rho=2^{-C_1-400\lceil\log_2(2M)\rceil}`$ with a large fixed even $`C_1`$. Then $`\log(1/\rho)=O(1+\log M)`$. Take $`s`$ uniform in $`[-1/2,M-1/2]`$. In the chosen velocity component this gives an ordinary rational interval after rounding the center to within $`\rho^{20}`$ and using the rational step. For every other coordinate one may take the fixed rounded value or an independent uniform interval with that center and half-width $`\rho^{20}`$. Use exact $`q^*`$ in the centers. These are the distributions in the theorem.

Here all ball tests are written on $`X=x/\rho`$. Use rational approximations to the indicated centers and scales to error below $`\sigma^5`$. They can be obtained by the position and velocity evaluations above.

1. At $`t_0=2`$ take the exterior of the ball centered at the reference $`X(2,a_\rho)`$ of radius $`\sigma U_0`$, where $`U_0`$ approximates $`|\rho^{1/2}\dot x(2,a_\rho)|/K_\rho(a_\rho)`$. This quantity is bounded above and below positively. It gives the local speed per cycle of the limiting curve to error $`O(\rho^{3/2})`$.
2. For each forbidden pair $`(P,r)`$ with $`0\le r<P`$, choose a rational time

```math
                      t_i=2+(2-t_\rho)/P+O(\rho^2)
```

in $`[2,3]`$. Choose them distinct even for repeated moduli, using sufficiently many extra bits. The ball at this time has squared radius $`\sigma`$ and center $`X(t_i,a(r))`$ evaluated at the rounded nominal coordinates. Test its interior.

All times and tests have polynomial bit descriptions. Write $`B_i(X)<0`$ for each test, so $`B_0`$ is radius squared minus distance squared and the others have the opposite sign convention. We want the probability of **avoiding** all the tests.

By (CJ5), its lower chord bound and the speed at the reference, passing the first avoidance test requires $`|s-k|\le\sigma+C_2\sigma^2`$ for an integer $`k`$ in $`[0,M)`$, and $`|s-k|\le\sigma-C_2\sigma^2`$ suffices. Indeed the lower chord bound first implies $`|s-k|=O(\sigma)`$, after which the distance is $`U_0|s-k|+O(\sigma^2)`$ by Taylor's theorem. For these $`s`$ the phase difference at time $`t_i`$ from the center of the forbidden test is

```math
                       (k-r)/P+O(\sigma)\pmod{1}.
```

If the residue matches, the distance is $`O(\sigma)`$, less than $`\sqrt\sigma`$. Otherwise the distance is at least $`c/P-C\sigma>\sqrt\sigma`$ for all sufficiently large $`M`$. The conclusions persist with an extra additive ambiguity $`\sigma^4`$ in each squared-distance test, increasing $`C_2`$ if necessary. Smaller instances may be solved directly or padded by variables forced to fixed values.

Thus if the count is $`N`$, the avoidance probability $`P_{\rm avoid}`$ satisfies

```math
             \left|P_{\rm avoid}-2\sigma N/M\right|
                         \le 2 C_2\sigma^2 .                     \tag{CJ6}
```

This follows by sandwiching the allowed set between the two unions of intervals about the allowed integers for **every** setting of the independent errors. Multiplying by $`M/(2\sigma)`$ gives an error at most $`C_2 M\sigma`$, eventually less than $`1/8`$. Requesting the probability of the union to error smaller than $`\sigma/(8M)`$ and rounding the rescaled complement recovers the exact integer count. This proves the result for observation lists. It also shows that existence of an initial state in the box avoiding all the tests encodes satisfiability, with nonempty open intervals in yes instances.

## One autonomous observation

Use the horizontal center of mass $`c(q)`$ as a clock. On the entire box it starts at $`O(\rho^{20})`$ and its speed is $`1+O((1+M)\rho^{3/2+\alpha})`$ by (CJ4). It crosses each $`t_i`$ once. Even with this small speed error the change of $`X`$ near the listed readings is at most $`C(1+M)\rho^\alpha`$ because its derivative in physical time is at most $`C\rho^{-3/2}`$ there. The scaled velocity bound follows from (CA4) and (CJ3). Thus the same margins hold at $`c=t_i`$.

For completeness form one polynomial, with $`\ell_i`$ the Lagrange polynomials for the distinct rational times, $`D(c)=\prod_i(c-t_i)`$ and $`A`$ a positive rational:

```math
                  Q(q)=A D(c)^2+\sum_i \ell_i(c)^2 B_i(X).        \tag{CJ7}
```

Here $`X`$ and $`c`$ are linear in the positions. Choose a dyadic $`\eta\le\rho^4`$ smaller than a quarter of the least time separation. On $`|c|\le4`$ and $`|X|\le\rho^{-2}`$, require the absolute change of the sum in (CJ7) when varying $`c`$ by at most $`\eta`$ with $`X`$ fixed to be at most $`\sigma^5`$. An ordinary absolute coefficient bound on the derivative gives such an $`\eta`$ of polynomial bit length. The size bound on $`X`$ holds since the pre-section physical positions are bounded and the subsequent normalized inner separation stays bounded. Use $`A`$ so large that $`A\eta^{2m}`$ exceeds one plus an absolute bound for the sum on that box, with $`m`$ the number of observations. Again polynomially many bits suffice. Outside the time neighborhoods $`Q>0`$. In a neighborhood of $`t_i`$, $`Q\le0`$ implies $`B_i(X)\le\sigma^5`$. Changing from that time to the intended reading alters $`B_i`$ by less than $`\sigma^5`$ with the above scale choices. Conversely at $`c=t_i`$ the polynomial equals $`B_i(X)`$. Thus the same sandwich and (CJ6) hold for visiting $`Q<0`$, and for $`Q\le0`$. The polynomial is positive initially, so visiting $`Q\le0`$ is equivalent to visiting $`Q=0`$. Expansion in a fixed number of positions has polynomial cost. This proves Theorem CJ. $`\square`$

The single-time calculation in CH, the bounded-expansion visit in CI and the counting reduction have different hypotheses. The high expansion in this example follows from the receding outer body with speed of order $`\rho^{-1/2}`$ and comparable displacement by time 2. The center motion used for the autonomous version carries no internal force. The list version needs no center clock. The use of a shrinking uncertainty interval and a correspondingly precise probability is essential to the stated reduction.
