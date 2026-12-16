# Encoding a sequence in one orbit

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The velocities here are specified by programs that produce digits. They need not be rational numbers.

<details>
<summary>Definitions and results used below</summary>

* [P · Returns near collision with unequal masses](unequal_returns.md)
* [AJ · Sampling one bounded orbit at fixed times](fixed_orbit.md)
* [AR · Rotation at zero angular momentum](geometric_phase.md)

</details>

Sampling an ordinary position component at a prescribed time can be much harder than obtaining the initial data to high precision. We give a sharp characterization when a motion can come arbitrarily close to total collision. We keep all masses positive and the entire future free of collisions.

Use deterministic bit computation. A real has a polynomial-time name if an approximation within $`2^{-p}`$ can be produced in time polynomial in $`p+1`$. The time input of the prediction problem is an integer. We can even charge its **value**, rather than just its bit length.

**Proposed theorem AS.** There are fixed, positive, pairwise unequal rational masses, a fixed rational scalene triangle in the plane, $`G=1`$, a fixed polynomial-time computable negative energy, and a rational $`g>0`$ with the following property. For **each computable binary sequence** $`(b_k)_{k\ge0}`$ one can choose a single polynomial-time computable initial velocity at that placement with zero center velocity and zero angular momentum. Its Newtonian motion is bounded and collision-free for all positive time. In one fixed Cartesian frame

```math
  \begin{array}{ll}
  (q_2-q_1)_x(4k+3)>g & \text{if } b_k=1,\\ (q_2-q_1)_x(4k+3)<-g & \text{if } b_k=0.
  \end{array}                                                   \tag{AS1}
```

The upper bound on size is uniform. Each pair distance divided by the mass radius is bounded below by a uniform positive constant. The infimum of the radius itself is zero. Conversely, for computable initial data every such separated sampled record of a complete collision-free motion is computable.

In particular, given **any** total computable time budget as a function of $`k`$, there exists one fixed orbit of this kind for which no algorithm answers all the readings within that budget. One can also choose one orbit whose record lies outside every primitive recursive time bound. The construction can use a common polynomial bound on the cost of producing the initial digits across the family, with the sequence program as finite data. Already at $`t=3`$, there is no total computable work bound in the length of a supplied program for these initial digits, even under the promise of complete collision-free motion with the margins in (AS1).

These are existence and encoding results. The velocity is a real with an efficient finite **description**. Its digits encode the answers farther out when the sequence is harder to compute. The assertion gives neither rational velocities nor a machine that runs arbitrary programs from finitely specified rational states. Each individual separated record still has a terminating algorithm. The distinction between a bound for one particular orbit and one bound for the entire class is essential.

The dynamical ingredients are the transverse returns of Theorem P and the physical rotation of Theorem AR. The algorithmic ingredient is a precision estimate for finding another transverse return. We give details to distinguish a polynomial-time name from an arbitrary real oracle, as used, for instance, in the formulation by [Vasiliev and Pavlov](https://arxiv.org/abs/1704.08762). The restriction on simultaneous close approaches in Theorem AJ changes the conclusion there.

## A reference period and the two readings

Choose rational masses in the open split regime of Theorems P and AR, fixing the Euler ordering. Take

```math
       H=(\pi U_*/(2\sqrt2))^{2/3},\qquad h=-H .
```

The Euler excursion now has period 2 in physical time. Its ordering and $`U_*`$ are algebraic at the chosen masses. In particular the simple root specifying the ordering can be isolated by a rational bracket and approximated by bisection. The constant $`\pi`$ is polynomial-time computable, for example by a fixed arctangent identity with geometrically decreasing series. Take a small rational scalene perturbation of a sufficiently small equilateral placement as in Theorem P. The first transverse, binary-free collapse has time $`0<T_0<1/40`$. Use two analytic velocity coordinates on a fixed small disk at this placement with the energy and zero spin imposed exactly. All subsequent choices will stay on this disk.

Write $`a_0`$ for its prospective Euler direction, a unit complex number in the sense of Theorem AR. Label the two possible rotations by $`\exp(\pm i\phi)`$ with $`0<\phi<\pi/8`$, relabeling the orientations if necessary. Choose the initial placement rotated so the two directions $`a_0\exp(\pm i\phi)`$ have first Cartesian components of opposite signs separated from zero. Rational planar rotations are dense and preserve rationality of the placement. On an Euler excursion of age in $`[.9,1.1]`$, the labeled base length is bounded below by a fixed positive constant. Choose the sign labels and a rational $`g>0`$ so the two predicted horizontal components exceed $`3g`$ in magnitude with the demanded signs. Take a small angular tolerance $`\epsilon>0`$ preserving the gap $`2g`$ and with $`\epsilon<1/40`$.

Consider a transverse collapse with $`j`$ additional excursions. Put $`\epsilon_j=\epsilon(1-2^{-j})`$. Its required clock and prospective direction for the next excursion have respective errors strictly below $`\epsilon_j`$ about

```math
                 T_0+2j,\qquad
                 a_0\exp\Big(i\phi\sum_{d=1}^j s_d\Big),          \tag{AS2}
```

where $`s_d=\pm1`$ is the chosen terminal orientation after excursion $`d`$. For $`j=0`$ use the reference values exactly. The first added excursion serves to set the direction. For each $`k\ge0`$ choose $`s_{2k+1}=+1`$ for a one and $`-1`$ for a zero, and $`s_{2k+2}=-s_{2k+1}`$. Thus excursion $`2k+2`$ reads the bit and resets the prospective direction. Its age at $`4k+3`$ in the limiting extension is within $`1/20`$ of 1. By (P8) and Theorem AR all the requirements for the next collapse hold strictly for sufficiently long matching passages. In particular the time errors do not accumulate without control.

For use in an effective construction we require the following additional open tests.

* For each $`j\ge1`$ through the current stage, during $`|t-(2j-2)|<1/8`$, at some positive time the radius is below $`2^{-j}`$. In the new excursion this holds since the minimum during the passage tends to zero near the preceding collision time.
* The radius is below a fixed bound and every normalized gap is above a fixed positive bound until the final stable patch and on its remaining tail. Such bounds can be chosen with slack using the compact ordinary shapes on the two connections and their reflections, the Euler excursion, the first collapse, and small rest neighborhoods. The long passages in (P9) stay in those neighborhoods. At any later stage, follow the given prefix to its last stable neighborhood by continuity before using the same bounds. These tests do not prescribe an absolute minimum size.
* All tests concerning the prefix through $`2j-1/2`$ at stage $`j\ge1`$, including (AS1) for all readings so far, must hold on an entire closed velocity box about the new root. The box lies strictly inside the preceding box. It need only follow the root through this finite prefix. Its other points are not required to collapse.

At each extension, tests on the new root concerning its final tail refer to actual entry into a fixed small stable graph with the indicated orientation. This prevents ambiguity in what is to be extended. A box satisfying the prefix tests exists by ordinary continuous dependence. In making these tests one may use rational subintervals strictly inside the allowed time windows. No test needs to locate an exact minimum.

## How much work is needed to specify a child?

We record a quantitative lemma, including how to verify its witnesses. A parent consists of the current velocity box and a transverse zero in its interior, certified by the local inverse test below, with its prefix and tail conditions. Initially use such a certificate for the reference crossing. For a fixed parent, prescribe either allowed next sign and the next strict conditions above.

**Extension lemma.** For all sufficiently large integers $`L`$ there is a certified child with its **whole box** within $`2^{-L}`$ of the exact parent zero in velocity coordinates. For each fixed parent and sign, one finite algorithm can produce these certificates in at most $`C_{\rm par}(1+L)^d`$ bit operations. The exponent $`d`$ can be taken independent of the parent. Finite constants and the algorithm's rational brackets may depend on the parent. The certificates can be verified by one algorithm, and from an accepted certificate of length and unary work parameters totaling $`D`$ its exact zero can be computed to $`p`$ bits in time polynomial in $`D+p+1`$, independently of its depth.

We prove the lemma in four steps. The distinction between a producer and a verifier removes a uniformity issue with limiting transverse intersections.

### 1. Local maps and long mixed passages

All local maps needed in the ordinary parts of this construction have polynomial bit cost to $`p`$ places on fixed smaller compact coordinate boxes, including their first derivatives. For ordinary flow on a fixed compact set this follows by the local analytic series estimate of AA. More explicitly, adjoin reciprocal distances, square roots with their local nonvanishing denominators, and needed trigonometric coordinates or use algebraic sphere charts. The scaled field and its first two variational equations can be evaluated by power series on a fixed small disk with a larger disk of bounded values. Products, reciprocal and square root series use polynomially many coefficient operations through order $`O(p+1)`$. Rounding errors in these finite recursions can be absorbed with polynomially many guard bits. For instance the number of operations and the bit lengths of magnitude and inverse-divisor bounds are polynomial by the geometric Taylor bounds, so multiplying the individual Lipschitz bounds along the recurrence costs at most polynomially many bits. Fixed nonsingular section equations follow by a local rational preconditioner giving a contraction. On a trajectory of length $`J`$ in scaled time inside a fixed ordinary compact domain, composing $`O(J+1)`$ fixed-size steps costs polynomial time in $`p+J+1`$. The derivative and error amplification through these steps are at most $`\exp(C(J+1))`$ by the differential inequalities for the first and second variations.

Here is a discrete version of the mixed solver of (P9) that explains the cost even when $`l`$ grows. Divide a passage of log length $`l\ge1`$ into $`N=O(l+1)`$ equal steps of length $`\Delta`$ lying between two fixed positive small constants. An approximate length within a fixed small error suffices to select $`N`$. Split the exact step as

```math
        x_{i+1}=E_+x_i+f_i(W_i),\qquad
        y_{i+1}=E_-y_i+g_i(W_i),\qquad E_\pm=e^{\Delta A_\pm}.
```

The radial variable is known at each step. The remainders vanish at zero and have arbitrarily small Lipschitz constants times $`\Delta`$ by shrinking the local domain. This follows by variation of constants over one step. The linear exponentials are constant-size matrices and computable from the algebraic rest-point linearization. Iterate

```math
 \begin{split}
  \widetilde x_i &= E_+^{i-N}X-
             \sum_{k=i}^{N-1} E_+^{i-1-k} f_k(W_k),\\ \widetilde y_i &= E_-^i H_l(x_0)+
             \sum_{k=0}^{i-1} E_-^{i-1-k} g_k(W_k).
 \end{split}                                                       \tag{AS3}
```

As in (P9) the large weight on $`x`$ absorbs the derivative of $`H_l`$. The geometric sums times $`\Delta`$ are bounded uniformly, so this is a contraction with a fixed ratio below one. One can extend the nonlinear remainders and the boundary argument by projections to their small coordinate balls for the iteration. This keeps the Lipschitz estimates up to a fixed norm constant and does not alter the actual small solution of (P9). The projections need only be Lipschitz for computing values. Differentiation, when needed, is on the true interior solution.

If $`H_l`$ is polynomial-time evaluable in $`l+p+1`$, the same is true of this solution. Use $`O(p+1)`$ iterates and a geometric error allowance, evaluating the sums with $`O(\log(N+1))`$ extra places plus fixed factors. Extra precision linear in $`l+p+1`$ would also suffice. There is no recursive evaluation of an entire history inside a single step. The arrays of values at one iterate are used for the next.

Local invariant graphs have the same property. Use the identical forward and backward sums on a half-line with the growing endpoint condition replaced by boundedness. At a fixed end of interest truncate at $`N=O(p+1)`$ steps and set the far growing coordinate to zero. The error there is exponentially small in $`N`$ by the weighted contraction with weight $`e^{-c(N-i)\Delta}`$ for influence from the far end. For a regular stable graph one prescribes the near stable coordinate, so the boundary term is fixed. Include the stable or unstable size coordinate as appropriate, using $`\sqrt r`$ for an analytic physical clock near zero. This proof works for a boundary graph with $`r=0`$ as well. Derivatives on smaller domains are computable at polynomial cost, for example by a difference with increment $`2^{-p-C}`$ using a fixed second derivative bound and twice the requested working places up to constants. Alternatively differentiate the contracting system. Tail times and horizontal transports follow by summing the local clock and lift over $`O(p+1)`$ steps, using exponential decay for the rest. For these sums one can extend the truncation by another $`O(p+1)`$ steps to keep the error uniformly small over the summed part.

In particular the constants $`T_0,a_0,\exp(i\phi)`$ in (AS2) have polynomial-time names. For the initial transverse zero use the finite-section transport and stable graph. For the two boundary connections use the local unstable and stable graphs and a finite ordinary transport to a section where they intersect transversely. Small rational brackets and a fixed contraction there isolate the desired intersections. The omitted ends in the lifts have exponentially small length. All these calculations are at the chosen **split** masses, with fixed strictly positive normalized gaps. They require no numerical integration into a binary. The existence proof allows finitely many rational chart choices in the algorithm.

### 2. Producing zeros far along the spiral

Fix the parent and the desired new sign. At the last incoming neighborhood of the parent, the two-dimensional disk transported from the original placement is a graph of the kind used in (P9). This graph on a smaller patch is polynomial-time evaluable in the precision. It requires one fixed finite flow from the **original** velocity disk and one local inverse. Its constants can depend on the given parent. The number of levels of implicit inversion does not depend on the number of previous excursions.

Apply (AS3) first at $`R`$, using a free exit coordinate and the log length $`l_R`$. Transport across the fixed ordinary piece to the entry at $`A`$. To obtain the boundary graph $`H_l`$ used there, invert the change to log length $`l`$ and entry unstable coordinate $`x`$. Specifically $`l-l_R`$ is a smooth bounded correction from integrating $`v`$ over a finite connecting piece, plus a constant. The other coordinate has nonzero limiting derivative in the free exit coordinate. In bounded translated boxes this change converges in $`C^1`$ to an invertible map as explained after (P9). A small rational preconditioner box for the limiting inverse works uniformly for all sufficiently long passages, and on a smaller range of the new variables. Rational approximations to the fixed limiting offsets suffice to choose these boxes. The scaled small radius is evaluated by exponentiation of the negative log length, so loss of $`O(l)`$ digits is harmless. This proves the required polynomial cost for $`H_l`$. At $`B`$ in reversed time the other entry graph comes directly from the terminal stable patch by fixed transport and a nonsingular inverse, analytic even at boundary radius zero.

Now apply (AS3) at $`A`$ and the reversed $`B`$, then the two finite transports to the middle section. Solve the two longitudinal equations by one more fixed preconditioner on a small rational box, using the $`C^1`$ convergence and invertible limiting derivative proved in Theorem P. Finally put

```math
                 l=2\pi j_*/\nu+\xi,\qquad
                 m=2\pi j_*/\nu+\chi
```

for a positive integer $`j_*`$. Multiply the two remaining residuals by $`\exp(2\pi j_*/(4\nu))`$. On a fixed small box of the offsets $`(\xi,\chi)`$ these equations converge in $`C^1`$ to the transverse leading equations following (P13). Take a rational box and rational inverse approximation at one of their simple zeros. The iteration subtracting that preconditioned residual is strictly contracting and maps the box into itself, uniformly for large $`j_*`$. Only fixed coarse approximations to the limiting offsets and derivative are needed. All actual residuals are evaluated by finite passages. The exponential compensation costs $`O(j_*+1)`$ additional places.

These finitely many nested contractions give a polynomial-time producer of the exact child to $`p`$ places, with cost polynomial in $`j_*+p+1`$. To spell out the uniform exponent, each contraction has a fixed ratio less than one for a fixed parent, so computing its output costs a linear number of calls in the working precision times a parent-dependent constant. The discrete arrays have length $`O(j_*+p+1)`$ and the sums use at most a quadratic number of terms. A call of an inner solver at requested precision polynomial in $`j_*+p+1`$ costs its own fixed polynomial in that quantity. There are only the two local graph calculations, the incoming mixed passage, one change of parameters, the two Euler passages, the longitudinal and the rescaled normal solves, and finitely many fixed-dimensional transports and inversions. One can compute all intervening ordinary data by the same Taylor algorithm on the original flow. Thus the nesting depth and polynomial degrees are bounded independently of the parent. No computable rate in the $`C^1`$ convergence of the rescaled spiral is required.

The initial velocity distance from the parent is at most $`C e^{-c j_*}`$ for some positive parent-dependent constants. Indeed in the first incoming passage straighten the stable graph as in (P9). Then the expanding component satisfies a homogeneous equation with small perturbation of $`A_+`$ and is exponentially small at entry by backward propagation. The entry graph and the inverse finite transport have bounded derivatives there. All log lengths are $`O(j_*+1)`$, including $`l_R=l+O(1)`$. The total McGehee time to a fixed local stable patch of the new endpoint is $`O(j_*+1)`$, since $`|v|`$ is bounded away from zero on the log passages and the other pieces have bounded scaled durations for this parent.

### 3. Conditioning in the original velocity coordinates

The return in Theorem P is transverse. We also need a bound on how poorly conditioned it can be. Use the scaled time $`\tau`$ to a point in the interior of the new local stable patch, a bounded scaled time beyond entry on the last connection. At that point test the two unstable coordinates minus the stable graph in the reduced fixed-energy manifold. Denote the resulting function of the original two velocity coordinates by $`F`$. The evaluation time in $`\tau`$ is held fixed in this test. It can be chosen dyadic in an interval of length bounded below independently of $`j_*`$, by taking the terminal section on a fixed ordinary part sufficiently close to $`R_{s'}`$ and then using a short interval of flow. The radius there may be exponentially small.

We claim at the new zero

```math
                   \|(DF)^{-1}\|\le C e^{Cj_*}.                  \tag{AS4}
```

For this estimate use smooth shape coordinates together with the nonnegative variable $`\rho=\sqrt r`$. In the reduced energy manifold the velocity constraint is regular along all the compact parts in question. Near the rest points $`v`$ is nonzero. Elsewhere on the boundary at least one of $`v,w`$ is nonzero, and at the ordinary middle turning point the energy relation has nonzero radial derivative. The vector field in $`\tau`$ extends analytically in $`\rho`$. Derivatives of finite-time flow and of its inverse are bounded by $`C e^{Cj_*}`$ along the compact passages. These estimates can be obtained in a fixed ambient coordinate system with the energy and shape constraints preserved. The effect of passing to transverse sections with uniformly nonzero crossing speed is bounded at the projection step.

At the Euler maximum section let $`D_+`$ and $`D_-`$ be the two tangent planes in that four-dimensional section, transported from the starting disk and from the final stable manifold. The matrix whose four columns are the two pairs of parameter derivatives, with the second pair negated, has norm and inverse norm at most $`C e^{Cj_*}`$. In fact the longitudinal block used for elimination has bounded inverse, the first derivatives of the two section maps in their parameters are bounded by (P9)–(P11), and the two-dimensional Schur complement becomes uniformly invertible after the exponential compensation of step 2. It follows that

```math
            \mathop{\mathrm{dist}}\nolimits(u,D_-)\ \ge\ c e^{-Cj_*}|u|
                   \qquad (u\in D_+).
```

To see this, represent $`u`$ in the first pair of columns and subtract any combination of the second pair. The inverse bound controls the coefficients, and the forward norm controls $`|u|`$ by the first two coefficients.

A unit variation in the original velocity disk maps to a vector of norm at least $`c e^{-Cj_*}`$ on the section. Indeed its initial distance from the flow direction is bounded below because the parent disk is transverse to the stable manifold containing that direction. The flow carries the flow direction into itself along the orbit. Apply the inverse derivative bound before subtracting any multiple of this direction to project to the section. On the other side, distance at the middle section from the full stable tangent is comparable to distance from $`D_-`$ in the section, by transversality of the flow to that section. The flow to the terminal patch decreases such distance by at most another exponential factor by the inverse estimate. There the defining residual has differential bounded below in the quotient by the stable tangent, uniformly in a small patch. A change in time of evaluation adds only a vector in that tangent. Multiplying these estimates proves (AS4).

### 4. Verifying a certificate

In unreduced, centered mass coordinates write $`X=rY`$, $`Z=\sqrt r\,\dot X`$, $`\rho=\sqrt r`$ and $`v=Y\cdot Z`$. The scaled ordinary equations for the verifier are

```math
 \begin{gathered}
  Y'=Z-vY,\qquad Z'=vZ/2+\nabla V(Y),\qquad
  \rho'=\rho v/2,\qquad t'=\rho^3,\qquad |Y|=1 .
 \end{gathered} \tag{AS5}
```

Here $`V`$ is the inverse-distance potential in the ambient coordinates. The shape gap bound and size bound give a compact domain, including a margin for validated steps. Energy bounds $`|Z|`$ there. The extended domain can include $`\rho=0`$, and positive initial $`\rho`$ remains positive on every finite $`\tau`$ interval. This avoids any division by a small physical radius in the verifier.

A certificate contains a rational box of radius $`b`$ about a dyadic center $`u`$, a rational inverse approximation $`J`$, the dyadic terminal $`\tau`$, a choice of terminal patch, and precision and scaled length budgets written in unary. Use the maximum norm. With $`M`$ an upper bound for $`\|D^2 F\|`$ across the box, require

```math
      \|JF(u)\| < b/4,\qquad
      \|\mathrm{Id}-JDF(u)\|+\|J\|Mb<1/2 .                      \tag{AS6}
```

The whole box must reach the patch's coordinate neighborhood with the indicated incoming sign. This is a unique interior transverse zero by contraction. The verifier evaluates (AS5), its derivative, and the local analytic graph by the algorithms of step 1. For the finite segment it can use a fixed exponential derivative and second derivative bound on the enlarged compact domain, by differentiating (AS5) and using Gronwall. Check the center with small analytic steps and enlarge by the resulting bounds for the box, requiring positive distance from the domain boundary. This also proves existence throughout by continuation. Bounds for the patch derivatives through order two are fixed constants on a smaller patch. Thus a bound $`M=C\exp(C(1+\tau))`$ suffices, replacing it by a dyadic upper bound if desired.

Check the physical time and prospective direction at the zero by combining the terminal neighborhood with the tail functions in step 1. The center's terminal state may be off the stable graph. Use its stable coordinates and the graph to evaluate the tail, allowing for the full box uncertainty. Verify the strict tolerances (AS2), the small-size witnesses, the prefix tests, and containment in the parent box and within $`2^{-L}`$ of its exact zero. The last center distance is certified by evaluating the parent zero from its own (AS6), without any recursion to earlier certificates. Each timed sample can be enclosed between two certified scaled times bracketing the physical time, checking the sign throughout that short interval. Dyadic scaled-time witnesses for these tests can be included. Only a fixed lower margin in size is needed in the small brackets at the **new reading**, since this lies in the middle of the Euler excursion. Earlier brackets can also be taken with slack by ordinary continuity. The checks of size and normalized gap on long intervals can use the center trajectory on a sufficiently small fixed mesh with interval bounds between consecutive points. On the local stable graph the remaining uniform bounds are built into the patch choice.

For a fixed parent, all witnesses needed for these open requirements away from the zero test can be chosen with fixed slack for sufficiently large $`j_*`$, except for the demanded distance $`2^{-L}`$ and the small velocity box itself. This follows by convergence to the connections, compact pieces and stable tails, and the prescribed strict errors. Small-size witnesses on the new passage can be placed where the orbit passes well below the prescribed size. The limiting time for that passage is the preceding collapse time. The old strict prefix tests persist. Take $`j_*=L^2`$ for sufficiently large $`L`$. By the exponential approach this leaves room in the distance test. By (AS4) and the derivative estimates, a radius of order $`2^{-C_{\rm par}(1+j_*)}`$ with a sufficiently large constant, followed by a still finer approximation of the exact child and of its inverse derivative, suffices for (AS6). Indeed $`b\|J\|M`$ can be made arbitrarily small, and the residual at the approximate center is bounded by its error times the first derivative bound. All these precisions and the scaled time are $`O_{\rm par}(1+L^2)`$. They can be chosen with extra slack for rounding.

Thus the producer can also supply the verification data at polynomial cost. It can follow the computed child by (AS5) for $`O_{\rm par}(1+j_*)`$ scaled time, finding the finitely many regular brackets by fixed small steps and refinement. For the endpoint one may equally sum the passage times from (AS3) and round inside the terminal interval. All constants particular to a parent can be included as rational choices in its finite producer. At verification the proposed bounds are checked, not trusted. Use the given unary caps to reject any verification needing more precision or more mesh steps. An accepted (AS6) yields $`p`$ places of the exact zero in polynomial work in $`D+p+1`$ by $`O(D+p+1)`$ contraction iterates with sufficient absolute precision to absorb the size of $`J`$, the finite integration length and rounding. The image margins in (AS6) allow rounded iterates. These calculations have a common polynomial exponent because the verifier starts at the original placement and makes just one stable graph test. This proves the extension lemma. $`\square`$

## Computing the limiting velocity efficiently

We now eliminate dependence on knowing how far out to go for each parent. Fix an integer $`d_1>d+2`$ large enough also for the polynomial cost of a proposed verification in the preceding construction. Enumerate all finite producer programs. Work in stages with an attempt parameter $`L`$ running through increasing powers of two, **never decreasing or reusing it**. Keep the last accepted certificate. For the initial reference zero a finite inverse certificate is fixed once and for all.

At an attempt, simulate the decider for the required bit for at most $`L`$ steps, insisting also that its finite description length is at most $`L`$. If unfinished, keep the current parent. Otherwise the desired sign is available. Simulate the first $`L`$ producer programs with that parent, sign, stage and $`L`$ as inputs for at most $`L^{d_1}`$ steps each. Verify the proposed outputs with a polynomial cap, for instance also $`L^{d_1}`$ steps per verification with $`d_1`$ enlarged if needed. The producer simulations use a fixed universal machine with polynomial overhead or count simulated steps. Select the first accepted certificate in a deterministic order and increment the stage. If none is accepted keep the parent. In either case double $`L`$.

For every fixed parent eventually a successful attempt occurs when the bit computation terminates. Indeed one of the finite programs is the producer of the extension lemma, the parent stays fixed until success, and the exponent slack eventually absorbs all parent-dependent constants. This argument requires no way to compute an index for the good producer. A spurious output cannot enter the construction without satisfying the verifier. Each accepted zero is again transverse, with all hypotheses for another extension. The sign choices are permitted at either terminal orientation. The original disk remains transverse to the stable manifold at that zero by (AS6).

The nested boxes shrink to a single velocity parameter. For an error $`2^{-p}`$, perform just the attempts through $`L\le p+C`$, with a fixed guard $`C`$, and evaluate the last accepted zero a few extra places. Every later successful box, beginning with the first one after the cutoff, is inside a box lying within $`2^{-L}`$ of that last exact zero for some $`L>p+C`$. This also works if there are no more successes. The fixed analytic conversion to physical velocity costs only a constant additional precision margin. The simulations and verifications up to the cutoff have total polynomial cost in $`p+1`$, and the last certificate has polynomial length with unary resource bounds. Its zero is obtained within the same type of cost by the lemma. A delayed bit can affect the digits only beyond the cost of obtaining it. The description length test can simply read at most $`L+1`$ symbols. Consequently there is a polynomial bound even with the decider as an additional finite input. This algorithm always produces a polynomial-time name, including if the bit program is partial and the construction stops at a finite-stage transverse collapse.

For a total decider every stage is reached. Any finite time is covered by the safe prefix of a closed box containing the limit, proving the ordinary collision-free motion, all samples, uniform bounds and arbitrarily small sizes. Conversely, for computable data on such a motion, ordinary integration over each finite interval terminates by compactness and positive minimum gap on that interval. Refinement decides each strict sample. This proves the characterization.

## Consequences for bounds

For any total computable budget $`B(k)`$, enumerate binary-output machines so each recurs infinitely often. At index $`k`$ run the indicated machine on $`k`$ for $`B(k)`$ steps and reverse its bit if it returns one, assigning zero on failure to give a bit. This is a computable record. No algorithm within that bound can compute it for all sufficiently large $`k`$. Use a larger computable bound such as $`(k+1)(1+B(k))`$ if arbitrary constant factors are to be covered. To defeat all primitive recursive time bounds by one record, enumerate pairs of machines and primitive recursive descriptions of budgets with repetitions. Evaluation of each such description terminates. The same diagonal argument applies.

For the fixed-time statement, take any program $`e`$ and use as the bit decider a program that first runs $`e`$ on its own code, repeating the resulting bit forever if obtained. The polynomial-time initial name above is uniform in $`e`$. If the self-computation returns a bit the motion has all the promises of the theorem and the reading at time 3 gives that bit. Suppose a predictor on these names with the stated promises had a total computable work bound in the description length. Simulate it only up to the bound, using a default answer if needed. This gives a total computable bit function of $`e`$ agreeing with every terminating binary self-computation. The program that takes an input code and complements that function on the code contradicts this on its own code. This proves the fixed-time obstruction. The nonhalting cases in the argument can undergo an early triple collision and are outside the promise. The predictor is free of any correctness obligation there.

Each of these consequences uses one physical component at fixed positive resolution. In particular the extra cost cannot be attributed to extracting an exact event time, or testing equality at a collision. The examples leave open the corresponding question for inputs consisting only of finite rational numbers. $`\square`$
