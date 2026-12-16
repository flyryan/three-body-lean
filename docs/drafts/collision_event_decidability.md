# Distinguishing contact from a near miss

[Subject index](README.md#background-for-the-size-calculations) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The references to Theorems B1 and A2 use notes from the original project that are outside this repository. For the continuation rule used in Lean, see [motion through a binary collision](../Spatial.md#what-counts-as-continuing-the-motion).

An isolated planar binary encounter reduces exact collision detection to one scalar equality. The scalar is an analytic coordinate transverse to the collision hypersurface, and validated integration can approximate it to arbitrary precision. For initial data supplied through increasingly accurate rational enclosures, deciding whether that coordinate is exactly zero has the same computational difficulty as deciding whether an arbitrary computable real is zero. A certified trajectory can still pass through the encounter without making this decision.

Use the center-of-mass Jacobi variables and notation of the binary regularization (`binary_regularization.md`). In the chart for pair `(1,2)`, write

```math
 x=Q(u),\qquad \rho=|x|=|u|^2,\qquad
 K=\frac{|w|^2}{8\mu}-\kappa+\rho A=0,\qquad
 u'=\frac{w}{4\mu},\qquad t'=\rho.
```

Here primes denote Levi-Civita time, and $`A=|P|^2/(2\nu)-c_1/|D_1|-c_2/|D_2|-E`$, where $`D_1=y+\beta x`$, $`D_2=y-\alpha x`$. The center-of-mass angular momentum is
$`J=(u_1w_2-u_2w_1)/2+y_1P_2-y_2P_1`$. The selected chart requires positive exterior distances $`|D_1|,|D_2|`$.

## 1. The collision hypersurface and a certified miss coordinate

**Theorem C1.** Near an incoming state sufficiently close to any isolated binary collision, the states whose nearby regularized continuation collides form a real-analytic hypersurface. This holds with the reduced energy fixed and also with both reduced energy and center-of-mass angular momentum fixed. On the fixed-energy and fixed-angular-momentum set, the hypersurface has dimension five in the six-dimensional translation-reduced initial-state manifold near this encounter.

**Proof.** At the collision $`u=0`$, the constraint gives $`|w|^2=8\mu\kappa>0`$. Choose a coordinate with nonzero velocity, denoted $`u_1`$ below, and choose the local sheet so that $`u_1'>0`$. When the second component has the nonzero velocity, interchange the component roles in the section argument. A sufficiently short time bracket of the reference orbit has positive exterior separation, a uniform bound $`u_1'\ge m>0`$, and strictly opposite endpoint signs of $`u_1`$. Continuous dependence preserves these strict conditions in an open neighborhood of the incoming state. Each trajectory thereby has a unique section time $`\tau_*(z)`$ with $`u_1(\tau_*(z);z)=0`$, where $`z`$ denotes the incoming state. The analytic implicit function theorem makes $`\tau_*`$ analytic in $`z`$. Define

```math
 a(z)=u_2(\tau_*(z);z).
```

The segment has a collision exactly when $`a(z)=0`$. The other two pairs are excluded by the exterior separation.

On the section $`u_1=0`$, at the reference encounter the derivative of $`K`$ with respect to $`w_1`$ equals $`w_1/(4\mu)\ne0`$. Thus the equation $`K=0`$ can be solved locally for $`w_1`$, leaving $`u_2`$ free. With $`J`$ fixed, also solve for one component of $`P`$ whose coefficient in $`y_1P_2-y_2P_1`$ is nonzero. At collision, $`\partial K/\partial P_i=0`$ and $`\partial J/\partial w_1=0`$, so the two-by-two Jacobian in these solved variables is invertible. It remains invertible nearby. The map from section state and elapsed flight time to incoming state is a local analytic diffeomorphism by transversality and flow uniqueness. The coordinate $`u_2`$ on the section therefore pulls back to a submersion $`a`$ on the incoming states. The physical square-root chart at the incoming noncollision state is a local analytic diffeomorphism, so the same zero set is a hypersurface in physical coordinates. If the energy varies, carry $`E`$ as a constant state coordinate and use the relation $`K=0`$. Off collision, this relation is equivalent to $`E=H`$. The same section proof applies in this extended chart.

The collision property is invariant under the sheet involution. The sign of $`a`$ refers to the chosen local coordinate convention.

**Validated evaluation.** Suppose the mass, gravity, initial state and clock data are computable and the bracket has certified exterior separation, opposite endpoint signs and $`u_1'\ge m>0`$ throughout. The polynomial interval method in the forward theorem applies to this compact regularized arc, with only the exterior distance tests. For any requested time width, search for two rational trial times inside the bracket, closer than that width, at which the validated enclosures strictly prove opposite signs of $`u_1`$. The actual root is interior and unique, so candidates exist and can be verified at sufficiently high precision. Give each candidate a finite trial budget so a candidate endpoint that equals the root cannot stall the search. Alternatively, a certified interval $`I_1`$ for $`u_1(\widehat\tau)`$ gives

```math
 |\widehat\tau-\tau_*|\le \frac{\sup_{v\in I_1}|v|}{m}.
```

An enclosure $`I_2`$ for $`u_2(\widehat\tau)`$, enlarged on both sides by $`(L/m)\sup_{v\in I_1}|v|`$, encloses $`a`$ whenever $`|u_2'|\le L`$ throughout the bracket. Evaluation of the regularized clock gives approximations to $`t(\tau_*)`$, the physical time of the section crossing. If the interval for $`a`$ excludes zero, this certifies a miss. Exact equality can be supplied by additional information, such as a seeded collision as in the planar implementation.

**Closest distance.** Over the entire certified bracket,

```math
 \frac{a^2}{1+(L/m)^2}\ \le\ \min_\tau |q_2(\tau)-q_1(\tau)|\ \le\ a^2.
```

The upper bound is the section value. For every $`\tau`$ in the bracket,

```math
 |a|\le |u_2(\tau)|+L|\tau-\tau_*|
     \le |u_2(\tau)|+(L/m)|u_1(\tau)|
     \le \sqrt{1+(L/m)^2}\,|u(\tau)|.
```

In a sufficiently short bracket around the reference collision, the exact minimum is $`a^2\Gamma`$, where $`\Gamma`$ is positive and real analytic in the section coordinates. To see this, reset $`\tau=0`$ at the section, and put $`g=u\cdot u'`$. At collision, $`\partial_\tau g=|u'|^2>0`$. Shrink the neighborhood so that $`g`$ increases through zero on the bracket. Its unique root $`\tau_{\min}`$ is analytic and gives the minimum of $`|u|^2`$. On $`a=0`$, $`u(\tau_{\min})`$ vanishes, so each of its components is analytically divisible by $`a`$. At a colliding section state, with $`v=u'(0)`$ and $`e_2=(0,1)`$, the quotient vector equals

```math
 e_2 - \frac{v_2}{|v|^2}v.
```

Indeed, $`u(0)=(0,a)`$ implies $`\partial_a g(0)=v_2`$ there, and implicit differentiation gives $`\partial_a\tau_{\min}=-v_2/|v|^2`$. The squared norm of the quotient vector is $`v_1^2/|v|^2>0`$ on the collision hypersurface, so its analytic extension $`\Gamma`$ is positive nearby. The physical closest-approach time is also analytic as the regularized clock evaluated at $`\tau_{\min}`$.

## 2. The exact decision problem for computable physical data

A computable input coordinate is supplied by a procedure that, given $`n`$, returns a rational approximation with error at most $`2^{-n}`$. A semidecision procedure for a predicate accepts after finitely many steps on every input satisfying it and never accepts on other inputs. The limited principle of omniscience $`\mathrm{LPO}`$ asks whether an input sequence of zeros and ones is identically zero. It is equivalent, with one oracle call and computable transformations, to testing equality of a computable real to zero. One direction uses the nonnegative real $`\sum_{n\ge0}b_n2^{-n-2}`$. The other produces a one if some certified approximation excludes zero. See [Brattka and Gherardi, *Weihrauch Degrees, Omniscience Principles and Weak Computability*](https://arxiv.org/abs/0905.4679).

**Theorem C2.** On initially collision-free planar Newtonian data and a positive rational horizon $`T`$, the decision problem “does the first collision occur by and including $`T`$?” is equivalent to $`\mathrm{LPO}`$. Collision-free evolution on $`[0,T]`$ is semidecidable, and the existence of a collision in that interval is not semidecidable. For each fixed choice of positive computable masses and gravity and each fixed computable $`E,J`$, the lower bound already holds for a single positive rational horizon and a family of incoming states on those fixed levels. Its only possible event is one isolated binary collision strictly inside the horizon.

**Upper bound.** The complete collision-free finite-certificate search accepts exactly when the classical solution is collision-free on $`[0,T]`$. A finite maximal classical endpoint is a binary or triple collision, as proved in Section 3 below. Form an output stream by simulating successive steps of the certificate search, supplying zeros until it accepts and ones thereafter. One $`\mathrm{LPO}`$ call resolves whether it ever accepts. In a bracket as in Theorem C1, the same upper bound follows directly by computing $`a`$ and testing whether it is zero.

**Lower bound with fixed $`E,J`$.** Fix $`R>0`$ rational. On the section prepare the following exact physical-constraint states, using $`a`$ as the free scalar and $`r`$ as a scalar momentum component:

```math
 u=(0,a),\qquad w=(r,0),\qquad y=(R,0),\qquad
 P=\left(0,\frac{J+ar/2}{R}\right).
```

Then $`x=(-a^2,0)`$, and for small $`|a|`$, the exterior distances are $`R-\beta a^2`$ and $`R+\alpha a^2`$. The angular momentum has the prescribed value by construction. The condition $`K=0`$ is the quadratic $`A_2 r^2+A_1r+A_0=0`$, where

```math
\begin{aligned}
 A_2&=\frac{1}{8\mu}+\frac{a^4}{8\nu R^2},&
 A_1&=\frac{a^3 J}{2\nu R^2},\\ A_0&=-\kappa+a^2\left(\frac{J^2}{2\nu R^2}-\frac{c_1}{R-\beta a^2}
                         -\frac{c_2}{R+\alpha a^2}-E\right).
\end{aligned}
```

For $`|a|`$ small, $`A_2>0>A_0`$. Take

```math
 r(a)=\frac{\sqrt{A_1^2-4A_2A_0}-A_1}{2A_2}>0.
```

This defines an analytic, computable family with $`r(0)=\sqrt{8\mu\kappa}`$. The regularized flow from these section states exists on $`[-h,h]`$ for sufficiently small rational $`h>0`$ and sufficiently small $`|a|`$. Uniform exterior separation and $`u_1'>0`$ hold by continuity. Thus $`u_1(\tau)=0`$ exactly at $`\tau=0`$, and there is a collision on the whole arc precisely when $`a=0`$.

Take the physical projection at $`\tau=-h`$ as initial data and reset the physical clock to zero at that endpoint. The projection includes finite physical velocities because $`u_1(-h)<0`$ and both exterior distances are positive. For $`a=0`$, the clock value at $`\tau=0`$ is strictly between those at $`-h`$ and $`h`$, since $`t'=|u|^2`$ vanishes at most at one point. Choose a rational $`T`$ strictly between the reference values at $`0`$ and $`h`$. The same inequalities hold on a sufficiently small closed interval $`|a|\le\eta`$ with rational $`\eta>0`$. These choices can be found with validated interval searches using the strict derivative, separation and clock inequalities. At $`a=0`$, short rational steps and arbitrarily accurate enclosures certify all the strict tests. The same tests persist for narrow interval neighborhoods of the section seed. Short-time validated integration and the physical projection now compute the initial positions and velocities uniformly from $`a`$.

For any input stream $`(b_n)_{n\ge0}`$, set $`a=\eta\sum_{n\ge0} b_n2^{-n-2}`$. The resulting ordinary physical initial state has a collision by $`T`$ exactly when the stream is identically zero. Taking $`b_n=1`$ only at the first halting step of an arbitrary program would turn any positive semidecision of collision into a positive semidecision of nonhalting. This proves the impossibility even when the input is presented as code that supplies the rational approximations.

The theorem concerns that representation of real input. It leaves open the decision problem with initial data supplied in an exact algebraic representation or in a restricted symbolic family. In particular, the backward-flow construction gives computable physical initial data, with no claim that those data are algebraic.

## 3. Finite endpoints of classical and regularized motion

Consider initially collision-free data in the center-of-mass rest frame. Ordinary Newtonian motion has a unique maximal classical forward trajectory. Allowing the analytic binary continuations of Theorem B1 defines a unique maximal binary-regularized trajectory, with a continuous physical position and with finite velocities off events. The continuation is unique under this prescribed local regularization because the analytic chart flow is unique, both sheets project to the same positions, and the overlaps in the regularized atlas (`regularized_atlas.md`) represent the same orbit. The maximal trajectory can be formed by taking the union of uniquely compatible extensions. Each physical time in its interior has a local chart with at most one collision, so every compact subinterval of its domain has finitely many events by Theorem A2.

**Theorem C3.** Every finite maximal classical endpoint is a binary or triple collision. Every finite maximal binary-regularized endpoint is a triple collision. In particular, when $`J\ne0`$, the binary-regularized motion exists at every finite physical time.

**Proof.** Let $`t_*`$ be a finite maximal endpoint, and write $`d(t)`$ for the smallest pair distance. First $`d(t)\to0`$ as $`t\uparrow t_*`$. Otherwise there are times approaching $`t_*`$ at which $`d(t)\ge\varepsilon>0`$. At these ordinary states all velocities are uniformly bounded by conservation of energy, since the positive Newtonian potential sum $`U=\sum_{i<j}Gm_im_j/|q_i-q_j|`$ is bounded there. Starting at any such state, a ball of fixed radius in position space maintains all pair distances above $`\varepsilon/2`$. In this ball accelerations and their first derivatives are bounded uniformly, independently of the absolute positions. Restricting velocities to a fixed enlargement of their energy bound gives a uniform local existence time by the bounded-field, Lipschitz ODE theorem. The resulting collision-free solution would extend beyond $`t_*`$ and agree with the original on the overlap. This contradicts maximality for either continuation.

Put $`I=\sum_i m_i|q_i|^2`$ and let $`T_{\rm kin}`$ be the kinetic energy. Off collisions, the Newtonian equations and homogeneity of the potential give

```math
 I''=4T_{\rm kin}-2U=4E+2U,
```

where derivatives in this section are with respect to physical time. At a binary collision, $`I=\mu|x|^2+\nu|y|^2`$, and away from the collision its first derivative in that chart is

```math
 I'=2x\cdot p+2y\cdot P=u\cdot w+2y\cdot P.
```

The latter expression extends continuously through the binary. Since $`I`$ is continuous there, the mean-value theorem on each side confirms differentiability with the same common derivative. On the terminal interval $`U\to+\infty`$ off events by $`d(t)\to0`$, so $`I'`$ increases off events. It increases across the whole terminal interval by continuity and the finiteness of events on every compact prefix. Thus $`I`$ is eventually convex and has a limit in $`[0,+\infty]`$.

If the limit is zero, all centered positions tend to zero and the endpoint is a triple collision. Otherwise the diameter has a positive eventual lower bound $`D`$, using $`I=M^{-1}\sum_{i<j}m_im_j|q_i-q_j|^2`$ for centered configurations. Eventually $`d(t)<D/3`$. At each such time only one pair can have distance below $`D/3`$, since two would force the diameter to be below $`2D/3`$. Its label is constant on the connected terminal interval by continuity and the strict inequality. Both exterior distances are eventually at least $`2D/3`$ by the triangle inequality. Thus the relative third-body momentum $`P`$ has bounded physical-time derivative $`-g_y`$, and $`y`$ has derivative $`P/\nu`$ off events. Both extend continuously through binary events in the terminal chart, and the uniform derivative bound applies over multiple events by summing across the finitely many on each compact prefix. Consequently $`P,y`$ have finite limits, with $`y\ne0`$ at the limit. The selected separation $`|x|\to0`$. This yields an isolated binary endpoint of the maximal classical motion and rules out $`I\to+\infty`$.

For a maximal binary-regularized trajectory, the same positive-limit case permits extension. Use the terminal pair's chart throughout the terminal interval. A continuous square-root lift can be chosen along each ordinary part and extended across every earlier binary in this interval, choosing the sheet to agree with the preceding arc. Each compact prefix has only finitely many such events. The local clocks then assemble to one strictly increasing regularized time, possibly with infinite endpoint. In this chart $`u\to0`$. The quantities $`A`$, $`g_x`$, $`y`$, $`P`$ and the exterior reciprocals are bounded, while the energy shell gives $`|w|^2\to8\mu\kappa`$. The equation for $`w'`$ in (B5) gives $`w'\to0`$. Therefore, in fictitious time,

```math
 \rho''=2|u'|^2+2u\cdot u''\longrightarrow\frac{\kappa}{\mu}>0.
```

If the terminal fictitious time were infinite, a fixed positive lower bound on $`\rho''`$ throughout its tail would contradict $`\rho\to0`$. The finite fictitious endpoint has bounded state and bounded analytic right-hand side, so all state coordinates have finite limits there. The limiting exterior distances are positive. The analytic vector field extends through this limit, and $`|w|^2=8\mu\kappa`$ makes the encounter isolated and the continued physical clock strictly increasing. This extends the binary-regularized trajectory past $`t_*`$, a contradiction. It also excludes accumulation of binary events at any finite physical time with positive limiting diameter.

Finally, suppose $`I\to0`$ and $`J\ne0`$. Cauchy–Schwarz gives $`|J|^2\le 2 I T_{\rm kin}`$ off events, and $`I''=2T_{\rm kin}+2E`$. Hence sufficiently near the endpoint,

```math
 I''\ge \frac{J^2}{I}+2E\ge\frac{J^2}{2I}>0.
```

On that terminal interval $`I'<0`$: otherwise its monotonicity would prevent positive $`I`$ from tending to zero. Multiply the inequality by the negative $`I'`$ and integrate from a time $`t_0<t_*`$ on the terminal interval to $`t<t_*`$. Summing over ordinary pieces is valid because $`I,I'`$ are continuous across the finitely many intervening events. This yields

```math
 \frac{I'(t)^2-I'(t_0)^2}{2}
 \le \frac{J^2}{2}\log\frac{I(t)}{I(t_0)}.
```

The right side tends to $`-\infty`$, contradicting the finite lower bound on the left. Thus triple collapse requires $`J=0`$, and a trajectory with nonzero $`J`$ has no finite maximal regularized endpoint.

The classical endpoint classification goes back to [Painlevé's Stockholm lectures](https://archive.org/details/leonssurlathorie00pain). The obstruction to triple collapse at nonzero angular momentum appears in [Sundman, *Mémoire sur le problème des trois corps*](https://doi.org/10.1007/BF02422379). The argument above applies the endpoint estimates directly to the analytic binary-regularized trajectory. For simultaneous binary regularization and the geometry of triple collapse, see [Moeckel and Montgomery, *Symmetric Regularization, Reduction and Blow-up of the Planar Three-Body Problem*](https://arxiv.org/abs/1202.0972).

## 4. A certificate search that crosses binaries without classifying them

**Theorem C4.** Given computable positive masses and gravity, computable initially collision-free physical data, a positive rational target $`T`$ and a positive rational tolerance, a fair search can certify a finite regularized chart chain and enclose physical positions at $`T`$ to the requested tolerance whenever the maximal binary-regularized trajectory exists through $`T`$ and has a chart neighborhood on its far side. It can also give a finite piecewise-constant interval enclosure of the entire position path on $`[0,T]`$ to the same tolerance in each piece. In particular the search terminates on every positive rational finite horizon if $`J\ne0`$. A search needs neither the sign of $`J`$ nor an equality test for an event.

**Proof.** Choose a compact reference segment from physical time zero to a time strictly after $`T`$ in the existing trajectory. The atlas theorem gives a finite ordered cover whose transitions occur on ordinary collision-free overlaps. In each selected-pair chart, retain the regularized equations across the entire chart segment and require positive bounds on the two exterior distances. At each chart change also require positive separation of the old and new selected pairs, and require a strict square-root branch inequality from the atlas. A binary event inside a segment is an ordinary point of its regularized field. Tests based on strict lower bounds for the selected-pair distance are needed only for chart changes and for reconstructing finite ordinary momenta.

The chart times can be chosen rational relative to chart entry. Each overlap is open and therefore admits rational endpoints arbitrarily near the reference choices in its local clock. Earlier endpoint perturbations change later entry times and exact states continuously. Since the chain is finite, move all clock endpoints by sufficiently small amounts to retain the exterior bounds, the transition domains and the final strict inequality $`t_{\rm end}>T`$. At each chart change the inherited elapsed physical time becomes the initial clock of the new chart. The exact constrained trajectory passes to the new chart by the atlas formulas, with either square-root sheet. The bounds of the forward theorem apply to each compact regularized segment, and the transition maps extend analytically on its certified overlap. Thus with sufficiently fine initial and step enclosures, every strict test of this chain can be certified. A fair search enumerates finite chains of chart labels, branches, rational fictitious durations and interval refinements and returns one as soon as the tests pass. Searching candidates with finite trial budgets prevents an inconclusive itinerary from blocking other candidates. Each successful chain is sound by the exact initialization, the interval tube checks and the compatibility of the chart transitions.

In a chart the physical clock is continuously and strictly increasing, because $`t'=|u|^2\ge0`$ and $`u`$ cannot vanish on an interval of a physical regularized orbit. To enclose the physical positions at $`T`$, search for two evaluated times in the certified chain whose clock enclosures strictly bracket $`T`$. They can be in adjacent charts when $`T`$ is exactly a transition time. Such times exist arbitrarily close to the target in physical time. The position map is continuous and is analytic in each regularized clock, including at binary events. The compact-tube refinements and the analytic transition maps give position enclosures on this bracket whose widths tend to zero as the bracket contracts and the refinements are tightened. The certified position enclosure includes the target even when it is a binary collision. For target zero, use the given physical initial positions directly.

For a uniform enclosure of the path, enumerate finite rational partitions of $`[0,T]`$. For every physical time slab in the partition, bound its chart preimage by two evaluated clock values strictly outside the slab, using the initial chart endpoint exactly for the left boundary zero. Enclose the Cartesian positions on the resulting chart arcs using the polynomial tubes. The trajectory is uniformly continuous in physical time on the compact prefix and on a small extension past $`T`$. A sufficiently fine partition and sufficiently accurate clock brackets therefore make every slab's exact position range arbitrarily small. Interval refinement then verifies a box of the requested width for every slab. This search uses the same strict tests even when a slab contains one or more binary events.

This is a certificate-search existence and termination theorem. The current planar implementation (`planar_regularized_implementation.md`) provides polynomial tube integration and seeded binary passage in a selected chart. Automatic search across a chain and an event-classification API are outside that implementation.
