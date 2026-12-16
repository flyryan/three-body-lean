# A finite test for two complete size records

[Lean theorem](../ThreeBody/SpatialSignalLaunch.lean#L28) · [What counts as a match](../ThreeBody/SpatialSignalOutcomes.lean#L25) · [Proof audit](AuditFiniteRecord.md) · [Measurements](Measurements.md)

Imagine two simulations. Each reports a single number at each instant, the moment of inertia about the center of mass. It says how spread out the bodies are. Can we tell at the start whether those two graphs will ever differ?

**Yes, given exact derivatives.** There is one finite order $`N`$ that works for every pair of ordinary launches. Compare the starting value and the derivatives of orders 1 through $`N`$. If they all match, the graphs agree for as long as either motion lasts, in both directions of time. Even the dates of collisions agree.

Lean proves that such an order exists. **We don't know the smallest order.** A [large upper bound](#an-explicit-upper-bound-outside-lean) illustrates the difference between knowing a test is finite and knowing how to run it efficiently.

The [comparison at any time](AllOrders.md) allows the measurement itself to be made at a binary collision. It uses the same clock for every observation and gives one finite bound across both kinds of time.

## What has to match?

Use three positive point masses in space with Newtonian gravity. All three starting positions must be distinct. The two launches may have different masses, gravitational constants, positions and velocities. Measure time and size in common units. If a binary collision occurs, use the [continuation rule](Spatial.md) in both systems.

Write $`q_i`$ for position, $`m_i`$ for mass and $`c`$ for the center of mass. The measured number is

```math
I(t)=\sum_{i=1}^3 m_i\|q_i(t)-c(t)\|^2.
```

[The theorem](../ThreeBody/SpatialSignalRecord.lean#L36) works at any shared time $`t_0`$ when neither system has a collision. Compare the lists

```math
I(t_0),\ I'(t_0),\ \ldots,\ I^{(N)}(t_0).
```

Equality of the lists is equivalent to all the following conclusions together.

* The maximal intervals of physical time agree. A triple collision at a finite endpoint in either system occurs at the same time in both.
* The values of $`I`$ agree at every time in that interval.
* The binary collision times agree exactly. The test does not identify the colliding pair.
* If the masses and gravity agree and the future lasts forever, both motions have the same [type of final motion](FinalMotion.md).

For example, the two graphs cannot agree up to one binary collision and then diverge on the other side. There is also a [version for samples](../ThreeBody/SpatialSignalOutcomes.lean#L45). Exact agreement at distinct times approaching a shared interior time suffices, even when that time is a binary collision. The sample times may all come from one side. This version needs infinitely many readings.

## What is still missing?

Comparing two proposed solutions is easier than forecasting one. From a single list we get no algorithm here for printing the first collision date, deciding whether it exists or computing a long-time limit. Exact derivatives carry much more information than a finite set of rounded size readings. The theorem gives no error tolerance.

There are cases where the graph identifies unknown parameters. For [both verified right triangles](Weigh.md#three-tests) and their spatial neighborhoods, total mass and gravity together with this finite list determine all three masses up to interchanging the members of the final pair.

[Two collisions in one example](ImpactRecord.md#measurements-away-from-contact) allow mass recovery from this finite comparison with gravity known and no prescribed total. Matching the size graph also identifies the energy and forces zero angular momentum in that example.

For an escaping body and a bounded pair that collide arbitrarily late, [one finite order identifies the whole motion](../ThreeBody/SpatialImprintFull.lean#L30) for arbitrary positive masses. See [the allowed changes of labels, scale and frame](OneGraph.md#what-the-theorem-says).

For two rational starts, [the orbit test](OrbitTest.md) uses ten quadratic terms per ordering to decide equivalence under changes of frame, scale and labels. Different orbits can still have identical size records.

The whole graph can also hide differences in the physical state. For instance, reflecting the system or adding a common velocity leaves $`I`$ unchanged. Separate [research drafts](SizeRecords.md#how-many-derivatives-might-be-enough-more-generally) ask when a shorter list can recover a state up to symmetries.

For [three separate distance graphs](SideRecord.md) at fixed masses and gravity, a different argument gives the sharp order of five. This leaves the least sufficient order for the single size graph open.

## Why finitely many derivatives suffice

1. **Use the equations of motion.** The [26 quantities](../ThreeBody/SpatialSignalFrame.lean#L35) are the 18 position and velocity components, three masses, gravity, the reciprocal of total mass and three reciprocal distances. For a relative position $`x`$, its velocity $`v`$ and $`r=1/\|x\|`$, the derivative is $`r'=-r^3(x\cdot v)`$. Newton's accelerations also use polynomial operations on this list. [Differentiating keeps us in the same algebra](../ThreeBody/SpatialSignalEquations.lean#L59). Each derivative of $`I`$ is therefore a [polynomial function of the inputs](../ThreeBody/SpatialSignalLaunch.lean#L43).
2. **Compare two copies.** For each order, subtract the two polynomial functions. Form the ideal generated by all these differences. The [finite generation argument](../ThreeBody/SpatialSignalFinite.lean#L16) gives a finite initial segment generating the entire ideal. Where those first differences vanish, every difference vanishes. The [comparison](../ThreeBody/SpatialSignalCompare.lean#L22) takes place on all pairs of inputs at once, so the order is uniform.
3. **Pass through collisions.** At an ordinary time equality of all derivatives gives [local equality](../ThreeBody/SpatialSignalJets.lean#L31). At a binary collision the usual Taylor series in physical time can fail. The [regularized motion](../ThreeBody/SpatialSignalMotion.lean#L37) gives a [common local change of variable](../ThreeBody/SpatialSignalCommon.lean#L14), $`t=t_*+u^k`$, in which both records are analytic and both sides of the collision are covered. [Local equality propagates](../ThreeBody/SpatialSignalIdentity.lean#L28) along the whole common interval.
4. **Read the lifetime and the collision times.** The size is positive at every interior time and tends to zero at a finite endpoint. That [forces the two intervals to agree](../ThreeBody/SpatialSignalLifetime.lean#L45). At ordinary times the Lagrange–Jacobi identity gives

```math
\frac{I''}{2}=2E+\sum_{i < j}\frac{Gm_im_j}{\|q_i-q_j\|},
```

where $`E`$ is the internal energy. At an interior time, $`I''/2`$ tends to positive infinity on approach [exactly when a pair collides](../ThreeBody/SpatialSignalContact.lean#L40). No second derivative at contact is required.

The polynomial comparison is a standard method in observability theory. See [Gerbet and Röbenack, pp. 3–4](https://d-nb.info/1308694458/34#page=3). The part to check here is how it connects to Newtonian trajectories through collisions and to the ends of their lifetimes.

## An explicit upper bound outside Lean

A short application of [Binyamini's Corollary 1, p. 4](https://arxiv.org/pdf/1406.1858#page=4) gives a conservative bound even when the two sets of masses differ. This paragraph is a mathematical argument for review. The Lean proof above is independent of the estimate.

For each system take two relative position vectors, their two velocities and three reciprocal distances. This uses 15 scalar variables. The third relative vector is a difference of the first two. Fix the masses and gravity of each system as coefficients. The accelerations have degree at most four and the reciprocal distance derivatives have degree at most five. These polynomial equations agree with the physical motion near an ordinary time. To complexify them use the bilinear dot product in the displayed formula for $`r'`$.

Use both copies and adjoin a clock $`\tau'=1`$ starting at zero. The vector field in dimension $`n=31`$ is nonsingular, of degree $`\delta\le5`$. Each inertia is quadratic in relative positions since

```math
I=\frac{\sum_{i < j}m_im_j\|q_i-q_j\|^2}{m_1+m_2+m_3}.
```

Multiply the difference of the two inertia polynomials by $`(1+\tau)^{29}`$. The degree is now $`d=31>n-1`$ and the order of vanishing at zero is unchanged. If that order is finite, the corollary bounds it by

```math
2^{n+1}\bigl(d+(n-1)(\delta-1)\bigr)^n \le 2^{32}\,151^{31}.
```

So agreement through the order on the right forces local identity. The same continuation proof then applies. A [separate draft](drafts/finite_observation_order.md) proposes much smaller bounds with fixed masses.

## Check in Lean

From the repository root, follow the [setup instructions](Verification.md) and run `lake build ThreeBody.SpatialSignalLaunch`. Save the following as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialSignalLaunch
open ThreeBody.Space.Signal
#print SameRecord
#check finite_launch
#check finite_inputs
#check contact_iff
#check from_samples
#print axioms finite_launch
#print axioms from_samples
```

The [audit](AuditFiniteRecord.md) includes the supporting results. The two axiom checks should report only `propext`, `Classical.choice` and `Quot.sound`.
