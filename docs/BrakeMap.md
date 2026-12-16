# Can you reconstruct a fall from one photograph?

[Project](../README.md) · [Lean proof index](ProofIndex.md#17-recovering-a-release-from-its-first-lineup) · [Research draft](drafts/brake_map.md) · [Related work](References.md#a-distinct-initial-condition)

Three objects were held still at the corners of a triangle and released together. The photograph shows the first instant they line up. You know their masses, which object is which and the actual distances between them. You also know the total energy. Can two different starting triangles fit that photograph?

**No.** Under Newtonian gravity there is at most one starting triangle up to translation, rotation and reflection. The data also determine how long the fall took and the positions throughout it, up to that same choice of placement. This holds for any three positive masses. It still holds if two or all three bodies meet in the photograph. [Lean statement](../ThreeBody/ReleaseCongruence.lean#L70)

For example, suppose bodies 1 and 2 have just collided and body 3 is five units away. The distance record is $`(0,5,5)`$. No measurement of the speed at impact is needed. The theorem says any two falls from rest at the given energy that produce this record must agree. Proving that a proposed record can occur is a separate question.

## What information matters?

* **Time can replace energy.** Knowing how long the fall took also singles out the entire distance history. Among falls with the same final distances, the one with more negative energy takes less time. [Time and energy](../ThreeBody/BrakeInverse.lean#L54) · [Equal times](../ThreeBody/BrakeInverse.lean#L64)
* **Keep the scale.** The gaps are actual lengths. A picture with an unknown magnification gives you less information. The labels distinguish a collision of bodies 1 and 2 from one of bodies 1 and 3.
* **Stop at the first lineup or earlier.** Before the lineup, [any triangle observed after a prescribed positive time](Snapshots.md) has exactly one history in its given coordinates. An earlier lineup breaks an assumption of the proof. [Definition of an admissible fall](../ThreeBody/BrakeContact.lean#L22)
* **A triple collision singles out the equilateral start.** In the plane or in space, all three distances vanish together at the first lineup exactly when the three initial distances are equal. [Exact criterion](../ThreeBody/BrakeTriple.lean#L45)

The term *brake orbit* means an orbit that starts from rest. A *syzygy* is a lineup. [Moeckel, Montgomery and Venturelli](https://arxiv.org/pdf/1109.1089#page=1) study the map from a brake orbit to its first syzygy. They treat the equilateral fall separately. Here its endpoint is the zero distance record. The [other first-lineup theorem](FirstAlignment.md) concerns bodies **leaving** a triple collision and discards scale.

## What Lean proves

Fix the masses and the gravitational constant. Write the positive gravitational potential as $`U(q)=G\sum_{i<j}m_i m_j/r_{ij}`$, with pair distances $`r_{ij}`$. The energy of a release is $`-h=-U(q(0))`$. Record distances in the order $`(r_{12},r_{23},r_{13})`$.

1. Every noncollinear release reaches a [first lineup in finite time](../ThreeBody/FirstContact.lean#L26). Positions extend continuously to that instant. The differential equations hold up to it. No terminal velocity is assumed. [One-sided initial data suffice](../ThreeBody/BrakeStart.lean#L64).
2. The [time and motion are unique](../ThreeBody/FirstContact.lean#L56). Choosing another placement of the initial triangle leaves both the time and the three terminal distances unchanged. [Placement proof](../ThreeBody/ReleaseCongruence.lean#L62)
3. At fixed energy, the map from the initial lengths to the first lineup is [one-to-one](../ThreeBody/BrakeMap.lean#L88). Its [specification](../ThreeBody/BrakeMap.lean#L77) requires a Newtonian trajectory with those measurements. The definition uses mathematical choice. It provides no numerical reconstruction algorithm.
4. The moment of inertia about the center of mass [decreases strictly](../ThreeBody/BrakeContact.lean#L69). Its [left derivative at the end](../ThreeBody/BrakeSize.lean#L25) is finite and strictly negative even at a two-body collision. At a triple collision that derivative is zero. This is a statement about the size of the whole system. Individual velocities may diverge.

### Which records can be prescribed?

For each choice of colliding pair and each positive distance to the third body, there is [exactly one starting triangle](BinaryLineups.md). The set of possible records is open among collinear distance triples. Enough precision in the last frame therefore gives any desired precision in the first. The formal result is [local](../ThreeBody/BrakeDisk.lean#L46) and gives no numerical tolerance.

With a time in place of the energy, [every positive duration](../ThreeBody/DatedCollision.lean#L47) is possible for any specified binary or triple collision. For three distinct points, [one positive time separates possible and impossible arrivals](ArrivalTimes.md). Every later time works. The limiting time and all earlier times are excluded.

## Small changes in the release

For **every positive mass triple**, the [time of first contact](../ThreeBody/ReleaseTime.lean#L46) and the [three positions at that time](../ThreeBody/Landing.lean#L53) vary continuously as the starting bodies move. They can even approach a fall ending at a collision. The proof allows the starting energy to change. At fixed energy this gives continuity of the [map on labeled lengths](../ThreeBody/FirstContinuity.lean#L58), including the zero record.

Here is why an endpoint with infinite speed can still behave well. Pick a time just before alignment. Nearby triangles [stay close up to that time](../ThreeBody/ReleaseTracking.lean#L25), so they cannot line up much earlier. Could they take much longer? The area of the original triangle tends to zero. If both contraction rates stayed bounded below, an exponential lower bound on its area would rule this out. Hence at least one rate reaches values [as negative as needed](../ThreeBody/LineWarning.lean#L33) to force a lineup soon. This inequality persists when the release changes a little.

Finally, the [straight-line displacement](../ThreeBody/ReleaseEnd.lean#L17) of any one body from time $`t`$ to contact is at most $`\sqrt{2hT(T-t)/m_{\min}}`$, where $`m_{\min}`$ is the lightest mass. A short remaining time therefore gives a small position error. See also the [upper limit on the full duration](LineupTime.md) from the masses and energy.

## How the proof works

Imagine running two proposed films of the fall side by side. In each frame one can measure how the triangle is shrinking in different directions. The proof applies the rates measured in one film to the triangle in the other. A particular sum of the two discrepancies can only increase. It starts at zero for two releases from rest. A common last frame forces its limit back to zero. Every discrepancy that contributes to its increase must therefore vanish. The harder cases are films of unequal length and a last frame in which the measured rates blow up.

### The comparison

Remove translation and use [mass coordinates](../ThreeBody/BrakeContact.lean#L54) with two vector columns $`X=(x,y)`$. Then $`I=\|X\|^2=\|x\|^2+\|y\|^2`$ and $`K=\|X'\|^2/2`$. Write $`A[Z]=\mathop{\mathrm{tr}}\nolimits(A Z^\top Z)`$ for the value of a symmetric two-by-two matrix on a pair of columns. Before alignment, zero angular momentum gives a symmetric matrix $`R_X`$ satisfying

```math
\begin{gathered}
X'=X R_X,\qquad X''=-X L_X,\\[5pt]
R_X'=-R_X^2-L_X,\qquad j_X=I'/2=R_X[X].
\end{gathered}
```

The force matrix $`L_X`$ is positive definite. Starting at $`R_X=0`$, every fixed direction acquires a [negative rate](../ThreeBody/BrakeShrink.lean#L43). For two falls compared over the same interval, form

```math
J=R_X[X]-R_X[Y]+R_Y[Y]-R_Y[X].
```

The [derivative identity](../ThreeBody/BrakeComparison.lean#L48) reads

```math
\begin{gathered}
J'=D_X(Y)+D_Y(X),\\[5pt]
D_X(Y)=\|Y'-Y R_X\|^2+2U(Y)-3U(X)+L_X[Y].
\end{gathered}
```

The final three terms of $`D_X(Y)`$ together are nonnegative. Apply the tangent inequality for the strictly convex function $`s\mapsto s^{-1/2}`$ to each squared separation. [Equality forces matching lengths](../ThreeBody/BrakeComparison.lean#L33). This is the reason that a constant $`J`$ determines the whole history.

### The last frame

The rates may become unbounded near the final time $`T`$. Substituting the endpoint into $`R_X`$ would leave a gap. The proof uses two estimates instead.

* [The rate bound](../ThreeBody/Fan.lean#L85) gives $`0\le -R_X[Z]\le \|Z\|^2/(T-t)`$.
* [The final displacement estimate](../ThreeBody/BrakeAction.lean#L55) gives $`\|X(T)-X(t)\|^2/(T-t)\to 0`$. Indeed $`j_X(t)-Et`$ has derivative $`K`$ and stays bounded above because $`j_X\le 0`$. The kinetic energy accumulated over the final interval tends to zero.

Applying the [triangle inequality for the square root of the quadratic form](../ThreeBody/BrakeGauge.lean#L45) now permits replacing both moving triangles by their limiting ones in the comparison. Matching lengths give equal final Gram matrices, even if the films have different orientations. Thus [each paired difference tends to zero](../ThreeBody/BrakeEndpoint.lean#L44). This also covers a binary or triple collision.

### Two different clocks

Suppose the first film lasts longer by $`d>0`$. Align the final frames. During the extra time at the start, compare the moving $`X`$ with the fixed triangle $`Y_0=Y(0)`$. For $`F=j_X-R_X[Y_0]`$, the [derivative calculation](../ThreeBody/BrakeWait.lean#L41) gives

```math
F'=4K_X+2(E_Y-E_X)+D_X(Y_0),
```

where the comparison uses zero velocity for $`Y_0`$. If $`E_X\le E_Y`$, the right side is strictly positive for positive time. Hence $`F(d)>0`$. This is the starting value of $`J`$ once both films are running, because $`Y`$ starts at rest. A nondecreasing function starting above zero cannot tend to zero. Thus [the longer fall has strictly higher energy](../ThreeBody/BrakeClock.lean#L20). Equal energies force equal durations, and the previous comparison applies.

## Scope for review

[Link, Osburg, Scholz and Quaschner, Theorem 1.1](https://arxiv.org/pdf/2611.41774#page=3) prove strict decrease of inertia under more general forces, including the derivative sign at a regular first syzygy. The Newtonian proof here also treats the one-sided derivative at collision. The [range question](https://arxiv.org/pdf/1109.1089#page=2) asks which lineups are attained. Lean checks the [continuous inverse up to the boundary](LineupBoundary.md), including the description by three disjoint curves. Each ordinary spacing ratio gives [one cutoff](OneCutoff.md) for each middle body. The [draft](drafts/brake_map.md) also proposes real analyticity of the inverse at regular lineups.
