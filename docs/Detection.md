# When will permanent escape become recognizable?

[The equivalence in Lean](../ThreeBody/SpaceFlyoutRecognition.lean) · [All proofs](AuditRecognition.md) · [Two sufficient tests](Escape.md) · [Earlier work](References.md#conditions-for-escape)

Imagine watching three stars. Two keep orbiting one another and the third is heading away. At any one moment, the third might still turn back. How often do we need to check to be sure it escapes?

**Checking once per unit of time is enough to recognize one kind of escape.** From some time onward, the motion continues forever. The distance between the two stars in the pair stays between fixed positive limits. The third star’s distance from their center of mass grows at least linearly. The result works in three dimensions for any three positive masses.

Take the positions and velocities of all three bodies at a single instant. If [six comparisons](#the-six-comparisons) pass, the third body escapes and no two bodies collide from then on. Conversely, whenever the stated outcome occurs, **every sufficiently late observation passes**. You could even double the interval between observations each time and still catch it.

A failed observation leaves the question open. The theorem gives no deadline for the first success from arbitrary starting data. A trajectory that escapes more slowly, or one whose remaining pair makes arbitrarily close approaches, falls outside this guarantee.

[Run the search from the launch](Detector.md) · [See the test on two right triangles](#two-right-triangles) · [Check the proof](#reproduction) · [Limiting velocity and energy](PairEnergy.md) · [The limiting orbit](Kepler.md) · [When the pair can collide](Bounded.md)

## Exactly what Lean proves

Choose the escaping body A and call the pair B and C. Let $`r`$ be the distance between B and C and $`\rho`$ the distance from A to their center of mass. For a [maximal motion](Spatial.md) with time domain $`D`$, the [outcome](../ThreeBody/SpaceFlyoutHyperbolic.lean#L22) means that there exist $`T`$ and positive constants $`\ell,B_0,c_0`$ with

```math
\begin{gathered}
[T,\infty)\subseteq D,\\[5pt]
\ell\le r(t)\le B_0,\qquad \rho(t)\ge c_0t
\quad(t\ge T).
\end{gathered}
```

This definition only refers to positions and the time domain. It assumes no limiting velocity, limiting orbit, sign of total energy or lower bound on angular momentum.

| Equivalent statement | Lean proof |
| --- | --- |
| Some nonnegative integer in the domain passes. | [`integer_iff`](../ThreeBody/SpaceFlyoutRecognition.lean#L49) |
| Some nonnegative real time in the domain passes. | [`observed_iff`](../ThreeBody/SpaceFlyoutRecognition.lean#L32) |
| Every sufficiently late time belongs to the domain and passes. | [`eventual_iff`](../ThreeBody/SpaceFlyoutRecognition.lean#L26) |
| A fixed schedule tending to infinity contains a successful observation in the domain. | [`schedule_iff`](../ThreeBody/SpaceFlyoutRecognition.lean#L41) |
| At some nonnegative time in the domain the [test using tidal forces](Escape.md) passes for some choice of its parameters. | [`tidal_iff`](../ThreeBody/SpaceFlyoutRecognition.lean#L55) |

An observation must be made on the actual trajectory. Earlier binary collisions are allowed. A successful test certifies the entire future from the observation time. To exclude a collision **before** that time, a proof must cover the earlier interval too, as in the [3–4–5](Kernel.md) and [36–77–85](RightTriangle.md) calculations.

## Two right triangles

In both examples all three bodies start at rest. We first check the path from release through a series of near collisions. We can then ask when the six comparisons become conclusive.

| Starting triangle | What Lean checks | How much can each of the 18 starting coordinates vary? |
| --- | --- | --- |
| [3–4–5](Burrau.md) | [Passes at time 72](../Observations.lean#L23) | [At most](../Observations.lean#L16) $`2^{-1200}`$ |
| [36–77–85](RightTriangle.md) | [Fails at time 67 and passes at every real time from 162 onward](../Observations.lean#L38) | [At most](../Observations.lean#L32) $`2^{-152}`$ |

Why do the comparisons fail at time 67? The outer distance is at most 58 and the inner distance is at least 12.33. The [six comparisons require](../ThreeBody/SpaceFlyoutMargins.lean#L65) the outer distance to exceed **eight times** the inner distance. The [two adjustable tests](../RightTriangle.lean#L27) already prove escape at that time.

We can prove that every observation after a known time succeeds without calculating the motion up to that time. Given the bounds from the tidal test, [`Margins.after`](../ThreeBody/SpaceFlyoutMargins.lean#L51) checks how far A must travel before all six comparisons are guaranteed. For [this system](../ThreeBody/SpaceFlyoutDelay.lean#L36), a distance of 421 is enough. Starting at a distance of at least 57 with outward speed above $`23/6`$, A must reach that distance by time 162. This is an upper bound on the wait. The proof leaves open the first moment of success.

## The six comparisons

Use masses $`a,b,c`$ for A, B and C. Write $`p=b+c`$, $`\kappa=Gp`$, $`g=Ga`$ and $`\Gamma=G(a+b+c)`$. Use the pair displacement and a scaled displacement of A from the pair’s center of mass,

```math
\begin{gathered}
X=q_C-q_B,\quad U=\dot X,\\[5pt]
Y=p(q_A-q_B)-cX,\quad W=\dot Y.
\end{gathered}
```

Compute the following five numbers. In this section $`D_1`$ is a dot product and $`J_2`$ is the **square** of the pair’s specific angular momentum.

```math
\begin{gathered}
V=Y\cdot Y,\quad D_1=Y\cdot W,\\[5pt]
J_2=\lVert X\times U\rVert^2,\\[5pt]
H=4\kappa^2-\lVert X\rVert^2\lVert U\rVert^4,\\[5pt]
K=256\kappa^4\lVert X\rVert^2.
\end{gathered}
```

The [test](../ThreeBody/SpaceFlyoutSix.lean#L23) requires **all six** strict inequalities.

```math
\begin{aligned}
0& < H,\\[3pt]
0& < D_1,\\[3pt]
4p^2K& < VH^2,\\[3pt]
256\Gamma^2p^6V&<9D_1^4,\\[3pt]
1024g^4p^{12}K^3&<\kappa^2D_1^4V^2H^6,\\[3pt]
36g^2p^6K^2& < J_2D_1^2VH^4.
\end{aligned}
```

In order, these check binding, outward motion, separation, escape speed, the energy still available to disrupt the pair and the torque still available to drive it into collision. All are polynomial comparisons in the original measurements and masses. The velocities are as important as the positions. A rounded value on the favorable side of an inequality cannot certify a close call.

## Why one success is enough

Lean [converts the comparisons](../ThreeBody/SpaceFlyoutEquivalence.lean#L53) to bounds on physical quantities. The [trial radius](../ThreeBody/SpaceFlyoutGuard.lean#L34) is $`L=16\kappa^2 r/H`$. The distance test says $`\rho>2L`$. The proof keeps half of the current outward speed as a guaranteed lower bound, and subtracts an upper bound on all remaining torque from the current angular momentum. These choices [satisfy the tidal test](../ThreeBody/SpaceFlyoutLoss.lean#L74). Its [conclusion](../ThreeBody/SpatialTidalEscape.lean#L47) gives positive separation for every pair, future existence and linear growth of the outer distance.

For example, take the [three equal masses](../ThreeBody/SpatialTidalWitness.lean#L42) with $`r=1`$ and $`\rho=3`$. They escape by the tidal test with a manually chosen radius of 2. At that instant $`H\le 4\kappa^2`$, so the six comparisons would need $`L\ge 4`$ and $`\rho>8`$. They fail at release. The converse guarantees success later. The choice of **when** to look matters.

## Why the test eventually passes

1. [Find a time when A has enough speed.](../ThreeBody/SpaceFlyoutHyperbolic.lean#L63) Linear growth eventually beats the slower growth possible if gravity could still stop A. A [radial estimate](../ThreeBody/SpaceFlyoutOutgoing.lean#L105) then keeps its outward speed above a positive constant.
2. [Find repeated signs of binding and rotation.](../ThreeBody/SpaceFlyoutReturns.lean#L40) If the inner energy stayed too high, the squared separation of the pair would eventually grow past any bound. If the angular momentum stayed too small, gravity would force the separation below its positive lower bound. Each contradiction supplies arbitrarily late times. They need not be the same times.
3. [Keep the rotation.](../ThreeBody/SpaceFlyoutSpinFloor.lean#L48) As A recedes, the total remaining change in the pair’s angular momentum tends to zero. The repeated lower bound therefore becomes a permanent lower bound.
4. [Make the first success permanent.](../ThreeBody/SpaceFlyoutDetection.lean#L63) Choose a late time with strong enough binding. The test now succeeds. Its own energy estimate keeps the pair bound strongly enough for the comparisons to succeed at all sufficiently late times.

## A bound when this outcome fails

Assume separately that the pair stays between $`\ell`$ and $`B_0`$ on a complete future interval. Set $`F(t)=\max(\rho(t)-B_0,0)^{3/2}`$. If the stated escape outcome fails, [Lean proves](../ThreeBody/SpaceFlyoutRecognition.lean#L70) that on **every** subinterval

```math
F(t)-F(s)\le\sqrt{\frac{9\Gamma}{2}}\,(t-s),\qquad T\le s\le t.
```

Thus the outer distance grows at most on the scale of $`t^{2/3}`$. This allows slower escape and repeated returns. A single violation implies the stated escape outcome **provided the pair bounds hold for the whole future**. The six comparisons have the advantage that they prove those bounds themselves.

## Reproduction

After [installing the pinned dependencies](Verification.md#run-from-source), run

```sh
lake build ThreeBody.SpaceFlyoutRecognition
lake env leanchecker --fresh ThreeBody.SpaceFlyoutRecognition
```

[The audit](AuditRecognition.md) lists all supporting declarations. These are general theorems. They do not require either large orbit calculation. [Earlier studies](References.md#conditions-for-escape) already give tests for escape. The specific questions for comparison are whether they include a positive minimum separation, a division-free test on physical measurements and the converse for all sufficiently late observations.

### Check the observation times

Complete both the [3–4–5 proof](Kernel.md#reproduction) and the [36–77–85 proof](RightTriangle.md#reproduction). Keep both output directories. From the repository root, run

```sh
lake build ThreeBody.SpaceFlyoutDelay ThreeBody.SpaceFlyoutInstant
lake env .local/proof-env/bin/python -B checks/series/observations.py .local/burrau-proof .local/right-proof .local/observations
```

The [driver](../checks/series/observations.py) compiles and replays [four statements](../Observations.lean) and checks that the axiom list of each contains only `propext`, `Classical.choice` and `Quot.sound`. The [library audit](AuditObservation.md) covers the supporting bounds. To replay the combined theorem with all of its dependencies in an empty kernel, run

```sh
lake env sh -c 'LEAN_PATH="$PWD/.local/observations:$PWD/.local/burrau-proof:$PWD/.local/right-proof:$LEAN_PATH" leanchecker --verbose --fresh Observations'
```
