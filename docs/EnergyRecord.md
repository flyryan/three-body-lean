# What the size record reveals about a hidden pair

[Energy theorem](../ThreeBody/SpaceFlyoutCoulombScalarRead.lean#L91) · [Periodic separation](../ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L88) · [Two right triangles](../Readings.lean) · [Lean audit](AuditSizeSamples.md)

Suppose one body escapes while the other two orbit each other. The distance to the departing body can grow without bound. The pair’s separation might vary by less than one unit. Can we still recover their repeating motion from a single measure of how spread out all three bodies are?

**In the cases below, the record determines the total energy in the center of mass frame and the whole repeating pattern of the pair’s separation, including its timing.** The distance comes with a mass factor. The energy test needs no list of masses. Neither result reconstructs the direction of the orbit in space.

With the total mass and gravity known, [a further test](Weigh.md) gives the individual masses up to swapping the two in the pair, and the actual limiting separation. It applies to all [three examples](#three-checked-examples) here.

## What to observe

Let $`I(t)`$ be the [moment of inertia about the center of mass](FinalMotion.md). Choose any time interval $`h>0`$. Compare two successive changes in the observed quantity $`p`$,

```math
D_h p(t)=p(t+2h)+p(t)-2p(t+h).
```

Repeat with interval $`\sqrt{2}\,h`$. We use both functions of **continuous starting time** $`t`$, all the way into the distant future. These are more precise data than [one integer per unit of time](SizeSamples.md). Choosing just one interval could hide an oscillation that repeats exactly at that interval. The two intervals have no common period that divides them both.

The exact record $`p=I`$ works. More generally [the errors in both differences](../ThreeBody/SpaceFlyoutCoulombTwoChannels.lean#L38) must tend to zero in absolute value. For example, an [unknown offset and linear drift](../ThreeBody/SpaceFlyoutCoulombTwoChannels.lean#L41),

```math
p(t)=I(t)+c+dt+o(1),
```

are allowed. No guarantee is made for arbitrary persistent noise in the differences.

## Two conclusions with different assumptions

Assume the motion lasts for all future time, under the [stated collision convention](Spatial.md).

1. **Energy.** Suppose the true inertia tends to infinity. If at least one of the two observed differences fails to settle to a finite limit, [Lean proves there is exactly one energy that fits](../ThreeBody/SpaceFlyoutCoulombScalarRead.lean#L91). It equals the conserved energy of all three bodies in the center of mass frame. The fitting rule uses the observed data and the intervals alone. The assumption about the true inertia matters when the observations themselves have drift.
2. **Separation as a function of time.** Suppose A escapes at least linearly, B and C stay a bounded distance apart and their distance does not tend to a positive constant. Then [the variation condition above holds](../ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L88) and a unique periodic function fits. If $`X(t)`$ is the limiting relative position of B and C and $`\mu=m_Bm_C/(m_B+m_C)`$, the function is

```math
q(t)=\sqrt{\mu}\,\|X(t)\|.
```

Given the reduced mass $`\mu`$, divide by its square root to obtain the separation. This determines a function with its phase, so it says when in the cycle the pair comes closest. It does not say their **actual** motion is already periodic. The difference between actual and limiting separations tends to zero. The [precise statement](../ThreeBody/SpaceFlyoutCoulombRecoveredWave.lean#L70) also applies whenever the specified periodic limiting orbit exists and its separation varies.

## How the separation survives the larger trend

The exact inertia [splits into two contributions](../ThreeBody/SpaceFlyoutCoulombExteriorSize.lean#L43). One is $`z(t)=\mu r(t)^2`$, where $`r`$ is the actual inner distance. The other comes from A’s position relative to the center of mass of B and C. The outer contribution eventually has nearly constant second differences. The inner one stays bounded and can keep oscillating.

The [scalar fitting rule](../ThreeBody/SpaceFlyoutCoulombDecode.lean#L39) looks for a bounded nonnegative function $`z`$ and constants $`a,k,E`$ with $`k>0`$. For both intervals $`l`$ it requires $`D_l(p-z)\to 2al^2`$. At late regular times the bounded part must obey

```math
z''(t)=4E-2a+\frac{k}{\sqrt{z(t)}}+o(1).
```

[The regularity conditions](../ThreeBody/SpaceFlyoutCoulombPulse.lean#L35) allow isolated zeros. For a physical pair, [the coefficient](../ThreeBody/SpaceFlyoutCoulombExteriorSize.lean#L50) is $`k=2Gm_Bm_C\sqrt{\mu}`$. The proof uses the [two intervals together](../ThreeBody/SpaceFlyoutCoulombTwoLags.lean#L75) and the [inverse square root in the equation](../ThreeBody/SpaceFlyoutCoulombInversion.lean#L64) to show that any two fits [agree on all three constants](../ThreeBody/SpaceFlyoutCoulombScalarFit.lean#L61) and their bounded parts approach one another, provided the variation condition holds. Two periodic fits that approach one another must agree at every time.

**The exception matters.** When both inner distances tend to positive constants, the [comparison of two escaping systems](../ThreeBody/SpaceFlyoutCoulombEnergyRead.lean#L68) leaves that case separate. The energy test here makes no promise from two settled differences alone. All of these tests use limiting data. Existence and uniqueness of a fit do not supply a finite procedure for finding it.

## Three checked examples

* [Repeated collisions](../ThreeBody/SpaceFlyoutCoulombEchoCases.lean#L60). Take unit masses, $`G=245/968`$, [positions along a line](../ThreeBody/SpatialEscapeExactData.lean#L30) of $`7/4,-1/2,1/2`$ and velocities $`1,-25/132,25/132`$. The pair collides arbitrarily late. The record recovers the exact energy $`-35/176`$ and the limiting separation including the zeros. The [single-contact result](OneGraph.md#an-observation-window-you-can-predict) also fixes the masses at known gravity and identifies the motion.
* [Burrau’s 3–4–5 triangle](../Readings.lean#L22). The bodies start at rest. [The same result holds for a box of nearby positions and velocities](../Readings.lean#L17).
* [The 36–77–85 triangle](../Readings.lean#L34). The corresponding [18-coordinate box](../Readings.lean#L29) is covered as well. In both triangle examples the pair remains separated.

## Check in Lean

After the [library build](Verification.md), save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpaceFlyoutCoulombEchoCases
open ThreeBody.Space.Tidal.LongRange
open Echo
#print Agree
#print Model
#print PeriodicFit
#check recover_energy
#check launch
#check exact_contact
#print axioms recover_energy
#print axioms exact_contact
```

This checks the recurrent collision example and the [two statements conditional on the finite calculations](../ThreeBody/SpaceFlyoutCoulombEchoCases.lean#L75). To include those calculations, complete the [Burrau build](Kernel.md#reproduction) and the [second triangle build](RightTriangle.md#reproduction). Keep both output directories. Run the following from the repository root using a new output directory.

```sh
lake build ThreeBody.SpatialSignalWeigh
lake env .local/proof-env/bin/python -B \
  checks/series/observations.py --readings \
  .local/burrau-proof .local/right-proof \
  .local/readings
lake env sh -c '
  b="$PWD/.local/burrau-proof"
  r="$PWD/.local/right-proof"
  s="$PWD/.local/readings"
  export LEAN_PATH="$s:$b:$r:$LEAN_PATH"
  leanchecker --verbose --fresh Readings
'
```

[The driver](../checks/series/observations.py) checks four observation results and [eight declarations using the completed proofs](../Readings.lean). The first four establish energy and the weighted distance pattern. The last four establish [the masses and actual limiting distances](Weigh.md). The final command replays the combined proof and its dependencies from scratch.
