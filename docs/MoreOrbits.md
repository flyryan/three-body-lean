# How many motions can look the same at a collision?

[Five motions](#five-motions-one-record) · [With the masses known](#what-we-gain-by-weighing-the-bodies) · [The last tie](#two-motions-with-the-same-three-masses) · [Lean](#check-the-proofs)

**Five different sets of masses, positions and velocities can give exactly the same first 18 numbers.** Even if we weigh all three bodies, two different motions can agree on the first 20 numbers. In both experiments the bodies start apart and the same two labels meet at the same time.

The numbers describe the moment of inertia $`I`$, a measure of how spread out the three bodies are. Around a binary collision at time $`\tau`$ we write

```math
I(\tau+u^3)=J_0+J_1u+J_2u^2+\cdots.
```

The change of clock lets us take derivatives at the collision. Order 17 means we have the exact coefficients $`J_0`$ through $`J_{17}`$. We count each motion once, allowing a change of coordinate frame, a common translation and drift, and [the other equivalences in the counting theorem](FiniteOrbits.md#what-the-graph-tells-us).

## Five motions, one record

Imagine trying to tell the five motions apart. A better instrument that reports more digits of those first 18 numbers won't help. Each number agrees exactly. The next one, $`J_{18}`$, separates all five. Here are [rounded values](../checks/research/impact_clusters.py). The proof uses exact bounds.

| Orbit | Energy | $`J_{18}`$ |
| --- | ---: | ---: |
| A | −0.50431 | 0.00085628 |
| B | −0.40455 | 0.00330037 |
| C | −0.52358 | 0.00236277 |
| D | −0.53866 | 0.00093968 |
| E | −0.46601 | 0.00344859 |

The five angular momentum magnitudes also differ. All five have size 1 and zero rate of change of size at the collision. [Their masses differ](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchMass.lean#L50) even if we reorder them or change the mass unit. The motions [exist for all real times](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxWitness.lean#L52) with the usual continuation through two-body collisions. The gravitational constant can be any one positive value shared by the five.

A [separate group of three](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchNineteen.lean#L51) agrees through order 19. Order 20 separates all three. For [either group](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchReadout.lean#L51), one exact size reading sufficiently close to the collision on either side also tells the listed motions apart. There might be other motions outside the group.

### How large could the list be?

With no mass or energy measurements, these are bounds on the largest number of distinct orbits that can fit one record. [Lean proves](../ThreeBody/SpatialTrialsWorst.lean#L59) that a physical record attains the maximum at each order from 16 on.

| Exact data through order | At least | At most |
| --- | ---: | ---: |
| 15 | [A continuum](FiniteOrbits.md#infinitely-many-motions-through-order-15) | |
| 16 or 17 | [5](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen.lean#L51) | 120 |
| 18 or 19 | [3](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchNineteen.lean#L51) | 120 |
| 20 to 25 | [2](HiddenEnergy.md) | 120 |
| 26 or higher | 1 | 120 |

The [upper bound of 120](FiniteOrbits.md#where-120-comes-from) counts possibilities that need not all be physically compatible. We don't know the exact maximum for the finite rows.

## What we gain by weighing the bodies

Supply the three masses and the gravitational constant $`G`$. We still don't know which two bodies met. We haven't measured energy or angular momentum.

* [Order 8 leaves at most two energies](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesLabels.lean#L69). The comparison even allows different collision dates.
* [Nine fixed orders](NineNumbers.md) suffice for a finite list without knowing any masses. The bound for that shorter list of measurements is 480.
* [Six fixed orders](SixNumbers.md) suffice for a finite list with the masses, gravity and a binary collision given.
* [Check whether order 15 already gives a finite list](FreeDirection.md) when the masses are unknown.
* [Order 16 leaves at most two whole orbits](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesCover.lean#L54) at the given date. For each possible energy, [at most one orbit fits](AnyContact.md).
* [Order 20 identifies the orbit for every mass triple](Twenty.md). The example below shows that 19 can fail.
* [Both alternatives have time symmetry](Reversal.md). For motions without that symmetry, 19 always works with known masses and gravity.
* [Calculate the least order from the masses](MassTest.md). For the split 41 to 59, the [three exceptions needing more than 18](ThreeRatios.md) all require irrational ratios.

Here's why there are two choices. Label the colliding pair 2 and 3. Let $`M`$ be the sum of all three masses. Compute

```math
\mu=\frac{m_1(m_2+m_3)}{M},\qquad
g=\sqrt{\frac{(GM)^2\mu^3}{J_0^3}}.
```

Write $`B=J_6-J_0g`$. The centered energy $`E`$ obeys the [quadratic equation](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesEnergy.lean#L45)

```math
81(2E-B)^2=28J_4J_8.
```

Taking a square root gives at most two answers. The [label argument](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesLabels.lean#L54) shows that we don't have to multiply that count by the three possible pairs.

## Two motions with the same three masses

[Both choices really occur](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownExact.lean#L71). The two lighter bodies have masses in the exact ratio 41 to 59. The heaviest weighs [between 59.269 and 59.270 times](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownRanges.lean#L51) as much as the lighter pair combined. The proof picks particular masses in that range. The energies are about −8.83160 and −8.87461. Their [proved difference](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownWitness.lean#L54) lies between 0.043 and 0.044.

Exactly two orbits fit this record at each order from 16 through 19. For either motion, order 20 identifies it uniquely. In ordinary time, the two graphs first pull apart [at this rate](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownDifference.lean#L52) on both sides of the collision.

```math
\lim_{s\to\tau}\frac{I_A(s)-I_B(s)}{|s-\tau|^{20/3}}=c
```

The limit is strictly between $`-0.078405894286023`$ and $`-0.078405894286022`$. For an idea of the scale, cutting the time gap by a factor of eight shrinks the leading difference by a factor of $`2^{20}`$, just over a million. This is a limit. It gives no guaranteed precision at a particular time gap.

## Check the proofs

The construction solves the matching conditions for all motions in a group at once. Lean checks boxes in [23 dimensions for five](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchFive.lean#L609), [15 for three](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchThree.lean#L287) and [six for the fixed masses](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownProof.lean#L73). The proof goes from [integer bounds to an exact root](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchPass.lean#L107) and then to [initial conditions for actual motions](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchFamily.lean#L58).

Try the [reproduction scripts](../checks/README.md#five-motions-and-a-pair-with-fixed-masses) or inspect the failures when [one column is reversed](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterControls.lean#L66) or [the last digit changes](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownControls.lean#L60). Lean checks the proof without running Python.

Save this as `Review.lean` in the [repository root](../README.md).

```lean
import ThreeBody.SpatialTrialsWorst
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries
open Program.ProofBox.Cluster
#print Event
#print Batch.Multiple
#check Batch.five_records
#check Batch.three_records
open Impact.Alternatives
#print Compatible
#check arbitrary
#print Cover
#check at_most_two
#print Known.Witness
#print Known.Ratios
#check Known.exactly_twenty
#check Program.ProofBox.Cluster.Controls.reverse_five
#check Known.Controls.changed_separation
#print Lift.Trials.Caps
#check Lift.Trials.worst
#print axioms Batch.five_records
#print axioms Batch.three_records
#print axioms at_most_two
#print axioms Known.exactly_twenty
#print axioms Lift.Trials.worst
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialTrialsWorst
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialTrialsWorst
```

[All audited declarations](AuditMoreOrbits.md) · [What the graph tells us](FiniteOrbits.md) · [With energy or angular momentum supplied](ThreeChoices.md)
