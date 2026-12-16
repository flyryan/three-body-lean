# How many size readings are enough?

[The answer](#choosing-when-to-measure) · [Why the counts are sharp](#where-one-reading-fails) · [Three orbits at a collision](#three-orbits-fit-the-same-collision-record) · [Proofs](#check-the-proofs)

Suppose three bodies are moving under gravity and you have a short list of possible motions. You can measure how spread out the system is, with a known margin of error. How much would you give up by taking just two readings instead of watching continuously?

**For a sufficiently short interval you can keep every decision you could guarantee from continuous observation.** Sometimes both readings are necessary. If you must schedule the readings before you know the instrument's accuracy, the worst case takes three. [Lean proves both minimum counts](../ThreeBody/SpatialWindowSharpBudget.lean#L139).

## Choosing when to measure

The list of predictions can be any fixed finite size. Pick a time $`t`$ shared by all the motions. The interval runs from $`t-\delta`$ to $`t+\delta`$ and may include a binary collision at its center. A reading gives the moment of inertia about the center of mass, with an absolute error at most $`\varepsilon`$. The error can change from one reading to the next.

| What you know before choosing the dates | Sufficient dates |
| --- | --- |
| [The error bound](../ThreeBody/SpatialWindowChoice.lean#L103) | Either the center alone or both endpoints |
| [The same dates must work for every error bound](../ThreeBody/SpatialWindowDecision.lean#L50) | Both endpoints and the center |
| [All candidates agree at the center](../ThreeBody/SpatialWindowList.lean#L94) | Both endpoints at every accuracy |
| [Just two candidates](../ThreeBody/SpatialWindowDecision.lean#L62) | One of the three dates, chosen for that pair |
| [Symmetric graphs with a common central value](../ThreeBody/SpatialWindowSymmetry.lean#L74) | The right endpoint alone |

The interval may have to be very short. How short depends on the list, and the proof gives no usable time cutoff. In [one case we can dispense with the list](FiniteOrbits.md#one-more-size-reading). If we know the exact size coefficients through order 16 at a binary collision, the endpoints suffice for all compatible motions.

### What does it mean to keep every decision?

If continuous observation guarantees an answer, the selected dates guarantee an answer meeting the same requirements. For example, they could identify the motion, estimate its energy to within a tolerance, or decide whether one body escapes. If some alternatives are too close to distinguish even with the full graph, the same ambiguity remains.

Two predictions can produce the same observed reading at a date precisely when they differ by at most $`2\varepsilon`$ there. The [key test](../ThreeBody/SpatialWindowTransfer.lean#L49) checks that every pair still compatible at the chosen dates stays compatible over the whole interval.

Why is testing pairs enough? Imagine filling in a missing observation. Every candidate that fits the readings gives an interval of possible values at the missing date. Since every two intervals overlap, they all share a value. This gives a [common completion](../ThreeBody/SpatialWindowTransfer.lean#L56) that preserves exactly the same candidates. The [decision rule](../ThreeBody/SpatialWindowTransfer.lean#L103) can then use that completion.

### Why the center and the endpoints?

The [largest absolute difference](../ThreeBody/SpatialWindowCapture.lean#L69) between any pair occurs at one of these three dates on all sufficiently short windows. To see why, square the difference and look at each side of the central date. In the [slowed clock](AllOrders.md) the function is analytic. Unless it is constant, the first nonzero term of the derivative fixes its sign on each side close to the center. A finite list lets us shorten the interval enough for all pairs at once.

If the error bound is known, first test whether the center preserves every distinction. If it misses a pair that the full interval can separate, take the two endpoints. They recover that distinction. They also keep every pair already separated at the center. The latter pairs have strictly larger central gaps than the missed pair, and [this ordering persists](../ThreeBody/SpatialWindowChoice.lean#L55) over short enough intervals.

## Where one reading fails

Take three unit masses on a line with gravity constant one. The first three alternatives share their starting positions. The velocities are in the same body order as the positions.

| Motion | Positions | Velocities |
| --- | --- | --- |
| A | 0, 1, −1 | 3, 0, 0 |
| B | 0, 1, −1 | 0, 2, −2 |
| C | 0, 1, −1 | 0, −2, 2 |
| D | 0, 2, −2 | 0, 0, 0 |

For A, B and C the initial size is 2. Their initial slopes are 0, 8 and −8. [Lean computes their second derivatives](../ThreeBody/SpatialWindowSharpStarts.lean#L95) as 7, 11 and 11.

Center the window at zero and allow an error of $`4\delta`$. To distinguish two predictions we need a gap strictly above $`8\delta`$. Just to the right of zero, B pulls away from A fast enough to clear that threshold at the endpoint. C stays too close to A throughout that half of the interval. To the left, their roles reverse.

**[Every single date fails](../ThreeBody/SpatialWindowSharpTwo.lean#L94) to distinguish A, B and C at that accuracy.** The endpoints together succeed. No collision occurs in these short windows.

Add motion D. Its size starts at 8, and its gap from A is greatest at the center alone. A schedule that must work for every error tolerance and every decision now [has to include the center and both endpoints](../ThreeBody/SpatialWindowSharpThree.lean#L83). Omitting any one of them makes some distinction impossible at an appropriate accuracy.

## Three orbits fit the same collision record

Here the starting motions themselves are in question. Suppose we know the time $`\tau`$ and identity of the first colliding pair, the gravity constant and the Taylor coefficients of $`I(\tau+u^3)`$ through order 17. Suppose we also know **either** total energy **or** the full angular momentum vector.

[Lean gives two separate examples](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioExact.lean#L65), one for each choice. In each example at least three orbits fit. The three largest mass fractions are below 59%, between 59% and 62%, and above 70%, respectively. Relabeling or rescaling cannot turn one mass triple into another.

The motions start with separate bodies and continue for all time under [binary regularization](Spatial.md). They have negative energy, nonzero angular momentum, unit size at contact and zero slope there. Two of the three even share both conserved quantities. The third shares only the one we specified. The [upper bound of four](TwoOrbits.md#how-many-orbits-fit) still applies when one quantity is given. We do not know whether a fourth can fit.

Order 18 separates all three in each example. In ordinary time the gaps grow like the sixth power of the time from collision. All odd coefficients vanish, so each size graph is symmetric about contact locally. For these three known alternatives [a single reading after the collision suffices](../ThreeBody/SpatialWindowCases.lean#L64) whenever continuous observation on the short window would work.

In the proof the sizes are ordered $`v<u<w`$ near the collision on both sides. The closest two predictions are $`u`$ and $`w`$. To identify which of the three is correct [the exact test](../ThreeBody/SpatialWindowTrio.lean#L97) is

```math
2\varepsilon < I_w(\tau+\delta)-I_u(\tau+\delta).
```

At equality the two error intervals touch and a guaranteed identification is impossible. This conclusion concerns the three displayed alternatives. It does not exclude other motions matching the order-17 data.

## Check the proofs

After [setup](Verification.md), build the module from the repository root. Save the Lean block below as `Review.lean` before running the second command. The last command replays the imported proofs too.

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialWindowSharpBudget
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialWindowSharpBudget
```

```lean
import
  ThreeBody.SpatialWindowSharpBudget
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries
open Program.ProofBox.Cluster
#print Event
#print Trio.Record
#check Trio.three_records
#check Trio.seventeen
open Lift.Measurement
#print Task
#print Enough
#check Enough.extend
#check Enough.same_tasks
#check finite_list
#check list_decision
#check one_date
#check at_most_two
#check identify_iff
#check forward
#print Three
#check three_cases
#print Sharp.Schedule
#print Sharp.Budget
#check Sharp.two_needed
#check Sharp.three_needed
#check Sharp.optimal
#print axioms Sharp.optimal
#print axioms Trio.three_records
#print axioms list_decision
#print axioms at_most_two
#print axioms three_cases
```

The [fifteen equations](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioSystem.lean#L69) and the [interval proof](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioDigits.lean#L76) use the [same contraction argument](LongMatch.md#how-the-examples-are-certified) as the two-orbit examples. Both the [equal-energy](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioSameEnergy.lean#L261) and [equal-angular-momentum](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterTrioSameSpin.lean#L261) certificates are checked by Lean. The [optional Python check](../checks/README.md#three-alternatives-at-a-collision) regenerates them. See the [axiom report](AuditThreeChoices.md) for the full list of declarations.
