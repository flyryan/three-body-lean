# Can one snapshot tell you how the bodies got there?

[Project](../README.md) · [Known energy](../ThreeBody/InteriorUnique.lean#L67) · [Known time](../ThreeBody/DatedSnapshot.lean#L48) · [At a collision](../ThreeBody/DatedCollision.lean#L47) · [Limits from flat starts](LineupBoundary.md) · [Reproduce the example](../checks/verify_snapshot.py)

Someone held three bodies still and let them go together. You have one picture taken **before the first time they line up**. It tells you the three labeled positions, including depth and scale. You know the masses and the strength of gravity. You have no velocity measurements.

**One more number is enough.** Either the time since release or the total energy determines the starting positions, the entire fall so far and the velocity of each body in the picture. Any positive time works. Different choices give different histories.

The rest condition is essential. This result does not reconstruct arbitrary moving bodies from one frame. It assumes Newtonian gravity, positive masses, no external forces and a frame in which all three were at rest together. It applies in the plane and in three dimensions.

## The same photograph, two histories

Take masses 3, 2 and 1 at $`(0,0), (3,0), (3,4)`$, respectively, with $`G=1`$. Their distances are 3, 4 and 5. Both pictures below have the same scale and exactly the same observed positions. The open circles show two different starting triangles.

![Two calculated falls to the same right triangle. The nine-unit fall starts farther away.](data/right-triangle.svg)

The magnitude of the gravitational potential energy in the picture is $`U=6/3+2/4+3/5=31/10`$. Total energy is kinetic energy minus $`U`$.

| What else you know | What Lean proves | Numerical reconstruction |
| --- | --- | --- |
| [Energy is −2](../ThreeBody/SnapshotExample.lean#L66) | One history. The fall takes less than 9 time units. Kinetic energy in the picture is exactly 1.1. | Elapsed time ≈ 4.071720111 |
| [Elapsed time is 9](../ThreeBody/SnapshotExample.lean#L79) | One history. Energy lies strictly between −2 and −1/8. Kinetic energy lies strictly between 1.1 and 2.975. | Energy ≈ −1.345499662 |

So the two labels cannot both apply to one fall. The mass of 3 illustrates the difference. In the shorter fall it starts near $`(-0.88035,-0.13249)`$ and arrives at the origin with velocity about $`(0.51429,0.07464)`$. In the longer one it starts near $`(-2.05559,-0.32865)`$ and arrives faster, with velocity about $`(0.63780,0.09586)`$.

To reproduce the estimates, run this from the repository root with Python 3.10 or newer.

```sh
python3 -B checks/verify_snapshot.py
```

The [calculation](../checks/verify_snapshot.py) adjusts a trial triangle until the three final lengths match. It then rotates and translates the start into the observed coordinate system and replays the motion using [all three Cartesian positions and decimal arithmetic](../checks/verify_expanding.py). Both integrations use fourth-order Runge–Kutta. The finest runs used 2,048 steps for the inverse calculation and 4,096 steps for the replay. The largest coordinate discrepancy was below $`4\times 10^{-13}`$ in these runs. That residual measures the agreement of the two calculations. It gives no rigorous error bar on a reconstructed velocity. The figure and decimal estimates are numerical. The proofs are independent of them.

## What happens if the picture shows a line?

Now take the picture at the **first** alignment. Keep the body labels and distances. The orientation of the old triangle around that line is lost. At a binary collision even the direction of separation of the colliding pair is absent.

| Observation | Which positive times work? | What is unique? |
| --- | --- | --- |
| Triangle | [Every time](../ThreeBody/DatedSnapshot.lean#L48) | All positions and velocities through the observation in the given coordinates |
| Two or three bodies coincide | [Every time](../ThreeBody/DatedCollision.lean#L47) | The starting triangle and the whole motion up to one rigid transformation |
| Three distinct points on a line | [Every time strictly above one positive limit](../ThreeBody/DelaySufficient.lean#L63) | The same uniqueness whenever the time is attainable |

At a collision the [statement](../ThreeBody/DatedLine.lean#L27) includes positions at impact and velocities strictly before it. There is no prescription for what happens afterward. Among lineups, [collisions are exactly the targets attainable at every positive time](../ThreeBody/DatedCollision.lean#L63). For three distinct points, the lower time limit is [continuous in all three distances](../ThreeBody/LineDelay.lean#L68).

### How energy changes with the clock

For fixed noncollinear positions $`Q`$, let $`U(Q)=G\sum_{i<j} m_i m_j/r_{ij}`$. At release the kinetic energy is zero. At the picture it is strictly positive. The total energy $`E`$ satisfies

```math
-U(Q) < E<0.
```

[Lean checks both directions](../ThreeBody/TimeEnergy.lean#L24). Every energy in that interval occurs exactly once as the elapsed time runs from zero to infinity. The correspondence is strictly increasing and continuous in both directions. A longer fall to the same triangle has more kinetic energy there. For a fixed collision the [corresponding interval](../ThreeBody/TimeEnergy.lean#L56) is every negative energy. Energy in that statement is evaluated before impact. For three separate bodies in a line, the [lower energy limit](ArrivalTimes.md#where-the-limits-come-from) lies strictly between $`-U(Q)`$ and 0. A [single Lean theorem](../ThreeBody/LineSchedule.lean#L85) gives the complete time and energy correspondence for all three cases.

At fixed energy a noncollinear observation also has a [continuous inverse in distances](../ThreeBody/SampleInverse.lean#L39). Nearby measurements give nearby release lengths and elapsed times. This qualitative result does not specify how many digits a particular calculation needs.

## How the proof gets existence

Uniqueness alone would leave open whether a given triangle has any past of the required kind. The difficult step is to prove that none of the eligible triangles are missed.

1. **Fix the energy.** Write $`E=-h`$. Each possible starting shape has exactly one scale at which $`U=h`$. Follow its fall to first alignment. The [three distances](../ThreeBody/ReleaseSample.lean#L65) vary continuously with the starting shape and the fraction of the fall completed.
2. **Stop each fall at the size of the photograph.** Size here means the moment of inertia about the center of mass, $`I=\sum_{i<j}m_i m_j r_{ij}^2/\sum_i m_i`$. It [decreases strictly](../ThreeBody/ReleaseSlice.lean#L37) up to alignment. Consider starts whose final size lies below the chosen level. For this part of the proof only, keep a start already at or below the level in its initial shape. This [extension](../ThreeBody/SliceShape.lean#L44) joins the moving cases continuously.
3. **Show every shape occurs.** The resulting map is [one-to-one](../ThreeBody/SliceShape.lean#L68). Its image is [open](../ThreeBody/SliceOpen.lean#L77) by a planar topology argument and [closed](../ThreeBody/SliceClosed.lean#L75) because a convergent sequence of genuine target shapes has a convergent subsequence of eligible starts. The shape space is connected. A nonempty subset with both properties [is the whole space](../ThreeBody/SliceCover.lean#L28). The inequality $`h<U(Q)`$ puts the desired observation in the moving part.
4. **Put the triangle back in space.** The [velocity argument](../ThreeBody/InteriorVelocity.lean#L54) eliminates the apparent freedom to rotate the motion while fixing all three observed points. Newtonian uniqueness backward from that ordinary state fixes the [entire past](../ThreeBody/InteriorUnique.lean#L58).
5. **Trade energy for time.** Solve at a reference energy while changing the scale of the target. Multiplying lengths by $`a>0`$ multiplies times by $`a\sqrt a`$. Lean checks this [in Newton's equations](../ThreeBody/ScaleGravity.lean#L38). At one end the target itself is a release from rest. At the other end even a [short motion](../ThreeBody/SmallTarget.lean#L25) cannot carry a reference release arbitrarily close to total collapse. [Continuity supplies the desired time](../ThreeBody/ScaleClock.lean#L28). The [comparison theorem](../ThreeBody/BrakeInverse.lean#L33) gives uniqueness.

The fixed-energy existence question has a substantial history. See [Montgomery on brake orbits](https://rcd.ics.org.ru/S1560354723520027/) and [Moeckel, Montgomery and Venturelli on first alignments](https://arxiv.org/pdf/1109.1089#page=3). The precise scope of the statements here is in the Lean declarations. Priority and interpretation need independent review.
