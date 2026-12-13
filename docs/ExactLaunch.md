# Test a launch with exact numbers

[Project](../README.md) · [Starting data](StartingData.md) · [Why the shape matters](ShapeRate.md) · [Which way the sides turn](Turning.md) · [Lean proofs](ProofIndex.md#14-exact-launch-tests-and-counts)

Give the program a triangle and three velocities. It answers two questions.

1. **Will these velocities work?** It can confirm a direct collapse, rule out a direct collapse, rule out triple collision altogether within the model, or leave the question open.
2. **How many choices of velocities would work at this energy?** This count covers direct collapse. You can also choose an energy without providing velocities.

A **direct** collapse brings the three bodies together without first lining up. All counts hold the velocity of the center of mass fixed. The count includes velocities with irrational coordinates.

## Run the examples

In a [checkout with Lean installed](Verification.md), run these commands from the project root. The first command builds the proofs. Skip it if you have already run `./verify.sh`.

```sh
lake build ThreeBody
lake env lean --run RunLaunch.lean
```

The first example uses masses 17, 26 and 41. **All three sides shorten** and the triangle becomes more equilateral. [Its shape changes too slowly](ShapeRate.md) for direct collapse. Lean also proves that [exactly two other launches](../ThreeBody/ExactExamples.lean#L29) work at precisely this energy.

```text
Given velocities    direct collapse excluded (shape improves too slowly)
Centered energy     negative
Direct launches     exactly two at this energy
```

Double each velocity. The shape [still changes too slowly](../ThreeBody/SpeedInterval.lean#L16). Double them once more and the speed tests pass. This time the program spots a different problem. One side needs to turn, and it doesn’t. Lean rules out [every possible speed along those same velocity directions](Turning.md#can-we-fix-the-launch-by-changing-the-speed).

To see what remains open, try the following two launches. Each starts with the same 3–4–5 triangle and three equal masses. The final four numbers give the velocities of the second and third bodies.

```sh
lake env lean --run RunLaunch.lean test 2 1 1 1 1 \
  0 0  3 0  0 4  0 0  0 -1/10  3/40 -2/5
lake env lean --run RunLaunch.lean test 2 1 1 1 1 \
  0 0  3 0  0 4  0 0  0 1/10  9/40 -2/5
```

The first launch [turns a side the wrong way](../ThreeBody/TurnExamples.lean#L46). The second [passes every test](../ThreeBody/TurnExamples.lean#L57). At least two launches work at the second energy. Whether this particular launch is one of them remains undecided.

## Enter a triangle

Use integers or fractions such as `-3/7`. The dimension comes first, followed by three positive masses and the positive gravitational constant. Then give the coordinates of each point, one body at a time.

```text
test  N m1 m2 m3 G  q1 q2 q3  v1 v2 v3
count N m1 m2 m3 G  q1 q2 q3  energy
```

Each `q` and `v` takes `N` numbers. The program returns `outside domain` if the three points lie on a line or two points coincide.

For the example above, the positions are $`(0,0)`$, $`(1,0)`$ and $`(3/5,7/10)`$. The final six numbers are the velocities.

```sh
lake env lean --run RunLaunch.lean test 2 17 26 41 1/378 \
  0 0  1 0  3/5 7/10 \
  0 0  -7459/15000 -287/60000  -2263/7500 -10409/30000
```

To count launches at energy $`-35/8`$, run

```sh
lake env lean --run RunLaunch.lean count 2 17 26 41 1/378 \
  0 0  1 0  3/5 7/10  -35/8
```

Here is the [kernel-checked table](../ThreeBody/ExactExamples.lean#L40) for this triangle. Each row changes only the target energy.

| Centered energy | Direct launches |
| ---: | --- |
| $`-27/4`$ | None |
| $`-20/3`$ | Undecided |
| $`-19/3`$ | At least two |
| $`-35/8`$ | Exactly two |
| $`0`$ | Exactly one |

In three dimensions, try a triangle that starts by expanding. The energy is negative and the bodies turn around. They [collapse directly](../ThreeBody/ExactExamples.lean#L57).

```sh
lake env lean --run RunLaunch.lean test 3 1 2 5 1 \
  0 0 0  1 1 0  1 0 1 \
  0 0 0  2 2 0  2 0 2
```

## How to interpret a verdict

| Output | What Lean proves |
| --- | --- |
| `direct collapse` | A Newtonian solution with these initial data reaches triple collision before any lineup. |
| `direct collapse excluded` | These velocities cannot give that outcome. A later collision after a lineup remains a separate question. |
| `triple collision excluded` | Even allowing earlier lineups and the [specified continuations through two-body collisions](../ThreeBody/TotalApproach.lean#L30), no such triple collision is possible. |
| `undecided` | The data passed the exclusion tests. There is no conclusion about the proposed launch. |

The [velocity test is complete](../ThreeBody/Assess.lean#L34) for direct collapse whenever the triangle starts equilateral or the relative velocities are all proportional to the corresponding relative positions by a common factor. In the equilateral case with nonnegative energy, it [also decides the broader question](../ThreeBody/ExactRadial.lean#L67).

An [exact description](../ThreeBody/Assess.lean#L25) of the undecided cases includes the stronger bound on [shape change](ShapeRate.md#when-the-speed-test-gets-stronger) and the [turning test](Turning.md) in all six labelings.

The [count rule](../ThreeBody/CountDecision.lean#L69) uses a conservative cutoff of $`0.82`$ in the [two-launch theorem](TwoLaunches.md). For a triangle with unequal sides, the count can remain undecided strictly between the energy of relative rest and $`-\kappa/\sqrt I`$. At some energies it establishes a lower bound of two without ruling out additional launches.

## An exact boundary

At zero or positive energy, triple collision requires [enough inward speed](StartingData.md). With the notation from that guide, this means $`d>0`$ and

```math
d^2 \ge 2eI+2\kappa\sqrt I .
```

**Equality forces an equilateral start and a common inward rate.** Along any candidate approach the right side minus the left side increases or stays constant and cannot exceed zero. If it starts at zero, it stays there. The [derivative calculation](../ThreeBody/RadialEquality.lean#L21) forces the gravitational binding energy to be as small as possible at the given size. [Only an equilateral triangle attains that minimum](../ThreeBody/BindingGap.lean#L69). The [full conclusion](../ThreeBody/RadialEquality.lean#L65) applies even with the permitted earlier collisions.

Here is a 3–4–5 triangle exactly on the boundary. Its angular momentum is zero and it starts by shrinking. The program [rules out triple collision](../ThreeBody/ExactExamples.lean#L93).

```sh
lake env lean --run RunLaunch.lean test 2 1 9 7 60795/316 \
  0 0  3 0  3 4 \
  0 0  -30 7  -30 -49
```

Change gravity by $`10^{-36}`$ in either direction. The three values round to the same double-precision number. Lean [checks all three signs](../ThreeBody/ExactExamples.lean#L102) of $`2e-d^2/I+2\kappa/\sqrt I`$ by exact arithmetic. The sign alone need not settle the collision question.

## What the proof covers

[The arithmetic](../ThreeBody/ExactSign.lean#L30) compares a rational number plus four signed square roots with zero. It checks signs before squaring, so equality and repeated roots are allowed. A [further comparison](../ThreeBody/MixedRoots.lean#L17) handles the product of two roots in the stronger shape bound. [The energy proof](../ThreeBody/ExactEnergy.lean#L26) connects these comparisons to the real-valued energy in Newton’s equations. There is no numerical integration in either test.

Lean checks [every outcome of the velocity function](../ThreeBody/Assess.lean#L16), [the count at the supplied velocities’ energy](../ThreeBody/ExactCount.lean#L21) and [the count at a rational target](../ThreeBody/ExactCount.lean#L79). The [energy examples](../ThreeBody/ExactExamples.lean) and [turning examples](../ThreeBody/TurnExamples.lean) use `decide +kernel`, so their exact inputs and outputs can be checked independently of a run of the program.

[The command-line interface](../RunLaunch.lean) parses numbers and prints the results. The [interface tests](../checks/verify_launch.py) check parsing and output separately. Run them with `python3 checks/verify_launch.py` after the build. The theorems start with the rational numbers as Lean values. If a measurement has been rounded, the answer concerns the numbers entered. Nearby true values may have a different outcome.
