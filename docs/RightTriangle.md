# Escape from a 36–77–85 right triangle

[At-rest theorem](../RightTriangle.lean#L15) · [Nearby starts](../RightTriangle.lean#L21) · [Two escape tests](../RightTriangle.lean#L27) · [How to reproduce it](#reproduction) · [The limiting periodic motion](Kepler.md) · [Six dates and 33 turns from time 67 to 200](../forecasts/Second.md)

**Start three bodies at rest. The lightest escapes, the other two stay together, and no pair ever collides.** Lean checks this from the exact starting data. A second proof of the final escape uses a different test on the same verified state at time 67.

This example is small enough to check before attempting [Burrau’s 3–4–5 triangle](Kernel.md). It takes 410 steps in nine blocks. After the library build, one local run took about two minutes. Times vary by machine.

## The starting data

Use Newtonian gravity with $`G=1`$. The triangle has a right angle at C. The length of the side opposite each vertex equals the mass at that vertex.

| Body | Mass | Position | Velocity |
|---|---:|---|---|
| A | 36 | $`(-85/2,0,0)`$ | $`(0,0,0)`$ |
| B | 77 | $`(85/2,0,0)`$ | $`(0,0,0)`$ |
| C | 85 | $`(4633/170,2772/85,0)`$ | $`(0,0,0)`$ |

[Lean checks the side lengths](../ThreeBody/SpaceFlyoutInput.lean) and the conversion from these coordinates to the first numerical enclosure. The [same conclusion](../RightTriangle.lean#L21) holds if each of the nine starting position coordinates and nine velocity coordinates changes independently by at most $`2^{-152}`$. Masses and gravity stay fixed. The changes may move the bodies out of the original plane.

## What is proved

[The motion](../ThreeBody/SpaceFlyoutBridge.lean#L54) is unique, follows Newton’s equations for all real times and keeps all three distances at least $`1/1000`$. Put $`r=\lVert q_C-q_B\rVert`$ and let $`\rho`$ measure the distance from A to the center of mass of B and C. Whenever $`|t|\ge67`$,

```math
\begin{gathered}
\frac1{324} < r(t)<14,\\[5pt]
\rho(t)=\left\lVert q_A(t)-\frac{77 q_B(t)+85 q_C(t)}{162}\right\rVert
\ge57+4(|t|-67).
\end{gathered}
```

These bounds prove that A eventually leaves every bounded neighborhood of the other two. The pair’s separation stays bounded for all time.

In every sufficiently late interval as long as one orbit of the limiting binary, each of the three relative speeds [takes every value from 5 to 50](Speeds.md#two-checked-examples). This holds throughout the spatial box. The [combined build](Kepler.md#reproduction) checks the speed statement after the escape proof.

The escaping body also [repeatedly gets closer to a fixed companion](Reversals.md) at more than 22 units per unit time. The [exact release](../Orbits.lean#L82) and [entire spatial family](../Orbits.lean#L78) share this property.

If we knew the total mass of 198 and the gravitational constant, [the size record would identify 36 as the escaping mass and 77 and 85 as the other two](Weigh.md). The [exact release](../Readings.lean#L61) and [spatial neighborhood](../Readings.lean#L54) both meet the requirements.

The [lengths and their second derivatives at release](../ThreeBody/SpatialWeighRelease.lean#L51) also [identify all three masses](SixReadings.md#run-the-solver-in-lean) with gravity fixed at one. This uses six numbers and no total mass.

## How the calculation ends

* **Through time 67**, the [first and last boxes](../ThreeBody/SpaceFlyoutTriple.lean#L30) and every intermediate step are part of the proof. The [join rule](../ThreeBody/SpaceFlyoutTriple.lean) requires matching boxes. Error bounds cover the continuous motion between the endpoints.
* **After time 67**, the [total-energy test](../ThreeBody/SpaceFlyoutPythagorean.lean) gives the bounds above. The [second proof](../RightTriangle.lean#L27) checks the pair’s own energy and the full angular momentum with $`L=14`$, $`v=23/6`$ and $`j=1`$. Lean also verifies the [original work allowance](../ThreeBody/SpaceFlyoutCompare.lean#L50) from [Lemma 6](Escape.md#comparison-with-lemma-6). The two arguments share the same finite calculation.
* **Before time zero**, reversing every velocity keeps the allowed starting data inside the same box. [Time reversal](../ThreeBody/SpaceFlyoutBridge.lean#L66) gives the result in the other direction. Perturbed solutions need not be symmetric.

A [test with six fixed comparisons](Detection.md#two-right-triangles) needs more time. Lean proves that [it fails at time 67 and succeeds at every time from 162 onward](../Observations.lean#L38). The two proofs at time 67 use more information about the system to choose their bounds.

The [September certificate table](https://github.com/oklo/pythagorean-burrau/blob/master/docs/SMALL_TRIPLE_CERTIFICATES.md#L24) already records this triple at $`u=2/9`$. Its purpose was to decide nonperiodicity. This build generates a new enclosure from the starting coordinates. It uses no numbers from the earlier trajectory logs. See [the difference in the conclusions](Escape.md#comparison-with-lemma-6).

## Reproduction

Use [the pinned Lean environment and mathlib cache](Verification.md#run-from-source), Python 3.12, a C++17 compiler, GMP with C++ headers and `pkg-config`. Run from the repository root. If you already have the Python environment and executable from [Burrau’s proof](Kernel.md#reproduction), reuse those two items.

```sh
lake build ThreeBody.SpaceFlyoutCompare
mkdir -p .local
python3.12 -m venv .local/proof-env
.local/proof-env/bin/python -m pip install python-flint==0.9.0
c++ -std=c++17 -O3 -Wall -Wextra -Werror -isystem "$(pkg-config --variable=includedir gmpxx)" checks/series/newton_jets.cpp -o .local/newton_jets $(pkg-config --libs gmpxx)
lake env .local/proof-env/bin/python -B checks/series/right_triangle.py .local/right-proof --jobs 2
lake env .local/proof-env/bin/python -B checks/series/burrau_controls.py .local/right-proof --right
```

The [driver](../checks/series/right_triangle.py) requires a new output directory. It generates the proposed steps, checks each by `decide +kernel`, replays each block and their join, then checks and replays [RightTriangle.lean](../RightTriangle.lean). This additional build supplies the `RightProof.Complete` import. Look for `Verified and replayed 410 steps, 9 blocks and the all-time theorem`. The [control run](../checks/series/burrau_controls.py) tests a valid step and twelve deliberate errors on temporary copies.

Inspect `.local/right-proof/logs/audit.log`. The four results `checked`, `at_rest`, `spatial_perturbations` and `two_checks` use only `propext`, `Classical.choice` and `Quot.sound`. For an additional replay from an empty kernel, run

```sh
lake env sh -c 'LEAN_PATH="$PWD/.local/right-proof:$LEAN_PATH" leanchecker --verbose --fresh RightTriangle'
```

[Library proof index](AuditDeparture.md) · [How to check the assumptions](Verification.md)
