# Checking the two forecasts

[Results](README.md) · [Build instructions](README.md#reproduction) · [Estimate](Estimate.md) · [3–4–5](Burrau.md) · [36–77–85](Second.md)

There are three distinct checks here. **Lean proves the distance bounds and counts.** The Python scripts check finite inequalities given the endpoint and analytic estimates. The floating-point simulations follow individual trajectories and look for disagreements. Neither set of optional tests provides premises to Lean.

## What the kernel verifies

The two inputs are the [3,896 steps from rest to time 72](../docs/Kernel.md) and the [410 steps from rest to time 67](../docs/RightTriangle.md). Each proof also covers the stated initial perturbations. The forecasts use the ordinary dynamics and bounds on all subsequent times. They do not read any later positions.

* For 3–4–5 we need more endpoint precision than the original escape theorem states. [The generator](ephem_tile.py) proposes a box at 72 by reading the last position polynomial. The build compares the proposed definitions and proof sources byte for byte with the checked-in versions. Lean checks [the last eight steps](EphemTightBlock.lean) by kernel reduction, [joins](EphemTightJoin.lean) them to the original first 81 blocks and [proves the distance bounds](EphemResult.lean). A separate [crossing argument](Drive/Count.lean) gives [all 2,158 turns](DriveResult.lean) in each time direction.
* For 36–77–85 the existing endpoint enclosure at 67 suffices. The [proof](BravoResult.lean) gives all six distance tests and 33 turns in each direction. [The count](Bravo/Rows.lean) covers the two partial cells at the ends as well as the full interior cells.
* A separate [comparison](EphemCases.lean) excludes the particular sufficient conditions in [the earlier test](Estimate.md#direct-test). That comparison concerns the surviving pair in the two examples.

[Run the build](README.md#reproduction) with the repository's pinned Lean 4.36.0 toolchain. The three lists contain [33](Ephem.list), [14](Drive.list) and [19](Bravo.list) proof modules. Inspect [the statements](EphemAudit.lean), [the first count](DriveAudit.lean) and [the second count](BravoAudit.lean). The [axiom audit](BravoInspect.lean) covers all 66 modules. It found 802 constants including 577 theorems and only propositional extensionality, classical choice and quotient soundness. The [source inventory](Sources.sha256) covers the code and build lists here. It does not cover mathlib, the generated trajectory directories or the optional output files.

A separate AI-assisted review rebuilt the forecast sources, checked the statements against the two initial configurations and their 18-coordinate boxes, and replayed the combined result with `leanchecker --fresh`. The main and independent checks both used already built trajectory proofs. Fresh replay rechecks the imported proof declarations. Regenerating the two trajectory proofs from their starting data is a separate, longer check in the linked instructions. These checks do not constitute human peer review.

## Optional arithmetic tests

Run these from the repository root with Python 3.12 or later. They use the standard library.

```sh
cd forecasts
python3 -IB ephem_check.py
python3 -IB bravo_check.py ../ThreeBody/SpaceFlyoutTriple.lean
```

The [first test](ephem_check.py) reads the rational enclosure at 72, checks the launch comparisons and bounds the separation by subdividing the possible angle. It also rejects three deliberately mismatched dates and distances. The [second test](bravo_check.py) checks the input at 67, the six selected dates and the 33 turning windows. Some intermediate lower bounds are negative because an interval for the cosine extends above one. For positive distance we use the separate permanent lower bound. See [3–4–5 output](results/ephem.txt) and [36–77–85 output](results/bravo.txt).

## Optional trajectory tests

From `forecasts/` use Bash and a C++17 compiler. Set `CXX` if the compiler is not `c++`.

```sh
bash ephem_orbit.sh
bash drive_orbit.sh
bash bravo_orbit.sh
```

These simulations start at the centers of the endpoint boxes. A box center need not be the exact state of a trajectory from rest. The tests deliberately integrate the later motion, which the proof skips.

| Calculation | What we saw in one run |
|---|---|
| [3–4–5 distances](ephem_orbit.cpp) · [output](results/ephem-orbit.txt) | Five step sizes. At time 1,000 the finest run gave about 0.7431. |
| [3–4–5 turns](drive_orbit.cpp) · [output](results/drive-orbit.txt) | Three meshes, each with 1,079 minima and 1,079 maxima. The largest observed timing difference from the formula was under 0.0052. |
| [36–77–85 turns](bravo_orbit.cpp) · [output](results/bravo-orbit.txt) | All three meshes and six changes to the endpoint state gave 17 minima and 16 maxima. |

The two turn tests also reject deliberate changes to the event data. Floating-point results can vary by machine. The rigorous timing allowances are 0.024 and 1.21, respectively. A smaller discrepancy in a simulation cannot tighten those guarantees.
