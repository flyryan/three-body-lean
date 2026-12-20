# Verifying the one-orbit theorems

[Paper](paper/Ordinary.pdf) · [Main statements](README.md) · [Source inventory](lean/Sources.sha256) · [Verification record](checks.json)

## What the formal statements say

All declarations below have the prefix `Three.` and quantify over arbitrary positive masses and gravity. They use ordinary Newtonian motion on a collision-free open interval in the center-of-mass frame. The [motion definition](lean/proof/OrbitCoordinates.lean) requires both Newton equations throughout the interval. The physical conclusions include the existence of such a motion through the state.

| Read this declaration | What to check |
| --- | --- |
| [LevelCriterion.ordinary](lean/proof/LevelCriterionFinal.lean) | One arc with the full spatial Cartesian ideal exists exactly at nonzero angular momentum. |
| [EveryLevel.Physical and prescribe](lean/proof/EveryLevelFinal.lean) | A single state works on every arc through it, for every real energy and every nonzero angular vector. |
| [PlanarAll.Physical, prescribed and choose](lean/proof/PlanarAllFinal.lean) | A fixed plane permits zero angular momentum too. The comparison includes positions, velocities and the positive distance variables. |
| [LevelChart.lift](lean/proof/LevelChartSpace.lean) and [PlaneRead.lift](lean/proof/PlaneReadImage.lean) | A lift requires nonzero triangular area and nonzero radial rate on the second edge. |
| [LevelChart.widespread](lean/proof/LevelChartFinal.lean) and [PlaneRead.widespread](lean/proof/PlaneReadZero.lean) | The full-measure and dense intersection statements are about the readings. They apply to every qualifying lift. |
| [LevelList.physical and minimum](lean/proof/LevelListFinal.lean), [PlanarAll.derivatives and minimum](lean/proof/PlanarAllDerivatives.lean) | Reading number one is the value. The lower bound requires linear independence on the target. |
| [LevelRatio.no_integral](lean/proof/LevelRatioFinal.lean) and [PlaneRatio.no_integral](lean/proof/PlaneRatioFinal.lean) | A quotient conserved on its domain has one constant value on the specified level. The denominator must be nonzero somewhere. |
| [PlaneGap.strict](lean/proof/PlaneGapAll.lean) and [PlaneGap.common](lean/proof/PlaneGapFinal.lean) | In twelve relative coordinates the planar level has height six. One common additional identity along the motions forces height at least eight. |
| [LevelCriterion.exceptions](lean/proof/LevelCriterionFinal.lean) | The countable covering is exact on spatial levels with nonzero angular vector. |

## Rebuild and replay

Use Git, Bash, an SHA-256 utility and the Lean toolchain manager elan. The first run requires access to the pinned Lean and Mathlib dependencies. The package uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
cd lean
lake exe cache get
lake env bash verify.sh > verification.log 2>&1
tail -n 8 verification.log
```

Check that the driver exits successfully and prints `Compilation, axiom scan and fresh replay passed.` The full build takes substantial time and disk space. It verifies [source hashes](lean/Sources.sha256), compiles [1,840 ordered modules](lean/modules.txt) with warnings treated as errors and runs the [axiom audit](lean/proof/Scan.lean). It finishes with `leanchecker --fresh --verbose PlanarAllAudit`. Each invocation writes a new directory under `lean/.work/` and prints its path in the log.

The 1,840 modules include 153 diagnostic files with statement and axiom queries. The separate scan covers all 1,687 mathematical modules. Its expected count is 18,200 declarations, including 14,423 theorems. These counts include supporting lemmas. The only permitted axioms are propositional extensionality, classical choice and the quotient axiom. The scan and displays supply no mathematical assumptions.

For a separate optional check, install compatible versions of `leanexport` and `nanoda_bin` on the command path. Set `NANODA=1` before the driver command to export the [named declarations](lean/roots.txt) with dependencies under the [supplied configuration](lean/nanoda.json). This needs additional disk space. Neither executable is required for the Lean proof.

## Separate tests

From the directory containing this guide, use Python 3 with its standard library.

```sh
python3 -IB checks/every_level.py
python3 -IB checks/planar_all.py
python3 -IB checks/level_criterion.py
```

* [Spatial quadratics](checks/every_level.py) test 18 rational starts across all three signs of energy. The spatial examples attain rank 88 out of 91 through order 87 in two prime fields. Planar controls fail the spatial rank test.
* [Planar cubics](checks/planar_all.py) attain rank 156 out of 165 through order 155. Removing the last row lowers the rank to 155. The collinear controls reach only 35.
* [Collinear configurations](checks/level_criterion.py) compare 495 pairs with the same positions, energy and angular momentum, including 45 at zero angular momentum. The velocities distinguish the examples.

The first two scripts share a [Taylor recurrence](checks/launch_window.py). The tests follow the initial-equation idea in Stefan Ernst's [R20a, sections 2 and 6](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/research/R20a-jet.md) and [R24, sections 7 and 8](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/research/R24.md). The implementation is independent. The finite tests help check the interpretation of theorems and contribute no inputs to Lean.

## Rebuild the guide

With Tectonic 0.17.0, Bash and Poppler installed, run the following commands. Tectonic may fetch missing fonts and packages on the first run.

```sh
bash paper/source/build.sh "$PWD/paper/build"
cmp paper/Ordinary.pdf paper/build/Ordinary.pdf
```

The build uses a fixed timestamp and deterministic mode. Different font bundles or versions can change the bytes. The verification record identifies the tested PDF.
