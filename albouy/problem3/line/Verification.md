# Checking the collinear classification

[Paper](paper/Collinear.pdf) · [Plain-language summary](README.md) · [Source hashes](lean/Sources.sha256) · [Check record](checks.json)

## From a launch to a whole family

Every name in the table has the prefix `Three.`. The proof starts with a [centered state](../ordinary/lean/proof/PhysicalResult.lean) and an [ordinary solution](../ordinary/lean/proof/OrbitCoordinates.lean) of the Newtonian equations. [Cartesian equations](../ordinary/lean/proof/CartesianGap.lean) use the positions and velocities. Some results also prove the corresponding statement with distance variables.

| Question | Declaration and its scope |
| --- | --- |
| Will the bodies stay aligned? | [LineAll.decide_line](lean/proof/LineAllFinal.lean) gives ordinary existence through a valid state and a test that applies to every solution through it. |
| Which equations hold on one arc? | [LineComplete.orbit](lean/proof/LineCompleteFinal.lean) proves equality of ideals with a [comparison family](lean/proof/LineCompleteModel.lean) determined by the launch. |
| Which family does the comparison use? | For a changing shape use [LineOrbit.chamber](lean/proof/LineOrbitDirection.lean). For an Euler shape see [LineFiber.ordinary](lean/proof/LineFiberFinal.lean). |
| What if a set has many components? | [LineCatalog.fixed](lean/proof/LineCatalogDescription.lean) classifies all relatively algebraic preserved collinear sets on a joint level, including the empty set. |
| What pieces are allowed? | [ApsisBlocks.classify](lean/proof/ApsisBlocksFinal.lean) uses [these pieces](lean/proof/ApsisBlocksForms.lean) for nonzero angular momentum. [RayForms.classify](lean/proof/RayFormsFinal.lean) uses [these pieces](lean/proof/RayFormsPieces.lean) for zero angular momentum. |
| Can the energy or angular momentum vary? | [LineCatalog.classify](lean/proof/LineCatalogDescription.lean) assumes validity of the states and tests algebraicity, collinearity and preservation together. [LineCatalog.cartesian](lean/proof/LineCatalogFinal.lean) assumes a globally polynomial set. |
| Are the examples exact? | [IndependentLinear.sample](lean/proof/LineCheckCentered.lean) covers the release from rest. [IndependentOutward.failure](lean/proof/LineCheckOutward.lean) and [LineCatalog.control](lean/proof/LineCatalogFinal.lean) show why the algebraic hypothesis matters. |

## Inside the changing-shape proof

* [LinePhysical.joint](lean/proof/LinePhysicalTests.lean) derives the [compatible tests](lean/proof/LinePhysicalOrder.lean) of Section 13 for the same hypothetical changing family. It assumes a prime Cartesian ideal, zero angular momentum, collinearity, preservation, fixed energy and algebraic dependence of the velocities over the positions.
* [LineSheet.transcendental](lean/proof/LineSheetGap.lean) rules out algebraic dependence of the first gap on the ratio of the gaps. The proof includes a [second-moment obstruction](lean/proof/LineTableFinal.lean) for the remaining mass ratios.
* [LineFrames.change](lean/proof/LineFramesFinal.lean) addresses the separate velocity obstruction. [LinePhysical.classify](lean/proof/LinePhysicalFinal.lean) returns to Newtonian families. The final orbit and finite-union statements above require no prime hypothesis.

Pages 9–21 of the paper give an argument along one real arc using complex analytic germs. Lean works with algebraic extensions, orders and residues. Both routes concern equations that hold at every instant on a collision-free interval. The formal statements do not assume that the physical orbit visits every point where a local coefficient is computed.

## Rebuild the Lean proofs

Keep this directory beside [ordinary](../ordinary/), which supplies the first 1,840 modules and pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use Bash, elan and either `sha256sum` or `shasum`. The first run needs network access for the toolchain and dependencies. From the directory containing this guide run

```sh
cd ../ordinary/lean
lake exe cache get
lake env bash ../../line/lean/verify.sh > line-verification.log 2>&1
tail -n 8 line-verification.log
```

Check the exit status and look for `Line classification passed compilation, axiom checks and fresh replay.` The [driver](lean/verify.sh) checks both inventories, creates a new output directory under `line/lean/.work/`, compiles the entire stack with warnings treated as errors and repeats the inventory checks. Allow time and disk space for a large Lean build.

To reuse a completed [ordinary build](../ordinary/Verification.md), pass its **absolute output directory** as the only argument to `verify.sh`. Use exactly the pinned sources and toolchain. The driver still compiles [398 additional modules](lean/modules.txt) and replays [all 2,238 modules](lean/proof/VerifyLine.lean) with `leanchecker --fresh`. The [axiom scan](lean/proof/Scan.lean) covers 2,019 mathematical modules, with 21,003 declarations including 16,674 theorems. The remaining 219 modules print definitions, statements and axiom lists. Only propositional extensionality, classical choice and the quotient axiom are allowed.

## Check the examples and rebuild the paper

From this directory run

```sh
for check in lean/checks/*.py; do python3 -IB "$check" || exit 1; done
bash paper/source/build.sh
```

The [14 Python checks](lean/checks/) use exact arithmetic with the standard library and supply no inputs to Lean. One deliberately limited [mass test](lean/checks/line_balance.py) succeeds on 180 of 216 small integer triples. Its 36 inconclusive cases have equal outer masses. Sections 14–16 handle them along with every other positive triple. The proof has no cutoff in mass, polynomial degree or tested time.

The paper needs Tectonic and `pdfinfo`. The [build script](paper/source/build.sh) uses a fixed timestamp and flags font, layout and reference warnings. Tectonic 0.17.0 produced the supplied PDF. Other versions may give different file hashes.
