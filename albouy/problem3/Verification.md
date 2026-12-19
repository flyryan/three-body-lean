# How to check the three papers

[Results and scope](README.md) · [Classification paper](papers/Fifth.pdf) · [Pinned sources](lean/) · [File checksums](SHA256SUMS)

Begin with [`Three.Closure.classify`](lean/proof/ClosureFinal.lean). The left side describes a preserved family at fixed energy and angular momentum. Every component must have exactly five independent constraints. The right side gives the zero angular momentum condition and the explicit list of plane tests. Both implications are proved.

## Check the hypotheses

* [Coordinates](lean/proof/Cartesian.lean) and [conserved quantities](lean/proof/Measurements.lean) specify the relative differences, the positive Newtonian potential, the energy and the angular momentum vector. [Motion](lean/proof/OrbitCoordinates.lean) requires Newton's equations, centered positions and velocities, and no collisions on a connected open interval.
* [`Persists`](lean/proof/PhysicalResult.lean) quantifies over every pair of times on each such interval. The same file proves local existence through each valid initial state.
* [`shell`](lean/proof/LevelDensity.lean) fixes one energy and one angular momentum vector. [`algebraicOnEnergy`](lean/proof/FiniteCartesian.lean) requires a finite list of polynomial equations that recovers exactly the proposed states on the physical energy surface. The energy uses the actual positive distances.
* [`cartEquations`](lean/proof/CartesianGap.lean) takes all real polynomial identities in the twelve relative Cartesian entries. [`pure`](lean/proof/ClosureList.lean) requires a nonempty set and height five for every minimal prime. A single large component is insufficient.
* The [four vectors](lean/proof/GramData.lean) and [cross products](lean/proof/IncidenceStraight.lean) define the [test](lean/proof/IncidenceSubspace.lean). The first cross product is the first vector crossed with itself. Every [permitted product](lean/proof/ClosureForms.lean) vanishes at zero, so the paper omits that redundant equality.

## Follow the arguments

1. **One constraint in the centered problem.** [`Three.RealPhase.Data.hypersurface`](lean/proof/Components.lean) classifies height-one primes in the phase ring, which includes the distance variables and their inverses. [`cartesian_result` and `cartesian_iff`](lean/proof/PhysicalResult.lean) connect this to trajectories. The converse for real sets needs the equations to recover all regular states of the family.
2. **Four quantities fixed.** [`Three.RealPhase.Data.sharp_gap`](lean/proof/FrameSharp.lean) gives height four for the entire joint level and the sharp minima for proper preserved nonempty algebraic subsets. The [density theorem](lean/proof/LevelDensity.lean) also treats sets given without equations in advance.
3. **Why a rule on velocities alone cannot work.** [`Three.ZPlane.Body.Scaled.polynomials`](lean/proof/VelocityPolynomial.lean) classifies the polynomials dividing their derivative in a two-variable calculation. [`fifth_complete`](lean/proof/FibreResult.lean) returns to real spatial motion and forces a relation on the plane normal. Compare pages 5–12 of the classification paper.
4. **Why lineups are included.** [`Three.Shear.compare`](lean/proof/ShearProjection.lean) compares preserved sets by their position identities under its stated height, primality and algebraicity hypotheses. [`Three.Incidence.canonical`](lean/proof/IncidenceFinal.lean) and [`Three.Curve.two_values`](lean/proof/CurveTwoValues.lean) give one factor in the prime case. [`Three.Closure.classify` and `compare`](lean/proof/ClosureFinal.lean) give the finite list and uniqueness.
5. **Which lineups are limits.** [`Three.Closure.criterion`](lean/proof/ClosureExact.lean) concerns ordinary closure in the relative coordinates. [`approximable`](lean/proof/ClosureFinal.lean) reduces the test to a single edge. [`quadratic`](lean/proof/ClosureEdge.lean) gives the inequality on page 20. These results concern sequences of initial states. They make no recurrence claim about one orbit.

## Build the complete proof

Use Bash, Git, [elan](https://github.com/leanprover/elan) and either `sha256sum` or `shasum`. The [toolchain](lean/lean-toolchain) fixes Lean 4.36.0. The [manifest](lean/lake-manifest.json) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start in the directory containing this guide.

```sh
cd lean
lake exe cache get
lake env bash verify.sh > verification.log 2>&1
tail -n 6 verification.log
```

The first build needs network access for the toolchain, dependencies and library cache. The local checks used cached copies of these pinned dependencies. Allow several gigabytes of space and time for a sequential build. The script leaves the fresh output under `lean/.work/`. Check that the script exits successfully and prints `Compilation, axiom scan and fresh replay passed.`

[`verify.sh`](lean/verify.sh) verifies [hashes](lean/Sources.sha256), compiles the [ordered sources](lean/modules.txt) in a new directory with warnings treated as errors, runs [the axiom scan](lean/proof/Scan.lean), then runs `leanchecker --fresh --verbose ClosureAudit`. Of the 892 Lean files, 848 are mathematical modules, 43 print declarations and dependencies, and one runs the scan. The scan traverses the declarations of every listed mathematical module, rejects local axioms and permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

## Check a smaller paper on its own

Extract [Proof07.zip](papers/Proof07.zip) for the centered paper or [Proof19.zip](papers/Proof19.zip) for the dimension gap. From inside the extracted `Proof07` or `Proof19` directory, run the same two `lake` commands. Each package includes its own proof map, hashes, build driver and pinned dependencies. The dimension-gap package treats the position criterion separately. The proof excluding free positions is in the complete package.

## What was verified

| Proof | Mathematical modules | Declarations scanned | Theorems | Fresh replay target |
| --- | ---: | ---: | ---: | --- |
| Centered | 83 | 1,797 | 1,325 | `OrbitAudit` |
| Dimension gap | 255 | 4,149 | 3,105 | `OrientationAudit` |
| Classification | 848 | 8,670 | 6,426 | `ClosureAudit` |

The packages overlap. The counts cannot be added. Two separate AI-assisted runs built the mathematical sources, audited the axioms and replayed each indicated target with its imports using the same Lean version. A separate review also checked the formal definitions, the treatment of lineups and the zero-velocity limit. The [check record](checks.json) identifies the sources and scope. No human peer review is claimed.

A Rust checker, [Nanoda](https://github.com/ammkrn/nanoda_lib), also checked 65,401 declarations for the classification, covering [1,287 selected statements](lean/roots.txt) and their dependencies. It checked 58,505 declarations from 32 selected statements for the dimension gap. These counts include library dependencies. This check relies on faithful export of the declarations and on the Rust implementation.

For this optional check, make `leanexport` from Lean 4.36.0 and `nanoda_bin` available on the path. In `lean/` or in the extracted `Proof19/` directory, enable the check when starting the build.

```sh
NANODA=1 lake env bash verify.sh > verification.log 2>&1
tail -n 6 verification.log
```

## Exact examples

Two optional calculations exercise the formulas in the classification paper. They supply no assumptions to Lean. Use Python 3.10 or later with assertions enabled. The second command also needs SymPy 1.14.0. From the directory containing this guide, run

```sh
python3 -B examples/closure.py
python3 -B examples/velocity_plane.py
```

[The lineup calculation](examples/closure.py) checks 1,120 openings, including 224 from rest, and tests the product rule on 15,000 states. A deliberate example outside the plane hypothesis shows why the product rule needs it. [The symbolic calculation](examples/velocity_plane.py) checks the coefficients on pages 8–12 and an unequal-mass triangle with side lengths 3, 4 and 5. Both runs agreed with separate reruns.

## Rebuild the papers

With Tectonic and Poppler's `pdfinfo` installed, run the desired command from the directory containing this guide. Each script writes to a `build` directory beside its source. The dimension-gap figure is included along with its [drawing script](papers/source/gap/planes.py).

```sh
bash papers/source/centered/build.sh
bash papers/source/gap/build.sh
bash papers/source/fifth/build.sh
```

A kernel checks the formal arguments under the definitions given. A specialist can help judge whether the chosen real phase space and fixed-level algebraicity match the intended question, whether the expository arguments convey the formal steps faithfully, and which conclusions are already known.
