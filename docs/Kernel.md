# A kernel proof of permanent escape from Burrau’s triangle

[What happens](Burrau.md) · [Final theorem in the plane](../BurrauKernel.lean#L163) · [Starting data](../ThreeBody/SpacePlanarFrame.lean#L83) · [Newton’s equations](../ThreeBody/SpacePlanarLaw.lean#L20) · [Lean proof index](AuditRadix.md) · [Use these blocks to check the limiting orbit](Kepler.md#reproduction)

Start the masses 3, 4 and 5 at $`(1,3),(-2,-1),(1,-1)`$ respectively, all at rest, with $`G=1`$. The question is whether any collision can occur and which bodies stay together.

**Mass 3 escapes forever. Masses 4 and 5 stay bound. No two bodies collide.** The [statement in the original plane](../BurrauKernel.lean#L163) includes existence and uniqueness on the entire real time axis. Any other Newtonian solution with those initial data agrees with this one on its own open interval about zero.

The key verification question is how we know the calculation follows the exact trajectory through every close pass. In this proof **Lean’s kernel checks all 3,896 steps**, including the error inequalities. The final theorem has no assumption that a numerical program produced the right answer.

For a shorter example, [check the 36–77–85 triangle](RightTriangle.md#reproduction). It uses the same method for 410 steps. Both examples have separate proofs for the infinite future. The [combined verification](Detection.md#check-the-observation-times) reuses those builds to check when [six fixed comparisons](../Observations.lean) recognize escape on each orbit.

## What to inspect

| Question | Declaration or source |
|---|---|
| Where are the three masses, signs and initial velocities fixed? | [`Planar.Newtonian`](../ThreeBody/SpacePlanarLaw.lean#L33) and its [acceleration law](../ThreeBody/SpacePlanarLaw.lean#L20), [`Planar.start`](../ThreeBody/SpacePlanarFrame.lean#L83) |
| How do the steps cover a continuous motion? | [`Paid.response`](../ThreeBody/SpaceNewtonRadixResponse.lean) and [`Ledger.flight`](../ThreeBody/SpaceNewtonRadixOrbit.lean) |
| Where does the calculation from time 0 to 72 enter the proof? | [`Radix.checked`](../BurrauKernel.lean#L97) joins the 82 blocks. [`Radix.exact`](../BurrauKernel.lean#L112) gives clearance and the exit conditions. |
| What rules out a collision after time 72? | [Energy and angular momentum](../ThreeBody/SpatialBurrauSpin.lean) keep the pair apart. [Continuation](../ThreeBody/SpatialBurrauForever.lean) extends the estimates to all future times. |
| Where are the three conclusions written out? | [`Radix.pythagorean`](../BurrauKernel.lean#L143) in space and [`burrau_plane`](../BurrauKernel.lean#L163) in the plane |
| What else follows? | [`Radix.spatial`](../BurrauKernel.lean#L124) allows simultaneous position and velocity errors. [`burrau_ellipse`](../BurrauKernel.lean#L181) identifies the pair’s [limiting curve](Ellipse.md). |

All three separations are at least $`1/2500`$ at **every real time**. From time 72 onward the heavier pair’s distance lies between $`1/648`$ and 2. The distance from the light body to the pair’s center of mass is at least $`32+\tfrac32(t-72)`$. Starting at rest makes the exact solution symmetric under reversal of time.

The full kernel proof covers changes of up to $`2^{-1200}`$ in each of the 18 Cartesian position and velocity components in three dimensions. This very small range establishes a neighborhood of successful launches. A [separate calculation](Early.md) covers much larger errors of $`2^{-55}`$. That finite calculation still requires review outside the kernel.

## How to verify billions of digits

A program first proposes polynomials for the motion on each time interval. It also proposes upper bounds on the errors. A bad proposal can make the proof fail.

The [packing code](../checks/series/burrau_pack.py) groups the coefficients into large integers, with separate values for positive and negative terms. [Lean checks the digit bounds](../ThreeBody/SpaceNewtonRadixSpec.lean) that prevent carries from corrupting neighboring coefficients. That lets integer multiplication stand in for many individual coefficient operations. [The reader](../checks/burrau/TileReader.lean) turns bytes into natural-number literals and constructors. It contributes no proof that those numbers are right.

Each generated step must prove [`linked a b g = true`](../ThreeBody/SpaceNewtonRadixLedger.lean) by `decide +kernel`. This checks the [layout, polynomial identities and inequalities, distance bounds and error allowance](../ThreeBody/SpaceNewtonRadixTile.lean#L107), including whether the next box covers the propagated uncertainty at the correct time. Bounds on the force error throughout the step turn the numerical inequalities into a statement about the exact solution. A close pass between two endpoints is covered too.

The only ways to build a [`Ledger`](../ThreeBody/SpaceNewtonRadixLedger.lean#L39) are to verify a step or to join two proofs with a matching boundary. [The last join](../BurrauKernel.lean#L97) names the prescribed starting box and the required terminal box. The exact clock, masses and geometry are part of what is proved. The program that proposes numbers does not choose the final theorem.

## Reproduction

The [ordinary library check](Verification.md) verifies the reusable mathematics. **The large numerical proof requires the additional run below.** Its generated files are several gigabytes. This repository distributes the generator and the final Lean source. Lean resolves the 82 generated imports in `BurrauKernel.lean` during that additional run.

From the repository root, use the pinned Lean toolchain with the [mathlib cache](Verification.md#run-from-source), Python 3.12, a C++17 compiler, GMP with its C++ headers and `pkg-config`. Allow about 25 GB of free space beyond the library build for one run. The calculation can take hours. The generator and verification commands use fresh output names to avoid silently reusing a previous proof.

```sh
lake build ThreeBody.SpatialBurrauLedger ThreeBody.SpacePlanarOrbit
mkdir -p .local
python3.12 -m venv .local/proof-env
.local/proof-env/bin/python -m pip install python-flint==0.9.0
c++ -std=c++17 -O3 -Wall -Wextra -Werror -isystem "$(pkg-config --variable=includedir gmpxx)" checks/series/newton_jets.cpp -o .local/newton_jets $(pkg-config --libs gmpxx)
.local/proof-env/bin/python -B checks/series/burrau.py .local/burrau72.wtn
```

If you already generated the [time-72 proposal](Burrau.md#lean-route), use that file. The reference input is 1,464,614,173 bytes with SHA-256 `d5a1cdcbaba425f743f6b9e3b941541a6f15c6ed4ac42d2dcb90f86e20b74b2e`. The hash identifies a run. The proof checks the numbers themselves.

Try the first two steps before allocating the space for the full calculation. The second command checks one correct step and twelve damaged versions, including a changed time, the wrong polynomials, missing error allowances and a different starting uncertainty. It works on a temporary copy.

```sh
lake env .local/proof-env/bin/python -B checks/series/burrau_kernel.py .local/burrau72.wtn .local/burrau-smoke --smoke
lake env .local/proof-env/bin/python -B checks/series/burrau_controls.py .local/burrau-smoke
```

For the complete proof run

```sh
lake env .local/proof-env/bin/python -B checks/series/burrau_kernel.py .local/burrau72.wtn .local/burrau-proof --jobs 2
```

Omit `--jobs 2` to use one Lean process at a time. The [driver](../checks/series/burrau_kernel.py) generates the 82 blocks, compiles each with warnings treated as errors, replays each with `leanchecker`, compiles and replays the [final theorem file](../BurrauKernel.lean), then checks all eleven axiom reports. Both the large and small runs leave their generated sources and logs in the requested directories.

A successful full run ends with `Verified and replayed 3896 steps, 82 blocks and the all-time theorem` followed by elapsed time. Inspect `.local/burrau-proof/logs/audit.log`. The only reported axioms for the eleven declarations are `propext`, `Classical.choice` and `Quot.sound`. The [public proof index](AuditRadix.md) separately lists the reusable results.

### The escape speed and two-unit windows

The planar theorem gives a lower bound on the outer distance that grows at 1.5 units per unit of time. The [second escape argument](Escape.md#a-second-test-with-no-parameters-to-choose) increases that rate to 1.75. [Uniqueness](../ThreeBody/SpatialBurrauJoint.lean) ensures that this stronger bound and the inner distance bound of $`1/648`$ apply to the same motion. The pair comes [within a shrinking distance of every point of its limiting ellipse](Ellipse.md) in each interval of length two starting at or after time 72.

After completing the full kernel run, check the [two additional theorems](../BurrauTiming.lean#L16) for the exact release and the same spatial box. The script uses the existing 82 blocks.

```sh
lake build ThreeBody.SpatialBurrauJoint
lake env .local/proof-env/bin/python -B checks/series/burrau_timing.py .local/burrau-proof .local/burrau-timing
```

Both [axiom reports](../checks/series/burrau_timing.py) are in `.local/burrau-timing/logs/audit.log`. To replay the original proof with its dependencies from an empty kernel, run

```sh
lake env sh -c 'LEAN_PATH="$PWD/.local/burrau-proof:$LEAN_PATH" leanchecker --verbose --fresh BurrauKernel'
```

## What remains for independent review

* Compare the [two-dimensional definition](../ThreeBody/SpacePlanarLaw.lean) and [main conclusion](../BurrauKernel.lean#L163) with [the proposed verification problem](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof). In particular, check the order of the masses and that the equations hold at every real time.
* Rebuild the blocks from the initial data. Check that the only numerical information introduced by the [byte reader](../checks/burrau/TileReader.lean) is literal data, that the joined proof survives replay, and that the axiom lists match.
* Compare the [earlier calculations and proof proposals](References.md#burraus-pythagorean-triangle). The numerical outcome was known in 1967. Several other submissions claim rigorous escape, collision avoidance and a bounded binary. This is a formal verification of one orbit and a neighborhood. It gives no general test for deciding which body escapes from an arbitrary start.
