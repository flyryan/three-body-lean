# Polynomial identities and velocity choices on a three-body escape

[**Read the paper**](Escape.pdf) · [Editable source](Escape.tex) · [Theorem references](Statements.md) · [Proof records](Verification.md)

This research draft treats an escape case of [Problem 3 of Albouy, Cabral and Santos](https://arxiv.org/pdf/1305.3191). The masses and the gravitational constant are positive. The motion is centered, collision-free, and defined on an open interval containing a future ray. The relative positions divided by time must tend to the edges of a noncollinear, nonequilateral triangle. **Two limiting speeds may agree.**

* If all three distances differ at one instant, the polynomial equations of the motion are precisely those of its physical energy and angular-momentum level, restricted to the fixed plane for planar motion.
* Otherwise one unique pair of sides agrees throughout the motion. The masses opposite those sides agree. Page 3 gives an exact position and velocity test at one date.

For any preserved family given by polynomial equations on one energy and containing the motion, one fixed relative velocity entry ranges over a neighborhood of its observed value at the observed positions. From any given date onward this holds except at finitely many dates. The entry and exceptional dates work for every such containing family.

In the first case, if the family also fixes the angular vector, it has a continuum of velocities at each observed placement except possibly at one date. A finite list occurs precisely at instantaneous rigid rotation, and then it is a singleton. Pages 3–4 give the exact hypotheses, including where primality is needed.

These results leave the general invariant-subvariety problem open. They do not cover collinear, equilateral or coincident limiting velocity tips. They give no ordinary density assertion for the trajectory.

## Reproduce the proof

Use a clean copy of this directory with Bash, Git, SHA-256 utilities and Lean 4.36.0 available through the pinned [toolchain](lean-toolchain). The first Lake command needs access to the pinned dependencies and the Mathlib cache if absent.

```bash
bash verify.sh --inputs
lake exe cache get
lake env bash verify.sh > verification.log 2>&1
```

The final command creates a new output directory under `.work`. It compiles 4,446 modules in [dependency order](modules.txt), checks the two declaration inventories and runs `leanchecker --fresh` on [the combined import](proof/FlyGroup720.lean). The full build takes substantial time. A successful run ends with `Compilation, both scans and fresh replay passed.`

The [record of the checks](Verification.md) explains the scope of the two existing replays. The paper ends at checkpoint 715. The input package preserves the full replay through 720, including twenty later modules. No result depends on an unfinished collinear classification.

The following lighter commands are optional.

```bash
bash verify.sh --controls
bash build.sh
```

The first runs 14 arithmetic and negative-control scripts under Python 3 with the standard library. They supply no proof premise. The second uses Tectonic with [style.tex](style.tex) and writes `.work/paper/Escape.pdf`. A complete file inventory is in [SHA256SUMS](SHA256SUMS).

Ryan Duff directed this research. OpenAI Codex prepared the formalization and paper. A separate Codex research thread contributed the common-root calculation and checked the Lean statements on independently built inputs. Human mathematical peer review remains open.
