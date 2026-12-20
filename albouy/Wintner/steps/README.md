# Four equally spaced escape velocities

[Read the 14-page paper](EqualSteps.pdf) · [Paper source](EqualSteps.tex) · [Physical theorem](EqualStep/Reversal.lean#L47) · [Existence](EqualStep/Criterion.lean#L55) · [Calculator](#run-the-calculator)

Can four bodies stay in a turning plane as they escape? Draw their four limiting velocities as points. If the points are equally spaced on a line, there is an exact answer.

**Read the masses in order along the line.** The two ends must match and the two interior masses must match. Every such choice works. In every qualifying motion each pair is reflected through the center of mass, both in position and in velocity.

| Masses | Turning plane |
| --- | --- |
| 1, 3, 3, 1 | Yes. Both pairs match. |
| 63, 85, 85, 63 | Yes. Both pairs match in this central diagram. |
| 63, 148, 107, 126 | No. The interior masses differ. |
| 63, 148, 107, 63 | No. Matching the ends alone is insufficient. |

## What the theorem assumes

Take positive masses and a positive gravitational constant. Work on a connected open interval without collisions extending to arbitrarily late times. The motion satisfies the ordinary Newton equations in space. For some nonzero step $`v`$, in some order of the labels $`i=0,1,2,3`$,

$$
\lim_{t\to\infty}\frac{q_i(t)}{t}=u_0+i v.
$$

At every sufficiently late time the four positions are coplanar. No fixed nonzero normal is perpendicular to all the position differences throughout the interval. A common drift is harmless. There is no energy or offset assumption.

The symmetry holds throughout the interval. Existence means that at least one such motion realizes the prescribed velocities on a future interval, with earlier history left open. Equal spacing concerns the limiting velocities. The positions themselves may form a changing parallelogram.

## Why the central case matters

Pretend the velocity points are positions and compute the accelerations. A diagram is **central** if one factor takes velocity differences to the corresponding acceleration differences. At equal spacing the central masses in order, up to a common positive factor, have the following form for $`r>0`$.

$$
(63,22+63r,63+22r,63r).
$$

Both $`r=1`$ and $`r=2`$ appear in the table. The [general velocity test](../diagram/README.md) recognizes the symmetry at $`r=1`$ but leaves $`r=2`$ inconclusive. The [offset test](../shear/README.md) can exclude some motions using additional data.

The new argument needs only the masses and the equal spacing. Coplanarity makes the signed volume zero. A change of time removes the logarithmic correction to uniform escape. The [coefficients through order ten](EqualStep/Forced.lean#L18) force $`r=1`$ and equal pair sums of the constant offsets. Uniqueness then gives point symmetry of the motion. The same conclusion holds for noncentral diagrams by the [earlier theorem](../Beam/Motion.lean#L40).

This answers a case of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3). A central diagram with unequal spacings can still leave the calculator undecided. The theorem makes no claim for bound motion.

## Run the calculator

Use Bash, Elan and either `sha256sum` or `shasum`. Start in the [Wintner directory](../README.md) with its [pinned toolchain](../lean-toolchain). No earlier proof build is needed.

```bash
set -eo pipefail
lake exe cache get
lake env bash steps/verify.sh | tee steps.log
D=$(sed -n 's/^Output directory //p' steps.log)
test -f "$D/ProgressionAudit.olean"
export LEAN_PATH="$D:$(lake env printenv LEAN_PATH)"
```

In that shell, give four masses in any label order A, B, C, D. Follow them with the **squares** of the six relative speeds in order AB, AC, AD, BC, BD, CD. Use integers, fractions such as `3/2` or finite decimals such as `1.5`. With `--stdin` put one space-separated case on each line.

```bash
lean --run steps/StepsRun.lean --stdin <<'END'
63 85 85 63 1 4 9 1 4 1
63 148 107 126 1 4 9 1 4 1
148 126 63 107 4 1 1 9 1 4
195 52 21 780 4 9 36 1 16 9
END
```

Expect `yes`, `no`, `no`, `centralGap`. The middle two rows differ only by relabeling. The last row comes from the [unequally spaced points](StepTest/Examples.lean#L29) at 0, 2, 3, 6. The [uneven-spacing extension](../uneven/README.md#run-the-calculator) settles that last example. Its answer is `no`.

* `yes` means a motion with those limiting data exists. `no` rules one out.
* `centralGap` and `repeatedLine` are inconclusive for this version. The former concerns a central asymmetric diagram outside the equally spaced case. The latter concerns a line with repeated velocities.
* `badMass` flags a nonpositive mass. `noFlatDiagram` means that the six squares cannot come from four coplanar velocity points.

## How the result was checked

[StepTest.answer_ok](StepTest/Verdict.lean#L20) proves the meaning of the six outcomes for exact rational inputs. [StepTest.ordered](StepTest/Verdict.lean#L47) gives the simple rule for unit spacing. The [proof of existence](EqualStep/Criterion.lean#L55) covers real masses and real velocities. No measurement tolerance is implicit.

The [verification script](verify.sh) checks [source hashes](Sources.sha256), builds 1,132 modules, scans the declarations for axioms and runs a fresh transitive Lean kernel replay. The [main declarations](ProgressionAudit.lean) include [examples checked by kernel reduction](StepTest/Examples.lean). The proof uses only Lean’s standard axioms. No numerical trajectory enters the argument.

The [text parser](StepsRun.lean) and individual interpreter runs are outside the formal theorem. For a separate check of 1,103 inputs from direct coordinates, in the same shell run `python3 -B steps/checks/decisions.py` with Python 3.10 or later.

The following optional checks require Python with `python-flint` 0.9.0 and assertions enabled. They independently recompute the series coefficients, compare seven generated Lean tables, and repeat the [three modular tests](checks/residues.py) on page 11 of the paper. The Lean proof checks the tables without trusting Python.

```bash
python3 -B steps/checks/check.py
python3 -B steps/checks/regenerate.py
python3 -B steps/checks/residues.py
```

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the proofs and prepared the paper. A separate AI-assisted review rebuilt the additions against matching prerequisites, checked the statements and cases, replayed the proofs and tested 1,153 calculator inputs. Human peer review remains open.
