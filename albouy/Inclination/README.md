# Can a Newtonian triangle keep a fixed tilt?

[Read the eight-page paper](../../papers/reading/Inclination.pdf) · [Paper source](Inclination.tex) · [Main theorem](Tilt/Angle.lean#L46) · [Check the proof](#check-the-proof)

**Only at zero or a right angle.** The triangle can stay in a fixed plane. It can also turn while its plane contains the angular momentum axis. The second possibility requires a pair of equal masses that stay the same distance from the third body. A tilt of 45° cannot persist, even briefly.

## Which angle?

Take three positive masses in three-dimensional space under Newtonian gravity with any positive gravitational constant. Work on a nonempty open interval with no collisions. Subtract the motion of the center of mass. Write **L** for the angular momentum about that center and **N** for the cross product of two sides of the triangle. The unsigned inclination is the angle between the triangle's plane and the plane perpendicular to **L**.

```math
\iota = \arccos \frac{|L\cdot N|}{\|L\|\,\|N\|}.
```

Assume both vectors are nonzero at some instant and the angle stays constant wherever defined. [The angle theorem](Tilt/Angle.lean#L46) gives two possibilities.

* **Zero.** All three centered positions and velocities stay in the fixed plane perpendicular to **L**.
* **A right angle.** One fixed symmetry exchanges two equal masses and fixes the third. It is either reflection in the plane perpendicular to **L** or a half-turn around **L**. The same symmetry acts on positions and velocities throughout the interval.

The bodies may pass through a straight line. The conclusion holds across those instants. Constancy on [an open subinterval](Tilt/Test.lean#L35) containing a noncollinear instant already suffices when **L** is nonzero. If the angle is never defined, [the centered motion is planar](Tilt/Answer.lean). That covers zero angular momentum and motion confined to a line.

## How to test a single instant

A right angle in a still image does not tell us that it will last. At a noncollinear instant with nonzero angular momentum, [the exact test](Tilt/Test.lean#L19) checks **both positions and velocities** for the corresponding plane or symmetry.

For example, take masses 1, 1 and 2 and set the gravitational constant to 1. Start the three bodies at (1, 1, 0), (−1, 1, 0) and (0, −1, 0). Give the first two velocity (0, 0, 1) and the third (0, 0, −1). Reflection across the plane x = 0 exchanges the first two bodies and their velocities. Angular momentum points along the x-axis. The inclination stays at 90°. [The Lean examples](Tilt/Examples.lean) construct local Newtonian motions for this reflection, the half-turn and the fixed plane.

## Scope and sources

This answers the constant-inclination example following [Problem 3 of Albouy, Cabral and Santos](https://arxiv.org/pdf/1305.3191#page=4). The broader question asks about invariant algebraic sets. [Cabral](https://doi.org/10.1016/0022-0396(90)90076-2) studied constant inclination and [Khajeh Salehani](https://doi.org/10.1007/s10569-011-9381-z) stated the classification. [Sydnes, Section 5.2.4, p. 219](https://hdl.handle.net/11250/258996) questioned a step of the earlier argument. The paper here gives an independent proof.

Ryan Duff directed this research. OpenAI Codex developed the argument, formalized it and wrote the draft. A second AI-assisted session independently rebuilt the sources, replayed the proofs and checked the statement against the question. Human peer review is pending.

## Check the proof

This is a standalone Lean package. From the repository root, with Git and [elan](https://github.com/leanprover/elan) installed, run the following commands on macOS or Linux. Allow space for a separate Mathlib cache.

```sh
cd albouy/Inclination
lake exe cache get
lake env bash verify.sh
```

[The script](verify.sh) checks the source hashes, compiles the 78 proof modules in a fresh directory with warnings treated as errors, runs the [statement audit](AuditAll.lean) and [dependency scan](Inspect.lean), and replays the full dependency closure with `leanchecker --verbose --fresh AuditAll`. Check for a successful exit and the final line `Clean compilation, dependency audit and fresh kernel replay passed.`

The checked build used Lean 4.36.0 and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The scan covered 1,479 exported constants, including 768 named theorems. Only propositional extensionality, classical choice and quotient soundness appeared as axioms. The proof starts from [the Newton equations](Tilt/Answer.lean) and uses no numerical orbit data.

To rebuild the paper separately, run `tectonic Inclination.tex` in this directory.
