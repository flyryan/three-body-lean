# Can these four velocities give a turning plane?

[Read the eight-page paper](VelocityDiagram.pdf) · [Editable source](VelocityDiagram.tex) · [Theorem](Compass/Criterion.lean#L44) · [Run the test](#run-the-test)

Four bodies escape under Newtonian gravity. Can they stay in a plane at every instant while that plane changes orientation? Suppose we know the four masses and the velocities the bodies approach. **Draw the velocities as four points.** Distances in this picture are relative speeds.

Look for a way to exchange the labels while keeping all four masses and all six distances unchanged. At least one label must move to a different point. Only [nine exchanges](Compass/Nine.lean) need checking.

In the following two cases, **a motion exists exactly when the drawing fits in a plane and such an exchange is possible**.

* Four distinct velocities form a noncentral configuration. They can lie on a line. To test centrality, place the masses at the four velocity points and compute their Newtonian accelerations. A central configuration has every acceleration difference equal to the same scalar times the corresponding position difference.
* The four labels occupy [three points forming a triangle](../paired/triangles/README.md). The two single vertices must have equal masses and be equally far from the shared one. Swapping only the labels at the shared point leaves all velocity points fixed and does not count.

## A change of one mass

Take velocities $`(1,0),(-1,0),(0,2),(0,-3)`$ in a plane. With masses $`(3,3,1,2)`$, the first two bodies can exchange. There is a motion with a turning plane. With $`(4,3,1,2)`$ the diagram is noncentral and no exchange works. No such motion exists.

For four distinct **central** velocities the same [positive test](Compass/Criterion.lean#L48) guarantees existence. If the test fails it excludes a [fixed symmetry](Compass/Limits.lean#L38), leaving open whether an asymmetric motion could work.

For instance, on a line put the four velocities at $`0,1,2,3`$ in that order. Centrality for masses $`a,b,c,d`$ then requires exactly

$$
\begin{aligned}
63b&=63d+22a,\\
63c&=63a+22d.
\end{aligned}
$$

The masses $`(63,148,107,126)`$ give a central diagram with no symmetry. The test is inconclusive here. [Change just the last mass](Survey/Examples.lean#L17) to any other positive rational value, however close, and the test excludes a turning plane. This is a change in what the test can decide.

The [extended calculator](../steps/README.md#run-the-calculator) answers `no` even at the central value 126. Under equal spacing the two interior masses must match. For other central lines the [constant offsets](../shear/README.md#what-to-measure) can give further restrictions. The [uneven-spacing test](../uneven/README.md) also excludes some central diagrams using just masses and squared relative speeds.

## What existence means

Fix any positive gravitational constant. The [solution](Compass/Tail.lean#L19) has distinct positions, satisfies the ordinary Newton equations in space, and exists for every $`t>T`$ for some $`T>0`$. Both $`q_i(t)/t`$ and $`\dot q_i(t)`$ tend to the prescribed velocity $`u_i`$. At every time at least one nonzero vector is perpendicular to all position differences. No single vector of that kind works for the whole interval.

The test leaves the starting positions free. With distinct velocities the proof [chooses constant offsets](Compass/Design.lean) so that a symmetry persists and a fixed plane is impossible. Other motions with the same velocity limits can have different offsets. There is no promised past and no conclusion here for bounded motions. This is one part of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3).

## Run the test

Use Bash, Elan and either `sha256sum` or `shasum`. Start in the [Wintner package](../README.md) with its [pinned toolchain](../lean-toolchain). The build uses an empty output directory and checks all 990 proof modules, including the prerequisites. A previous build is unnecessary.

```bash
set -eo pipefail
lake exe cache get
lake env bash diagram/verify.sh | tee diagram.log
D=$(sed -n 's/^Output directory //p' diagram.log)
test -f "$D/Report.olean"
export LEAN_PATH="$D:$(lake env printenv LEAN_PATH)"
```

In the same shell give the four masses in order A, B, C, D. Follow them with the **squares** of the six relative speeds in order AB, AC, AD, BC, BD, CD. Integers, fractions such as `3/2` and finite decimals such as `1.5` work. For several rows use `--stdin` with one space-separated case per line.

```bash
lean --run diagram/SurveyRun.lean --stdin <<'END'
3 3 1 2 4 5 10 5 10 25
4 3 1 2 4 5 10 5 10 25
63 148 107 126 1 4 9 1 4 1
63 148 107 126.00001 1 4 9 1 4 1
END
```

Expect `yes`, `no`, `centralGap`, `no`. Three more messages cover other inputs.

* `badMass` means a mass is zero or negative.
* `noFlatDiagram` means the six squares cannot come from a planar velocity diagram.
* `repeatedLine` means the diagram has a repeated point and lies on a line. The test gives no answer.

## How the result was checked

[Survey.outcome_ok](Survey/Verdict.lean#L65) proves the meaning of all six outputs. The [Gram test](Compass/Factor.lean#L51) handles degenerate diagrams. The [centrality test](Survey/Central.lean#L33) uses exact signs with up to six square roots. It needs no assumption that the roots are independent. The lower-level [symmetry test](Compass/Exact.lean) alone does not check that the theorem applies.

The [verification script](verify.sh) checks [source hashes](Sources.sha256), compiles the proofs and uses [an axiom scan](Inspect.lean) and a fresh transitive Lean kernel replay. The [main declarations](Report.lean) include [kernel reductions](Survey/Examples.lean#L26). An independent AI-assisted check rebuilt the additions against matching prerequisites, checked the physical hypotheses and repeated the kernel replay. The proof uses only Lean’s standard axioms. These checks do not constitute human peer review.

The [command-line parser](SurveyRun.lean) and individual interpreter runs are outside the theorem. An optional [direct calculation](tables.py) uses the original velocity coordinates, all 24 permutations and forces grouped by square class. It matched all 527 rows. To repeat it in the same shell with Python 3.10 or later, run `python3 diagram/tables.py diagram/SurveyRun.lean`. No numerical data enter the proof.
