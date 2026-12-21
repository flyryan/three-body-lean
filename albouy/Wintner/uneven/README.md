# Four escape velocities on a line

[Read the 16-page paper](VelocityLine.pdf) · [Paper source](VelocityLine.tex) · [Main theorem](LinePack/Physical.lean#L16) · [Rational example](LinePack/Sample.lean#L45) · [Calculator](#run-the-calculator)

Four bodies escape. Their four limiting velocities are distinct points on a line. At every sufficiently late time the bodies lie in a plane. **Can that plane keep turning?**

For almost every choice of positive masses, **no**. The precise hypothesis is that the three ratios of masses to the first mass are algebraically independent over the rationals. This means no nonzero polynomial with rational coefficients vanishes on the three ratios. The gaps on the velocity line can be arbitrary.

**Can one restriction cover every spacing?** [A further result](masses/README.md) puts every turning example on the zero set of a single nonzero polynomial in the three mass ratios. This gives open neighborhoods of rational masses where every spacing forces a fixed plane. [Read the 11-page paper](masses/MassGrid.pdf).

For a fixed order, [four masses and three gaps](masses/spacing/README.md) gives an exact test when the masses read the same in both directions. It leaves at most one possible spacing pattern up to scale in other orders.

For [masses in the proportions 1, 2, 3, 4](masses/spacing/box/README.md), the higher-order constraints eliminate every order, even after small changes to the ratios.

For other masses, [the shear test](masses/spacing/profiles/README.md) decides existence outside three shear values. The [count of late motions](masses/spacing/profiles/finite/README.md) covers all shears. There are infinitely many such motions exactly when the masses can be paired by equality.

Allow the masses to vary as well. [One polynomial](masses/spacing/profiles/finite/sites/README.md) still constrains all three gaps up to scale. Near the ratio 2 to 1 to 3 no choice of positive masses works.

There is a second way to answer the question for some exact rational inputs. Here the velocity points are at **0, 2, 3 and 6**, with masses in that order. All three rows are central configurations of velocity points.

| Masses | Can the plane turn? |
| --- | --- |
| 195, 52, 21, 780 | No |
| 2264, 32, 451, 2624 | No |
| 92, 16, 13, 272 | Inconclusive |

The [earlier calculator](../steps/README.md) left all three open. In the first row we also [construct a motion](LineControl/Realize.lean#L41) in a fixed plane with no three bodies collinear at any time on its future interval. So the exclusion concerns the orientation of a plane that really exists.

## What stays fixed

Take four positive masses with positive gravitational constant. Assume ordinary Newtonian motion without collisions on a connected open interval extending to arbitrarily late times. Write $`u_i`$ for the limit of $`q_i(t)/t`$ as $`t\to\infty`$.

Under the hypotheses above, the same nonzero vector $`n`$ works for every pair at **every** time in the interval.

$$
n\cdot(q_i(t)-q_j(t))=0.
$$

The center of mass can drift. At an instant when the positions are collinear the same normal still works. The result concerns escape with four distinct velocity points. It leaves other regimes of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3) open, including exceptional masses in this regime.

## How the calculation works

Treat the velocity points as temporary positions and compute the gravitational accelerations there. If each acceleration difference is the same scalar multiple of the corresponding position difference, the diagram is **central**. In the first row, with gravity set to one, that scalar is $`-8`$. Central diagrams escape one of the usual symmetry arguments because the leading logarithmic correction changes only the scale.

The proof uses the next terms. Coplanarity makes a signed volume vanish. After a change of time, its coefficients constrain the constant offsets. The main step transfers those identities to arithmetic modulo 67. Five possible directions remain. [Seventeen coefficient checks](LinePack/Boundary.lean) rule out all five, including limiting cases where a scale becomes zero. The same calculation covers two different situations.

* **Independent ratios.** If a central configuration were possible with a turning plane, the two normalized coordinates and the acceleration factor would be algebraically independent. That lets us prescribe the three values used in the reduction.
* **Rational input.** For distinct masses, order the points in either direction and rescale the first two coordinates to 0 and 2. Scale the masses so the first is 195 and take gravity one. The last two coordinates and the negative of the central acceleration factor must reduce to 3, 6 and 8 respectively for this extra exclusion to apply. A fraction reduces by dividing its numerator by its denominator modulo 67, which requires the denominator to be nonzero there. The [calculator](LineTest/Verdict.lean#L15) tries the orders for you.

The rational condition is sufficient. Failing it gives no evidence that a turning plane exists. The “almost every” description in the introduction follows because there are countably many nonzero rational polynomials and each zero set has measure zero. Lean proves the algebraic hypothesis version.

## Run the calculator

Use Bash, Elan and either `sha256sum` or `shasum`. Start in the [Wintner directory](../README.md) with its [pinned Lean version](../lean-toolchain). The first script checks the paper. The second adds the calculator using that build.

```bash
set -eo pipefail
lake exe cache get
lake env bash uneven/verify.sh | tee uneven.log
D=$(sed -n 's/^Output directory //p' uneven.log)
test -f "$D/UnevenAudit.olean"
lake env bash uneven/extend.sh "$D" | tee refine.log
E=$(sed -n 's/^Output directory //p' refine.log)
test -f "$E/RefineAudit.olean"
export LEAN_PATH="$E:$D:$(lake env printenv LEAN_PATH)"
```

In that shell enter the four masses in any label order A, B, C, D. Then give the **squares** of the six relative speeds at infinity in order AB, AC, AD, BC, BD, CD. Use integers, fractions such as `3/2` or finite decimals such as `1.5`.

```bash
lean --run uneven/LineRun.lean --stdin <<'END'
195 52 21 780 4 9 36 1 16 9
2264 32 451 2624 4 9 36 1 16 9
92 16 13 272 4 9 36 1 16 9
63 85 85 63 1 4 9 1 4 1
END
```

Expect `no`, `no`, `centralGap` and `yes`. The last row uses the [equal-spacing theorem](../steps/README.md).

* `yes` means that some motion with a turning plane realizes the data on a future interval. `no` rules out such a motion.
* `centralGap` and `repeatedLine` are inconclusive. The former concerns a central asymmetric diagram left open by the tests. The latter concerns a line with repeated velocity points.
* `badMass` flags a nonpositive mass. `noFlatDiagram` means the six squares cannot describe four coplanar velocity points.

## What is checked

[The proof script](verify.sh) verifies [the sources](Sources.sha256), compiles 1,226 modules, scans declarations for axioms and replays the proofs with Lean’s kernel. [The construction](LineControl/Realize.lean#L24) works for any four distinct scalar speeds. [Negative controls](LineControl/Controls.lean#L58) check that inserting an extra term in each of the 17 coefficient lists leads to rejection.

[The extension](extend.sh) checks [its inputs](Extension.sha256) and repeats the audit and kernel replay with 1,235 modules. The [correctness theorem](LineTest/Verdict.lean#L62) applies to the rational input data at every positive gravity. The [first three examples](LineTest/Examples.lean) also use kernel reduction. The proof assumes exact data. It supplies no rounding tolerance.

The [text parser](LineRun.lean) and individual interpreter runs are separate from these proofs. The first optional command below tests 2,066 inputs against a direct calculation using Python 3.10 or later. The second regenerates the 17 coefficient lists with `python-flint` 0.9.0. Neither computation supplies a premise of the theorems.

```bash
python3 -B uneven/checks/compare.py
python3 -B uneven/checks/residues.py
```

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the proofs and prepared the paper. A separate AI-assisted review rebuilt the proof modules, checked the hypotheses and independently recalculated the coefficients. Human peer review remains open.
