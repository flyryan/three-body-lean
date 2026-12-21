# Four escapes and a turning plane

[Read the 17-page paper](FiniteMotions.pdf) · [Paper source](FiniteMotions.tex) · [Check the proof](#check-the-proof) · [Reproduce the rank calculation](rank.py)

Fix four positive masses and a positive gravitational constant. Suppose the four bodies fly apart with distinct limiting velocities on one line. The four **positions** are coplanar at every sufficiently late time, yet no fixed normal works throughout the motion. Can the same masses produce infinitely many different motions of this kind?

**Yes, exactly when the four labels can be split into two pairs of equal mass.** The pairs can have different masses from each other. Four equal masses work too.

* For masses such as 1, 1, 3, 3 there is a [continuum of motions](LineFibre/Dichotomy.lean#L29). One ratio of two limiting speeds of separation distinguishes the examples.
* For every other list there are [at most 672](LineFibre/Physical.lean#L39) different late motions. This includes 1, 1, 1, 3. The bound allows zero. We do not know whether even one turn can occur for any unpaired list. The separate [interval calculation](../../box/README.md) rules out every turn near the ratios 1, 2, 3, 4.

The [exact finite-list criterion](LineFibre/Dichotomy.lean#L59) concerns spatial Newtonian motions without collisions on a connected open time interval containing a future ray. The limiting velocities are the limits of position divided by time. No claim is made about bounded orbits, repeated limiting velocities or motion before the interval. [Wintner's question](https://arxiv.org/pdf/1305.3191#page=3) in general remains open here.

A different question fixes the three gaps between the limiting velocities and lets the masses vary. [A single polynomial](sites/README.md#one-polynomial-for-all-masses) restricts the gaps of every turn. For example, no masses work near gaps 2, 1, 3.

## Which motions count together?

Keep all four labels. Allow [one change](../LineNormal/Change.lean#L18) of spatial frame, time origin and Newtonian scale. It may include reflection, translation and a constant drift. After that change the motions must agree [in both positions and velocities](../LineNormal/Relative.lean#L44) at every sufficiently late time. The formal [finite list](LineFibre/Physical.lean#L21) allows unused entries.

## Why 672?

The [previous calculation](../README.md) separated the corrected offsets into two cases according to their shear. For unpaired masses it left at most **96** motions at nonzero shear. At zero shear it gave at most **36** pairs of columns, each describing the shape of a velocity and an offset diagram. Two positive scale factors were still unknown.

[Rescaling the Newton equations](LinePorts/Reduction.lean#L19) and using [symmetry of the force in the mass inner product](LineGram/Ordered.lean#L44) makes it possible to bound the two scales together. For each pair of columns, [at most 16 pairs of scale factors](LineFibre/Sixteen.lean#L143) survive the volume equations through order 23. Once the scales are fixed, the [normalized offsets](LineFibre/Scale.lean#L24) and velocities determine the entire late motion.

The result is [at most 576 motions at zero shear](LineFibre/Physical.lean#L43) and at most 672 in all. These are upper bounds. The volume tests alone do not construct a motion.

## Check the proof

Start in the [Wintner directory](../../../../../README.md) with Bash, Elan, the [pinned toolchain](../../../../../lean-toolchain) and either `sha256sum` or `shasum`. Use one checkout for the entire calculation. If you have already run the previous four proofs at this revision, keep the existing output paths in `D`, `M`, `S` and `P` and run the final command.

```bash
set -eo pipefail
lake exe cache get
lake env bash uneven/verify.sh | tee uneven.log
D=$(sed -n 's/^Output directory //p' uneven.log)
test -f "$D/UnevenAudit.olean"
lake env bash uneven/masses/verify.sh "$D" | tee masses.log
M=$(sed -n 's/^Output directory //p' masses.log)
test -f "$M/PairedAudit.olean"
lake env bash uneven/masses/spacing/verify.sh "$D" "$M" | tee spacing.log
S=$(sed -n 's/^Output directory //p' spacing.log)
test -f "$S/BalanceAudit.olean"
profiles=uneven/masses/spacing/profiles
lake env bash "$profiles/verify.sh" "$D" "$M" "$S" | tee profiles.log
P=$(sed -n 's/^Output directory //p' profiles.log)
test -f "$P/ZeroAudit.olean"
lake env bash uneven/masses/spacing/profiles/finite/verify.sh "$D" "$M" "$S" "$P"
```

The [verification script](verify.sh) checks the [source inventory](Sources.sha256), compiles the [170 additional modules](proof.list) and runs a [declaration scan](FibreScan.lean) and fresh Lean kernel replay of the [combined proof](FibreAudit.lean). The scan covers 1,646 project proof modules and 26,498 exported constants, including 10,041 named theorems. The only axioms found are `propext`, `Classical.choice` and `Quot.sound`.

## Optional checks

In this directory run `python3 rank.py` with `python-flint` 0.9.0. The [script](rank.py) generates the first variation directly from the recurrence. It generates 4,771 nonzero coefficients, checks three explicit null vectors and verifies that the matrix with 900 columns has rank 897. It also checks the determinant used for the vertical case. It supplies no input to Lean. To rebuild the paper using Tectonic 0.16.9 with its cached bundle, run `SOURCE_DATE_EPOCH=1797811200 tectonic --only-cached --untrusted FiniteMotions.tex`.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. The [verification guide](../../../../../../../docs/Verification.md) describes the independent AI-assisted checks. Human peer review remains open.
