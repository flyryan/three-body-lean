# How many motions can turn?

[Read the 25-page paper](Profiles.pdf) · [Paper source](Profiles.tex) · [Check the proof](#check-the-proof)

Four bodies escape. Their four limiting velocities, drawn from a common origin, end at different points on one line. At every sufficiently late time the bodies themselves lie in a plane. Can the orientation of that plane keep changing?

Equal masses in opposite pairs can give a turn. For other masses, [two bounds](LineZero/Physical.lean#L33) restrict the possibilities. **Whether even one such motion exists for unpaired masses remains open.**

## What is counted?

Fix gravity and the four positive masses. Call the masses unpaired if there is no way to divide the labels into two pairs of equal mass. This includes the case of three equal masses and one different mass.

Subtract the linear motion and its logarithmic correction. An offset across the velocity line can come with a proportional shift along it. The coefficient of this shift in the coordinates on page 2 is the **shear**. If the masses are unpaired and there is no fixed plane, only two cases remain.

* **Nonzero shear.** Its magnitude must be $1/2$. There are at most [96 late motions](LineNormal/Physical.lean#L23), including [at most eight per order](LineNormal/Eight.lean#L46) of the four velocities up to reversal. A [single change of coordinates](LineNormal/Change.lean#L18) may change the origin, axes, drift, time origin and Newtonian scale. All four labels must then match in both position and velocity at every sufficiently late time.
* **Zero shear.** At most [36 pairs of columns](LineZero/Physical.lean#L22) describe the relative speeds and transverse offsets, [at most three per order](LineZero/Census.lean#L22). This calculation leaves two positive scales free. The [companion paper](finite/FiniteMotions.pdf) bounds the choices of those scales and obtains [at most 576 late motions at zero shear](finite/LineFibre/Physical.lean#L43).

At both shear values, [the polynomial restriction on gaps](finite/sites/README.md) applies even if the masses vary. Its proof uses both volume calculations.

For masses proportional to 1, 2, 3, 4 and near those ratios the [separate interval proof](../box/README.md) excludes both cases.

## When is a turn possible?

Fix a shear whose magnitude differs from both **zero and one half**. Choose any positive masses and prescribe four distinct limiting velocities on a line. Read the labels in their order along the line. The [necessary and sufficient test](LineBridge/Results.lean#L66) has three conditions.

1. The two outside masses agree.
2. The two inside masses agree.
3. The outside velocities have the same midpoint as the inside velocities.

In that case [the same central reflection](LineBridge/Results.lean#L37) pairs positions and velocities throughout the given interval. If the offsets are prescribed too, the [test for the full data](LineBridge/Results.lean#L78) includes the offset midpoint, the specified shear and the absence of a common fixed normal.

At shear zero or either sign of a half, the three conditions still suffice when the offsets are free. The bounds above describe what may happen if the conditions fail and the masses are unpaired.

All the results here assume ordinary collision-free solutions of the spatial Newton equations with positive gravity on a connected open interval containing a future ray. The limiting velocities are specified by the limits of position divided by time. Existence means a solution on some future ray. It makes no promise about any earlier launch date.

## Check the proof

Start in the [Wintner directory](../../../../README.md). Use Bash, Elan with the [pinned Lean toolchain](../../../../lean-toolchain) and either `shasum` or `sha256sum`. If you already built the [spacing proof](../README.md) at this revision, keep the three output directories and use the last two commands.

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
lake env bash "$profiles/verify.sh" "$D" "$M" "$S"
```

The [script](verify.sh) verifies [the input inventory](Sources.sha256), compiles the [191 additional modules](proof.list), scans the declarations and runs a fresh kernel replay of [the combined proof](ZeroAudit.lean). The declaration audit covers 1,476 proof modules and 23,564 exported constants, including 8,832 named theorems. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` occurred. The largest polynomial checks can require several GiB of memory. No external numerical table or Python computation is needed.

Ryan Duff directed this research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. The [verification guide](../../../../../../docs/Verification.md) describes the independent AI-assisted checks. Human peer review remains open.
