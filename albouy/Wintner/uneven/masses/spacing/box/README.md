# A fixed plane for four unequal masses

[Read the 15-page paper](FourMasses.pdf) · [Paper source](FourMasses.tex) · [Check the proof](#check-the-proof)

Can four escaping bodies with masses 1, 2, 3 and 4 keep forming a plane that turns, if their limiting velocities lie on one line?

**No, provided the four limiting velocities are distinct.** If the bodies are coplanar at every sufficiently late time, one fixed normal works throughout the motion. The masses can appear in **any order** along the velocity line. A common translation and drift of the system are allowed.

## Which motions does this cover?

Take positive masses and positive gravity. The motion must satisfy the spatial Newton equations without collisions on a connected open interval containing all sufficiently late times. For each label $i$, the limit of $q_i(t)/t$ must exist. Those four limits must be distinct points on one line. The positions themselves need never line up.

The [exact result](LineBox/Conclusion.lean#L43) also holds for a [small interval of ratios](LineBox/Conclusion.lean#L48). Number the bodies from 1 to 4. For a single positive scale $s$ we allow

$$
\left|m_i/s-i\right|\le 10^{-60}.
$$

The error bound is inclusive. It records the precision verified here. Larger perturbations may also work. This addresses a case of [Wintner’s question](../../../../README.md). It leaves open the general unpaired case and does not cover repeated limits, bounded motions or collisions.

## Why twelve orders matter

For these masses, the [spacing theorem](../README.md) leaves at most one possible pattern of gaps for each order of the labels, counting an order and its reverse together. Four labels give twelve such orders. The remaining patterns describe limiting velocities. Their existence as geometric configurations would be insufficient to produce a turning motion.

For each order, the Newton equations impose further conditions on the transverse offsets. [Two direction polynomials](LinePath/Elision.lean) leave five intervals to check. The [interval proof](LineBox/Conclusion.lean#L23) rules out all sixty possibilities by bounding the quantities needed in the next equations away from zero. In particular, an exceptional direction is tested separately before the five intervals are used. The [last step](LinePath/Orders.lean#L75) connects the ordered tests to [the original physical hypotheses](../../LineOpen/Theorem.lean).

## Check the proof

Start in the [Wintner directory](../../../../README.md). Use Bash, Elan with the [pinned Lean toolchain](../../../../lean-toolchain) and either `shasum` or `sha256sum`. Each script prints its output directory. Keep the outputs of the three preceding steps if you already checked them at this revision.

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
box=uneven/masses/spacing/box
lake env bash "$box/verify.sh" "$D" "$M" "$S" | tee box.log
B=$(sed -n 's/^Output directory //p' box.log)
test -f "$B/BoxAudit.olean"
```

The [last script](verify.sh) checks the [source inventory](Sources.sha256), builds [55 additional Lean modules](proof.list), runs the [declaration audit](BoxScan.lean) and replays [the combined proof](BoxAudit.lean) in the Lean kernel. This step can take hours. To split it, append `build` after `"$S"` in the final invocation, record `B` as above, then run the same script with `replay "$B"` after `"$S"`.

### Optional checks

[Changed inputs](checks/Changed.lean) test one valid calculation and twelve deliberate changes or unsafe operations. The command uses the same directories as above.

```bash
lake env bash -c '
  export LEAN_PATH="$4:$3:$2:$1:$LEAN_PATH"
  lean -j1 -DwarningAsError=true uneven/masses/spacing/box/checks/Changed.lean
' _ "$D" "$M" "$S" "$B"
```

Two Python checks use Python 3 with `mpmath` 1.3.0. The [generator](checks/propose.py) proposes numerical inputs and compares thirteen reconstructed Lean files byte for byte. Give it a directory name that does not exist. The [display check](checks/signs.py) reproduces the rounded figures and signs in the paper.

```bash
python3 -IB "$box/checks/propose.py" new-proposals
python3 -IB "$box/checks/signs.py"
```

The proof imports neither Python program. Lean verifies the interval arithmetic and the adequacy of the proposed inputs.

Ryan Duff directed this research. OpenAI Codex developed the argument, wrote the Lean proofs and prepared the paper. The [verification guide](../../../../../../docs/Verification.md) describes the independent AI-assisted checks. Human peer review remains open.
