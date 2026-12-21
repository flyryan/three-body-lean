# Four masses and three gaps

[Read the ten-page paper](Spacings.pdf) · [Paper source](Spacings.tex) · [Check the proof](#check-the-proof)

Draw the four limiting velocities from a common origin. Suppose their tips lie at distinct points on one line. Read the masses in order along that line.

**For masses in the order A, B, B, A, a turning plane is possible exactly when the two outside gaps are equal.** The two masses A and B may themselves be equal. For [any other order](LineCensus/Gaps.lean) there is at most one possible triple of gaps up to scaling. This leaves a necessary test for the remaining cases. It does not establish that an asymmetric central diagram can turn.

For example, take velocity coordinates 0, 1, 3 and 4. The gaps are 1, 2 and 1. With equal masses at the ends and equal masses in the middle, there are [both turning and fixed-plane examples](LineCensus/Motion.lean) with those very same velocities.

For a contrasting case, suppose the masses are proportional to 1, 2, 3 and 4. The [four-mass proof](box/README.md) rules out the last possible pattern in each of the twelve orders up to reversal. This also works throughout a small interval of mass ratios.

For unpaired masses the [shear and counting paper](profiles/Profiles.pdf) bounds the number of late motions at half shear and the shapes of the data at zero shear. A [bound on both scales](profiles/finite/README.md#why-672) then gives at most 672 late motions in all.

If all four masses may vary, [one polynomial](profiles/finite/sites/README.md#one-polynomial-for-all-masses) still vanishes on every normalized spacing that admits a turn. In particular, no mass list works near gaps 2, 1, 3.

## What turns and what is counted?

The bodies move under Newtonian gravity in space, with positive masses and gravity, on a collision-free open interval containing every sufficiently late time. Each position divided by time has the stated limit. The bodies are eventually coplanar. A turn means that no fixed normal works throughout the interval. This concerns the plane of the bodies. The limiting velocities can be collinear even when the bodies never line up on the chosen interval.

Choose each mass from the same list of $`H`$ distinct positive values. Choices can repeat. Count an assignment once if it admits a turn, however many motions realize it.

* **Hold the three positive gaps fixed.** At least $`H^2`$ [ordered assignments work](LineBalance/Threshold.lean) exactly when the two outside gaps agree, for every $`H\ge1`$. With at most two choices and matching outside gaps, [only the reflected orders work](LineBalance/TwoValues.lean).
* **Hold the ordered masses fixed.** Choose each gap from $`K`$ positive values. Exactly $`K^2`$ [triples work](LineCensus/Grid.lean) for the order A, B, B, A. In any other order at most $`K`$ work. At $`K\ge2`$ the two counts distinguish these cases.
* **Vary both.** With $`H`$ choices per mass and $`H`$ choices per gap, [the count grows](LineBalance/Scale.lean) like $`H^4`$ among $`H^7`$ inputs. The upper bound uses [one polynomial](../README.md) and has an unspecified constant.
* **Allow any order and ask for a noncentral example.** The [exact number](LineCensus/Count.lean) of labelled mass assignments is $`3H^2-2H`$. Those are the assignments admitting a partition into two equal pairs. This last count omits any assignment that could work only at central limits.

A diagram is central if computing attractions at the velocity tips gives one common scalar times their displacements from their center of mass. Outside a list of [at most twelve normalized distance tables](LineCensus/Dichotomy.lean) per mass list, reflection of the sites and masses gives an exact test. The number twelve counts orders up to reversal. The uniqueness argument uses the classical [Moulton theorem](https://doi.org/10.2307/2007159), with a [comparison proof](LineCensus/Maximum.lean) that also bounds errors in proposed sites.

This addresses part of [Wintner’s question](../../../README.md). It does not cover bounded motions, collisions or repeated limiting velocities. For other velocity diagrams see [the four-body test](../../../diagram/README.md).

## Check the proof

From the [Wintner directory](../../../README.md) use Bash, Elan with the [pinned Lean toolchain](../../../lean-toolchain), and `shasum` or `sha256sum`. Each script prints an output directory. Keep both previous directories for the third step.

```bash
set -eo pipefail
lake exe cache get
lake env bash uneven/verify.sh | tee uneven.log
D=$(sed -n 's/^Output directory //p' uneven.log)
test -f "$D/UnevenAudit.olean"
lake env bash uneven/masses/verify.sh "$D" | tee masses.log
M=$(sed -n 's/^Output directory //p' masses.log)
test -f "$M/PairedAudit.olean"
lake env bash uneven/masses/spacing/verify.sh "$D" "$M"
```

The [last script](verify.sh) compares [source hashes](Sources.sha256) before and after the check. It builds [26 additional modules](proof.list), runs the [declaration audit](BalanceScan.lean), and invokes a fresh kernel replay of the [combined proof](BalanceAudit.lean). No result relies on a trajectory simulation or an unverified numerical table.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. Independent AI-assisted checks are described in [the verification guide](../../../../../docs/Verification.md). Human peer review remains open.
