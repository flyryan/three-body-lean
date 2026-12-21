# Four velocities on a line

[Read the paper](VelocitySites.pdf) · [Paper source](VelocitySites.tex) · [Check the proof](#check-the-proof) · [Reproduce the arithmetic](volumes.py)

Four bodies fly apart. Draw their limiting velocities from one origin. Suppose the four tips are distinct points on a line. If the **positions** stay coplanar at every sufficiently late time, when can the plane change orientation?

* With successive velocity gaps **2, 1, 3**, [one fixed normal works](LineAdapt/Physical.lean#L42) for every choice of positive masses and gravity. This remains true in a [whole neighborhood](LineCurve/Around.lean#L17) of these spacings.
* With gaps **2, 3, 2**, a turn exists [exactly when the masses read the same backwards](LineCluster/Physical.lean#L55). For instance, 1, 2, 2, 1 works. Keep the same four masses in order 1, 1, 2, 2 and every such motion has a fixed normal.

We use ordinary, collision-free Newtonian solutions in space on a connected open time interval containing a future ray. The limits are positions divided by time. A turn means that no one nonzero vector is perpendicular to every relative position throughout that interval. The center of mass may drift. The examples impose no conditions on the past before the interval.

## One polynomial for all masses

Read the tips in order, shorter outer gap first. Normalize the coordinates to $0,2,u,v$. [One nonzero integer polynomial](LineCurve/Barrier.lean#L26) vanishes at every pair $(u,v)$ that admits a turn, even if the masses vary. It is nonzero at $(3,6)$. Its nonzero set is [open and dense](LineCurve/Barrier.lean#L57).

The proof gives [finite polynomial tests](ExitTest/Result.lean#L18) for the velocities and corrected position offsets, including an existence direction. It then uses two exact volume calculations to exclude a turn. We have not computed the exceptional polynomial or the size of the neighborhood. A zero of the polynomial alone does not establish existence.

On the line $v=u+2$, matching the masses in reverse order gives actual turns. Except at finitely many points along this line, [a nearby diagram permits a turn for some masses](LineMirror/Local.lean#L30) exactly when the outer gaps agree. The paper also gives a [dense set of rational inputs](LineCluster/Grid.lean#L33) with an exact test and a [count for finite lists](LineMirror/Menu.lean#L64) of masses and gaps.

## A sharp spacing threshold

Call the three consecutive gaps $a,b,c$, in either order along the line. Let $\rho$ be the unique positive root of

$$
2+5\rho+4\rho^2-\rho^3-2\rho^4-\rho^5=0 .
$$

The [root](LineCluster/Root.lean#L52) lies between 1.431831618 and 1.431831619. When $b\ge\rho\max(a,c)$, a turn exists for the given masses and positive gravity exactly when $a=c$, $m_0=m_3$ and $m_1=m_2$. In every such turn the [same reversal](LineCluster/Physical.lean#L27) preserves all distances and relative speeds at all times.

The threshold is sharp for [excluding central velocity diagrams](LineCluster/Answer.lean#L29). Below it, with equal outer gaps, [four different masses](LineCluster/Sharp.lean#L74) can make the accelerations at the tips affine in their coordinates. It remains open here whether any such asymmetric central diagram allows a turn. The [earlier count](../README.md) bounds the number of late motions at fixed unpaired masses. [Wintner's question](https://arxiv.org/pdf/1305.3191#page=3) in general remains open here.

## Check the proof

Start in the [Wintner directory](../../../../../../README.md) with Bash, Elan, the [pinned toolchain](../../../../../../lean-toolchain) and either `sha256sum` or `shasum`. Use the same checkout throughout. If you already have the first five verified output directories at this revision, use their paths for `D`, `M`, `S`, `P` and `F` and run the last command.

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
lake env bash uneven/masses/spacing/profiles/finite/verify.sh "$D" "$M" "$S" "$P" | tee finite.log
F=$(sed -n 's/^Output directory //p' finite.log)
test -f "$F/FibreAudit.olean"
lake env bash "$profiles/finite/sites/verify.sh" "$D" "$M" "$S" "$P" "$F"
```

The [verification script](verify.sh) checks the [source inventory](Sources.sha256), compiles [165 new modules](proof.list), [scans declarations](ClusterScan.lean) and replays the [combined proof](ClusterAudit.lean) in the Lean kernel. The scan covers 1,811 project modules with 29,532 exported constants, including 11,298 named theorems. The only axioms found are `propext`, `Classical.choice` and `Quot.sound`.

## Optional checks

From this directory run `python3 volumes.py` with Python 3.12 or later and `python-flint` 0.9.0. The [script](volumes.py) regenerates the matrix at 31, the polynomial identity at 67 and all five singular tests. It supplies no input to Lean. To rebuild the PDF with Tectonic 0.16.9 and its cached bundle, run `SOURCE_DATE_EPOCH=1797811200 tectonic --only-cached --untrusted VelocitySites.tex`.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. The [verification guide](../../../../../../../../docs/Verification.md) describes the independent AI-assisted checks. Human peer review remains open.
