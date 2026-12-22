# When can the plane turn in a four-body escape?

[Seven-page paper](Turning.pdf) · [Editable TeX](Turning.tex) · [Verification record](checks/Verification.md)

Four labelled positive masses move under Newtonian gravity in space. Assume an ordinary collision-free solution on an open interval containing a future ray, eventual coplanarity and four distinct collinear limits of position divided by time. A turn means that no fixed nonzero vector is perpendicular to every relative position throughout the interval.

* **Prescribed gaps.** Read the four limiting tips in order. When the middle gap is at least ρ times the larger outer gap, a turn exists exactly when the outer gaps agree and the mass list reads the same backwards. Here ρ is the positive root on page 1, between 1.431831618 and 1.431831619. Reversal then preserves distances and relative speeds throughout the interval.
* **Fixed masses.** Over all gaps and orders there are at most 672 classes of turning motions if the masses cannot form two equal pairs. With two pairs there is a continuum of inequivalent examples. Page 3 defines the comparison of entire motion tails, keeping labels fixed.

The threshold is sharp for excluding central velocity diagrams. Below it, the existence of a turn for an asymmetric central diagram remains open here. The upper bound of 672 need not be attained. These results cover a restricted case of Wintner’s problem.

## Find the proofs

The paper gives the argument, including the reduction to two scales and the finite rank and degree tests. It uses the direction and shear lemmas from the earlier work. The [source archive](Wintner.tar.gz) contains that work, the longer mathematical papers and all project sources from the [pinned Wintner directory](https://github.com/flyryan/three-body-lean/tree/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner). Page 7 links to the exact Lean declarations. The main entry points are

* [LineCluster.fixed_gravity](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineCluster/Physical.lean#L55), [physical](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineCluster/Physical.lean#L27) and [sharp](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineCluster/Sharp.lean#L74) for Theorem 1.
* [LineFibre.unpaired](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Physical.lean#L39), [continuum](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Dichotomy.lean#L29) and [finite_iff](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Dichotomy.lean#L59) for Theorem 2.

## Check the files

Run the following commands in this directory. On systems without `shasum` use `sha256sum -c SHA256SUMS`.

```bash
shasum -a 256 -c SHA256SUMS
bash verify.sh --inventory
```

The second command uses Python 3 to check the archive in memory against [all 2,197 file hashes](proof.sha256). It does no compilation.

## Replay the proof

Use Bash, Python 3, tar, Git, Elan and a SHA-256 utility. Allow network access for the pinned Lean 4.36.0 toolchain and Mathlib dependencies. In a writable copy of this directory run

```bash
bash verify.sh
```

The [wrapper](verify.sh) unpacks a new copy, fetches dependencies with Lake, then runs the six original verification scripts in order. Each stage uses the project outputs of its predecessors. Expect a substantial run. The Linux check took about two hours with a peak resident set of about 17.3 GiB. The outputs and stage logs stay in the new `replay.*` directory. The [manual commands](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md#check-the-proof) also work from the pinned checkout.

## Rebuild the paper

With Tectonic 0.17.0 and its cached bundle, run

```bash
SOURCE_DATE_EPOCH=1797811200 tectonic --only-cached --untrusted Turning.tex
```

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared this paper. The independent checks were AI-assisted. Human mathematical review remains open.
