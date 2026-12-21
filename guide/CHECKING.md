# Which proof should I run?

[Start here](START-HERE.md) · [Results by question](readers/INDEX.md) · [Build instructions from the project](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#run-from-source)

Use the [published revision 3bc0efb7](https://github.com/flyryan/three-body-lean/commit/3bc0efb79d2d7df23feeadedf292c95b773aa80f). The commands below are for **your own checkout of that revision**, with Git, elan and Bash available. Start each example in its indicated directory. Fresh builds can download several gigabytes. Pick **one** route. A build of the main library alone leaves out the separate Albouy projects and generated trajectory proofs.

If you already have that checkout, skip the next three steps. Otherwise start in an empty working directory. This creates a separate review copy.

1. `git clone --no-checkout https://github.com/flyryan/three-body-lean.git three-body-review`
2. `cd three-body-review`
3. `git switch --detach 3bc0efb79d2d7df23feeadedf292c95b773aa80f`

## What counts as a check?

* **Read the statement.** Follow a theorem link. Look for hypotheses before the colon and inside any named predicates.
* **Build and inspect.** Lean checks the file against its imports. `#print axioms` reports the principles the declaration depends on. The standard reports list only propositional extensionality, classical choice and quotient soundness or a subset. The report cannot tell you whether a definition matches the physical question.
* **Replay.** Ordinary `leanchecker` checks the target against its imports. `--fresh` also replays the imported declarations. A successful replay of a conditional theorem leaves the hypotheses to establish. Running an interpreter on a data file and having the kernel evaluate that data are different checks.

## Checking one main theorem

Open a [topic](readers/INDEX.md) and expand **Run the Lean check** for its commands. If the result uses generated data, follow **Rebuild** instead. A file named `ThreeBody/Clock.lean` is the module `ThreeBody.Clock`. In the project root, with its pinned packages available, run these commands using that module name.

1. `lake build ThreeBody.Clock`
2. `lake env leanchecker --fresh ThreeBody.Clock`

The first prepares all required imports. A checkout without compiled dependencies will need to obtain or build them. The second replays the target and its dependencies. The [printed axiom checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Audit.lean) are separate. This pattern applies to files **inside the main ThreeBody directory**. Top-level flight files, generated inputs and the separate problem packages have their own routes below. Where a topic links to a calculation, read its evidence requirements before relying on a numerical answer.

## Moving planes

For the [constant inclination result](readers/PLANES.md), open a shell in the repository root. This is the shortest self-contained Albouy proof route here.

```sh
cd albouy/Inclination
lake exe cache get
lake env bash verify.sh
```

The [driver](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/verify.sh) checks 78 named sources and the audit root `AuditAll`. For the [Wintner results](readers/PLANES.md#different-dots-with-a-noncentral-shape), use `albouy/Wintner` as the working directory instead. Fetch that package’s cache once. Each route below starts there.

* **Distinct velocities and a noncentral diagram.** Run [`lake env bash verify.sh`](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/README.md) for `AuditBank`.
* **Two bodies sharing a velocity.** Start with [`lake env bash paired/verify.sh`](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/README.md). Save the directory it prints. Pass that directory to the [axis check](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/axis.sh) or the [existence check](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/arrival/README.md). The latter leads to the [prescribed triangle](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/triangles/README.md) and [angular rate](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/rotor/README.md).
* **Only relative speeds given.** Use the [diagram test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/diagram/README.md).
* **Velocities on a line.** Choose [offsets](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/README.md), [equal](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/README.md) or [unequal spacings](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/README.md). The [mass counts](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/README.md) use the unequal-spacing output. [Gap counts](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/README.md) need both outputs. The refinement executable is a separate extension.
* **Masses 1, 2, 3, 4 and nearby ratios.** The [fixed plane result](readers/SPACING.md#can-we-rule-out-a-turn-for-masses-1-2-3-and-4) uses [four successive checks](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof). Keep all three earlier output directories. The fourth check adds 55 modules and replays all 1,340.

An executable test with a particular rational input gives an example. The proof of what its possible answers imply is a separate theorem. [See examples where a test leaves the question open](readers/SPACING.md).

## Algebraic conditions

The [earlier package](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/README.md) in `albouy/problem3/lean` has its own verification script for hypersurfaces. The broader questions about [one ordinary trajectory](readers/IDENTITIES.md) use a different starting directory.

```sh
cd albouy/problem3
cd ordinary/lean
lake exe cache get
lake env bash verify.sh
```

Keep the absolute path of the directory printed by the [ordinary build](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/ordinary/Verification.md). From that same working directory choose **one** extension below. Replace `/path/to/verified-build` with the actual path. Each script can also build its prerequisite when called without a path.

* `lake env bash ../../line/lean/verify.sh /path/to/verified-build`
* `lake env bash ../../time/lean/verify.sh /path/to/verified-build`
* `lake env bash ../../dates/lean/verify.sh /path/to/verified-build`

These cover [a fixed line](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/line/Verification.md), [explicit time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/time/README.md) and [several dates](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/problem3/dates/README.md). The several-dates driver compiles the one-time extension itself. The earlier hypersurface build cannot substitute for the ordinary build.

## Escape and forecasts

[Burrau from rest](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#reproduction) and [36–77–85 from rest](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md#reproduction) each have a full procedure for preparing numerical data, checking every step in Lean and joining the blocks. The second uses only nine blocks and makes a shorter first test. A two-step Burrau smoke test cannot establish escape.

For the [combined forecasts](readers/ESCAPE.md), first complete **both** flight checks in the specified directories. Then run these commands from the root.

1. `lake build ThreeBody.SpatialPassageFirst ThreeBody.SpatialPassageSecond`
2. `lake env bash forecasts/verify.sh`

The [driver](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/verify.sh) checks a tighter endpoint, builds the forecast modules, audits the axioms and replays the combined root. The optional [independent arithmetic checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Checks.md) are additional evidence.

## Reading a collision

The main project uses Lean 4.36.0. In its root, with the [pinned dependencies](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/lake-manifest.json) available, here is one focused check for the [order-20 result](readers/SIZE.md).

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`

[Inspect the exact declarations](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md#check-the-proofs) and [check the known-energy case](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md#check-the-proofs). To check the whole main library and its axiom reports, use the [root script](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/verify.sh). It replays each library file against its imports. Neither procedure needs the Burrau trajectories.

## Falls and close passes

Use the [single-file instructions](#checking-one-main-theorem). For example, the equal-mass [middle-body rule](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61) is in `ThreeBody.LongestSide`.

* [First fall](readers/FALLS.md) uses `ThreeBody.ReleaseCongruence` for uniqueness and `ThreeBody.OneCutoff` for the size test. `ThreeBody.PhysicalAlignment` covers the different ejection question.
* [Seven close passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md#what-was-checked-and-where) requires running a numerical checker to discharge its input test. [Commands and controls](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range)
* [The 19,640th pass](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md#check-or-challenge-the-result) uses the separate kernel certificates in `ThreeBody.WaveSevenResults`. The [waiting-time law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md) uses `ThreeBody.SpatialWaitResults`.

The [verification boundary](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#where-the-proofs-stop) identifies the larger ranges and physical estimates still open. Replaying a theorem provides a mechanical check of its formal claim. Assessing whether it answers the intended scientific question requires reading its assumptions.
