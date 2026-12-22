<a name="which-proof-should-i-run"></a>

# Verification of the formal statements

[Overview](START-HERE.md) · [Index](readers/INDEX.md) · [Build instructions](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#run-from-source)

The commands refer to [revision 3bc0efb7](https://github.com/flyryan/three-body-lean/commit/3bc0efb79d2d7df23feeadedf292c95b773aa80f) and use Git, elan and Bash. The Albouy packages and generated trajectory proofs have separate builds. A new build can require several gigabytes of downloads.

For a separate checkout, run the following commands in a directory with no existing `three-body-review` subdirectory.

1. `git clone --no-checkout https://github.com/flyryan/three-body-lean.git three-body-review`
2. `cd three-body-review`
3. `git switch --detach 3bc0efb79d2d7df23feeadedf292c95b773aa80f`

<a name="what-counts-as-a-check"></a>

## Evidence

* The theorem and the definitions used by its hypotheses specify its mathematical scope.
* Lean checks the file against its imports. The `#print axioms` reports list only propositional extensionality, classical choice and quotient soundness, or a subset.
* Ordinary `leanchecker` replays the target against imported declarations. With `--fresh` it replays the imported declarations as well. This checks the formal argument. It does not validate external numerical inputs.

## Checking one main theorem

The [main index](readers/INDEX.md) gives the source and module name of each linked Lean theorem. Substitute that module for `ThreeBody.Clock` in both commands, run at the repository root. Generated data and separate builds have the additional requirements below.

1. `lake build ThreeBody.Clock`
2. `lake env leanchecker --fresh ThreeBody.Clock`

The first command prepares the target and its imports. The second replays both. The [printed axiom reports](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/Audit.lean) are separate. For a result depending on an external calculation the acceptance test must also be checked.

## Moving planes

For [constant inclination](readers/PLANES.md), start at the repository root.

```sh
cd albouy/Inclination
lake exe cache get
lake env bash verify.sh
```

The [driver](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/albouy/Inclination/verify.sh) checks 78 named sources and the audit root `AuditAll`. For the [Wintner results](readers/PLANES.md#distinct-noncentral-limiting-velocities) use `albouy/Wintner` and fetch its cache once.

* **Distinct velocities and a noncentral diagram.** Run [`lake env bash verify.sh`](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/README.md) for `AuditBank`.
* **Two bodies sharing a velocity.** Start with [`lake env bash paired/verify.sh`](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/README.md). Save the directory it prints. Pass that directory to the [axis check](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/axis.sh) or the [existence check](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/arrival/README.md). The latter leads to the [prescribed triangle](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/triangles/README.md) and [angular rate](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/paired/rotor/README.md).
* **Only relative speeds given.** Use the [diagram test](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/diagram/README.md).
* **Velocities on a line.** Choose [offsets](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/shear/README.md), [equal](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/steps/README.md) or [unequal spacings](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/README.md). The [mass counts](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/README.md) use the unequal-spacing output. [Gap counts](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/README.md) need both outputs. The refinement executable is a separate extension.
* **Masses 1, 2, 3, 4 and nearby ratios.** The [fixed plane result](readers/SPACING.md#exclusion-for-masses-1-2-3-and-4) uses [four successive checks](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof). Keep all three earlier output directories. The fourth check adds 55 modules and replays all 1,340.

A rational evaluation illustrates the mathematical test. [Some inputs are inconclusive](readers/SPACING.md) by design.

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

The main project uses Lean 4.36.0. With the [pinned dependencies](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/lake-manifest.json), the [order-20 theorem](readers/SIZE.md) has the following check in the repository root.

1. `lake build ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`
2. `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`

[Exact declarations](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twenty.md#check-the-proofs) · [Known-energy case](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SharpOrders.md#check-the-proofs) · [Whole-library verification and axiom reports](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/verify.sh). The last script replays the library files against their imports. Neither orbit reconstruction check depends on a Burrau trajectory file.

## Falls and close passes

The [main-module commands](#checking-one-main-theorem) apply to the [middle-body rule](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61) in `ThreeBody.LongestSide`.

* [First fall](readers/FALLS.md) uses `ThreeBody.ReleaseCongruence` for uniqueness and `ThreeBody.OneCutoff` for the size test. `ThreeBody.PhysicalAlignment` covers the different ejection question.
* [Seven close passes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md#what-was-checked-and-where) requires running a numerical checker to discharge its input test. [Commands and controls](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range)
* [The 19,640th pass](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md#check-or-challenge-the-result) uses the separate kernel certificates in `ThreeBody.WaveSevenResults`. The [waiting-time law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md) uses `ThreeBody.SpatialWaitResults`.

The [verification boundary](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#where-the-proofs-stop) lists the wider numerical ranges and physical estimates that remain conditional.
