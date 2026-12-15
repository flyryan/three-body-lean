# Reproduce the order-five prediction

[What the calculation predicts](../../docs/Boxes.md) · [All formal statements](../../docs/AuditBoxes.md) · [Toolchain setup](../../docs/Verification.md)

For the exact count of 22 collision velocities and an executable forecast, [check the order-seven proof](../moments/README.md).

Use the repository root. The first two commands check the theorem and all dependencies in Lean. They use the source files committed in the repository.

```sh
lake build ThreeBody.WaveFiveResults
lake env leanchecker --fresh ThreeBody.WaveFiveResults
```

For the underlying collision count alone, use `WaveFiveCount` in place of `WaveFiveResults` in both commands. A fresh replay can take several minutes and several gigabytes of memory.

## What to inspect

* [Fixed speed and the limiting velocity](../../ThreeBody/WaveFiveLaunch.lean#L20). Inspect the physical predicate [`selects`](../../ThreeBody/SpaceFlyoutLinkMonotone.lean#L33) as well as the rational inequality.
* [The forecast for the entire right interval](../../ThreeBody/WaveFiveDates.lean#L30) and [its precise meaning](../../ThreeBody/SpaceFlyoutMomentsForecast.lean#L40). The upper bound on the minimum permits a collision.
* [The count](../../ThreeBody/WaveFiveCount.lean#L31). Each collision setting gives a distinct launch. [How the pass indices correspond to actual physical contacts](../../ThreeBody/SpaceFlyoutMomentsConsecutive.lean#L82).
* [Finite probability bounds](../../ThreeBody/WaveFiveResults.lean#L24) and [what rounding may do](../../ThreeBody/WaveFiveFinite.lean#L24). The [two sets of nominal launches](../../ThreeBody/WaveFiveRobust.lean#L31) give deterministic guarantees for every allowed perturbation.
* [Twelve checks with deliberately altered inputs](../../ThreeBody/WaveFiveControls.lean). They include a wrong sign, an altered coefficient and a narrower velocity interval. A rejection means the particular check fails to certify the stated claim.

## Regenerate the eight numerical modules

Run this optional check after the build. It needs Python 3 and uses only the standard library. It creates a temporary directory and leaves the proof sources untouched.

```sh
python3 -B checks/wavekernel/reproduce.py
```

[The script](reproduce.py) checks the finite probability arithmetic using rational numbers. It runs [the Lean exporter](WaveExport.lean) at order five and checks the SHA-256 digest of the output.

```text
69f1605e9d1caba7aa165264b261f6d50331a16d716d5344d798f28ce482681b
```

[The generator](assemble.py) builds eight modules from this output. The check compares each module with the committed bytes, then changes one endpoint in a temporary copy and checks that the comparison detects it.

* [The rational input](../../ThreeBody/WaveFiveInput.lean) contains the proposed coefficients and residual bounds.
* [The first force](../../ThreeBody/WaveFiveLo.lean) and [the second force](../../ThreeBody/WaveFiveHi.lean) check the two square-root approximations.
* [The field](../../ThreeBody/WaveFiveField.lean), [the derivatives](../../ThreeBody/WaveFiveRates.lean) and [the residual bound](../../ThreeBody/WaveFiveSeal.lean#L34) verify the proposed polynomial.
* [The launch](../../ThreeBody/WaveFiveLaunch.lean) and [the two intervals](../../ThreeBody/WaveFiveBoxes.lean) connect the calculation to the physical motion.

The [direct forward calculation](../../ThreeBody/WaveFiveForward.lean#L19), [dates](../../ThreeBody/WaveFiveDates.lean), [count](../../ThreeBody/WaveFiveCount.lean) and [probability](../../ThreeBody/WaveFiveResults.lean) use these modules. The kernel checks the numerical reductions with `decide +kernel` and the mathematical implications. Neither the exporter, Python generator nor byte comparison supplies a proof assumption.

For more digits, see the [higher-order runtime calculations](../wave/README.md).
