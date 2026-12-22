# What if the limiting velocities lie on a line?

[Experimental catalogue](../README.md) · [Reviewed paper](../../papers/escape/Escape.pdf) · [Verified statements](../../papers/escape/Statements.md) · [35 new steps](Steps.md) · [Arithmetic tests](Computations.md)

**Development only.** The published paper ends at step 715 and its two replays include the preparatory modules through 720. This directory adds 85 mathematical modules and 35 diagnostic roots, in [compilation order](modules.txt). The source files and individual development checks reached 755. The extension lacks a combined declaration audit, a fresh replay and an independent build, statement review and replay. No broader classification in this directory should be cited as a result of the paper.

## Proposed statement

Assume a centered ordinary three-body motion on an open interval containing a future ray, with positive masses and gravitational constant. The successive relative positions divided by time tend to the differences of three distinct velocity tips. The proposed [entry condition](proof/TipCriterionShape.lean#L10) excludes a diagram on which the unit gravitational acceleration differences are proportional to the velocity differences. This excludes the central collinear case and equilateral triangles. It allows **noncentral collinear** tips.

The draft asks whether the polynomial equations on the motion recover the whole physical level at fixed energy and angular momentum, or its fixed plane slice. The [exceptional launch test](proof/TipCriterionFinal.lean#L15) checks a common line of positions and velocities for collinear tips, and a persistent two-side symmetry for triangular tips. [Classification and prime families](proof/TipOutcomeRegular.lean) require the displayed shell and exclusion hypotheses.

A second question is how often a containing family can admit only finitely many velocities at the observed positions. In the [collinear draft](proof/RayOutcomeFinal.lean), the family lies in one physical joint level, is preserved, is algebraic on that energy and contains the observed state. The draft seeks the one-date bound under these hypotheses. The [combined statements](proof/TipOutcomeFinal.lean) separate generic finiteness on a prime family from two actual observations of finite fibres. Dropping these distinctions would change the question.

## What remains to check

1. Follow the [working argument](StraightExitPlan.md) from the shifted force terms to the poles. Check the nonzero denominators and repetitions in the limit.
2. Audit [the angular restriction](proof/RayLockFinal.lean), [slope isolation](proof/RaySingleFinal.lean) and [the final contradiction](proof/RayStrictFinal.lean). In particular the first two transverse readings can vanish together. [A small example](Computations.md#three-distinct-poles) shows why the second test matters.
3. Check the passage back to physical motions, all cyclic labelings, the permanent-line case and the hypotheses for the velocity conclusions. Compare the resulting statements to the definitions of preservation, the joint level and generic finiteness.
4. Audit every declaration and independently rebuild and replay the exact inputs. The finite-field checks only test specific calculations.

## Inspect the draft

Keep the extension separate from the [checked package](../../papers/escape/README.md#reproduce-the-proof). After building that package in a writable checkout, save its absolute `New output at` directory as `PREFIX`. From the repository root the following commands illustrate a source check. They do not modify the prefix and do not constitute the missing audit or replay.

```bash
set -eu
test -f "$PREFIX/RateBoundAudit.olean"
export PREFIX
export DRAFT="$PWD/experiments/escape"
export DEST="$(mktemp -d)"
cd papers/escape
lake env bash -eu -c '
  export LEAN_NUM_THREADS=1 LEAN_PATH="$DEST:$PREFIX:$LEAN_PATH"
  while IFS= read -r m
  do
    lean -j1 -DwarningAsError=true -R "$DRAFT/proof" \
      -o "$DEST/$m.olean" "$DRAFT/proof/$m.lean"
  done < "$DRAFT/modules.txt"
'
```

The [earlier development archive](../archive/README.md) preserves supporting calculations and notes. The published [escape verification record](../../papers/escape/Verification.md) is the authority for the scope of the completed checks.
