# How far apart will the surviving pair be?

[Project](../README.md) · [3–4–5 dates](Estimate.md#three-dates-in-each-direction) · [3–4–5 turns](Burrau.md) · [36–77–85](Second.md) · [Check the proofs](#reproduction)

**At time 1,000 in Burrau’s triangle, the two heavier bodies are between 0.647 and 0.803 apart.** Just 0.1318 time units earlier, their separation was below 0.284. At time 1,000.2983 it exceeds 1.095.

We obtain those bounds from one verified state at time 72. The proof skips over a thousand close passes without integrating the intervening motion step by step. It also counts every local minimum and maximum of the distance. The same method works for a second triangle with different masses and a different time range.

* **[3–4–5](Burrau.md), time 72 to 1,000.** The distance reaches 1,079 local minima and 1,079 local maxima. Each predicted time is accurate to within 0.024.
* **[36–77–85](Second.md), time 67 to 200.** There are 17 local minima and 16 local maxima. Each predicted time is accurate to within 1.21.

Both counts apply separately **forward and backward from release**. Every stationary time in the window belongs to the list. A turn means an extremum of the separation on the full time axis. Cutting off the count at an endpoint creates no extra turn.

## What is known at the start

Use Newtonian gravity with $`G=1`$. In each example the bodies start at rest at the corners of a right triangle. Each mass equals the length of the opposite side. We use the coordinates on the linked pages. Lean also covers independent changes in all nine position and nine velocity coordinates, including out-of-plane changes. The allowed change per coordinate is at most $`2^{-1200}`$ for 3–4–5 and $`2^{-152}`$ for 36–77–85. The masses and gravity stay fixed.

The proof first verifies a finite trajectory from those starts. This uses the [3,896-step proof to time 72](../docs/Kernel.md) and the [410-step proof to time 67](../docs/RightTriangle.md). The outward motion of the lightest body limits its further pull on the other two. We use that limit to bound the phase of the pair and its rate of change. This gives the distance at a chosen time and a way to exclude missed turns between observations.

For the past, apply the same estimates with all initial velocities reversed. A perturbed trajectory need not retrace itself.

## How the forecast works

Stefan Ernst’s [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) describes how to use an instantaneous ellipse and one scalar equation to predict a later separation. His [spatial example](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/SurvivorExample.lean#L71-L74) starts very far from the third body.

The corresponding [launch conditions](Estimate.md#direct-test) exclude both triangles here, even if we change units or wait longer. The orbits of the pairs are also highly eccentric, so some near passes are short. We bound a corrected energy and track an angle without dividing by the eccentricity. The [derivation](Estimate.md#estimating-the-oscillation-without-reconstructing-the-orbit) explains why this works and how uncertainty grows. We used the published idea and developed separate proofs. No proof files or programs from that project are needed here.

The date bounds and timing errors cover the indicated windows. The phase allowance grows with time from the chosen state. We make no uniform timing claim for arbitrarily distant dates or for other right triangles.

## Lean statements

| Result | Statements | Definitions |
|---|---|---|
| 3–4–5 distances | [Ephem.rest and Ephem.spatial](EphemResult.lean) | [Three dates](Ephem/Dates.lean) |
| 3–4–5 turns | [Drive.rest and Drive.spatial](DriveResult.lean) | [Counts](Drive/Count.lean) and [ordered list](Drive/Table.lean) |
| 36–77–85 distances and turns | [Bravo.rest and Bravo.spatial](BravoResult.lean) | [Six dates](Bravo/Windows.lean) and [all 33 turns](Bravo/Rows.lean) |
| Limits of the earlier test | [Both exclusions](EphemCases.lean) | [Unit-independent inequality](Ephem/Scale.lean) |

The statements about motion include existence and uniqueness on the entire time axis and a positive lower bound on all three pair distances. The date and turn estimates describe the two heavier bodies.

## Reproduction

This proof package has its own build. It uses the same Lean toolchain and mathlib revision as the main project. The lengthy step is regenerating the two verified trajectories. If both builds already exist, keep them.

1. From the repository root, follow [the project build instructions](../docs/Verification.md#run-from-source). Build the full [3–4–5 proof](../docs/Kernel.md#reproduction) in `.local/burrau-proof` and the [36–77–85 proof](../docs/RightTriangle.md#reproduction) in `.local/right-proof`. The two-step smoke test is insufficient.
2. Build the additional library imports and check this package. Use Python 3.12 or later, Bash and either `sha256sum` or `shasum`.

```sh
lake build ThreeBody.SpatialPassageFirst ThreeBody.SpatialPassageSecond
lake env bash forecasts/verify.sh
```

For other output names set `BURRAU_PROOF` and `RIGHT_PROOF` to the two build directories. The [script](verify.sh) checks [source hashes](Sources.sha256), copies the final eight 3–4–5 steps to a fresh local directory and reproduces the tighter endpoint. Lean verifies those eight steps and their join with the first 81 blocks. The script builds the forecast modules, audits the axioms and replays the combined proof and its dependencies in a fresh kernel. Both flights are required even if you are reading just one result.

To separate compilation from replay, run `lake env bash forecasts/verify.sh build`. Keep the directory it prints. For example, if the printed name is `.local/forecast.ABCDEFGH`, run `lake env bash forecasts/verify.sh replay .local/forecast.ABCDEFGH`. Build alone omits the fresh replay.

[Verification notes](Checks.md) distinguish the kernel proof from the optional arithmetic and floating-point tests. Ryan Duff directed this investigation. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared these notes. The separate computational review was AI-assisted. No claim of human peer review or priority is made.
