# How far apart will the remaining pair be?

[Start here](../START-HERE.md) · [Escape paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [How to check both forecasts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

Watch the two heavier bodies in Burrau’s triangle. Their separation changes sharply around time 1,000.

| Time from release | Proved separation |
| --- | --- |
| 999.8682 | Below 0.284 |
| 1,000 | Between 0.647 and 0.803 |
| 1,000.2983 | Between 1.095 and 1.102 |

Why can the proof skip so many revolutions and still tell a close pass from a wide one? It answers two questions in turn. First, can the pair survive? Second, where will the bodies be in their cycle?

## Will the pair stay together?

Set the gravitational constant to one. Put a mass of 3 opposite the side of length 3, a mass of 4 opposite the 4, and a mass of 5 opposite the 5. Let go from rest. For the second experiment replace those numbers by 36, 77 and 85.

**In each experiment the lightest body escapes in both directions of time. The other two stay bound.** The motion is unique for all real times. The calculation follows the first triangle to time 72 and the second to time 67. The last column gives a lower bound on every pair distance for all time.

| Masses | Steps | Gap bound |
| --- | --- | --- |
| 3, 4, 5 | 3,896 | 1/2500 |
| 36, 77, 85 | 410 | 1/1000 |

A program proposes bounds on the path between successive times. Lean checks those bounds, including the space between samples. At the last step a different argument takes over. The departing body is moving out fast enough that its future pull on the pair can be bounded for all remaining time.

Imagine taking away as much spin from the pair as that pull could possibly remove. Enough remains to prevent a head-on collision. A separate energy estimate keeps the pair from flying apart. Both safeguards matter. A proof that one body escapes can still allow the other two to collide.

* **3–4–5.** [Exact plane theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L163) · [Spatial theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L124) · [Build all 82 blocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#reproduction)
* **36–77–85.** [Exact and spatial theorems](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/RightTriangle.lean#L15-L27) · [Run the shorter check](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md#reproduction)
* **For a different triple.** [Energy and spin test](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md#the-test-using-the-pairs-energy) · [The extra condition beyond Lemma 6](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md#comparison-with-lemma-6) · [Lean statement](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTidalEscape.lean#L90) · [Library check](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Verification.md#run-from-source)

For the general test let a, b, c be the positive masses, a the departing one, and G positive. After the distance, outward speed and energy tests pass, use L as an upper limit on pair separation, d as the starting clearance from the region occupied by the pair and v as a lower bound on outward speed. The pair’s specific angular momentum is the length of the cross product of relative position and relative velocity. Its possible loss is at most **3GaL²/(4vd²)**. If the initial amount exceeds this by j > 0, the separation stays above **j²/(2G(b+c))**. These are sufficient tests. Other right triangles need their own checks.

## Where are they in the cycle?

A bound pair with nonzero spin would follow an ellipse if left alone. Here the third body keeps pulling, so even a small error in the estimated period can shift the time of the thousandth close pass. The proof bounds how much the energy can change after accounting for the leading part of that pull. This controls the rate around the orbit. An increasing angle then locates the near and far turns. Checking the direction of crossing at every possible turn rules out a missed extra one.

**Burrau.** A tighter check of the final eight steps supplies the state at 72. From 72 to 1,000 there are exactly 1,079 local minima and 1,079 local maxima of the pair distance. Each predicted time is within 0.024. The first table gives the separate three-date forecast.

[Derivation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Estimate.md#three-dates-in-each-direction) · [Dates in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/EphemResult.lean#L29) · [Counting argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Burrau.md#why-this-finds-every-turn) · [Count in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/DriveResult.lean#L30) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

**36–77–85.** The second pair is more than 12.32 apart at 98.15, yet less than 5.1 apart at 102.11. Between 67 and 200 there are 17 minima and 16 maxima, with errors at most 1.21 in the predicted times. Counting both sorts of turns gives 33, including no artificial endpoint turns.

[Six dates and the argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Second.md) · [Dates and turns in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/BravoResult.lean#L14) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

The bounds work forward and backward separately. They allow independent changes in each of 18 initial position and velocity coordinates, including out of plane, up to 2⁻¹²⁰⁰ for Burrau or 2⁻¹⁵² for the second release. Reversing a perturbed launch reverses its initial velocities. The two lists of turn times can differ. The timing errors apply only to the stated windows.

## How does Stefan Ernst’s idea enter?

Stefan Ernst’s [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) uses a snapshot and a single equation for a later position in the cycle. His [worked example](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/SurvivorExample.lean#L71-L74) illustrates how far ahead one can look under its hypotheses.

The [launch test](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/Survivor.lean#L17-L22) requires squared eccentricity at most 9/16. For these elongated orbits the squared eccentricity from the certified dates onward is at least 1,751/1,800 and 104,129/104,976, respectively. Waiting cannot fix the mismatch.

Could an earlier observation work? His [other launch conditions](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/TidalBudget.lean#L19-L25) would keep a dimensionless quantity at least 1/8 forever. Multiply the pair’s specific angular momentum by the escaping body’s speed relative to the pair’s center of mass. Divide by G times the pair’s combined mass. For these flights even the upper limit of that quantity at late times is at most 7/60, below 1/8. Changing units cannot help.

The forecasts use the idea with different estimates. They import no code from Ernst’s project.

[Compare the inequalities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Estimate.md#direct-test) · [Both exclusions in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/EphemCases.lean#L26-L41) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

**Evidence boundary.** The exact examples and the tiny spatial neighborhoods above include the numerical checks in Lean. The [wider Burrau test at 2⁻⁵⁵](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Early.md) uses a trajectory bound from outside Lean. The [forecast checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Checks.md) explain which comparisons are independent numerical tests. This snapshot has a paper on escape and separate written derivations for the forecasts.
