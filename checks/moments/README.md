# Check the 22 collision velocities

[What this predicts](../../docs/Precision.md) · [Probability bounds](../../docs/Risk.md) · [All formal statements](../../docs/AuditPrecision.md) · [Lean installation](../../docs/Verification.md#run-from-source)

Run these commands from the repository root. The quickest way to see a prediction is the Python reader. The Lean proof, source regeneration and floating-point experiment answer different questions.

## Try two readings

Use Python 3.12 and its standard library. The first command accepts an uncertainty of $`10^{-16}`$ around the midpoint. The second deliberately straddles a change of closest pass.

```sh
python3 -B checks/moments/locator.py --delta=1e-16
python3 -B checks/moments/locator.py --k=-0.000001803152107 --delta=2e-15
```

| Reading | Possible pass indices | Minimum distance, rounded outwards |
| --- | --- | --- |
| Midpoint with uncertainty | 19,639 | $`5.72\times10^{-29}`$ to $`7.37\times10^{-29}`$ |
| Near the change | 19,639 and 19,640 | $`1.02\times10^{-28}`$ to $`1.70\times10^{-28}`$ |

[The reader](locator.py) accepts decimal strings or fractions. It uses rational arithmetic before rounding the printed bounds outwards. Add `--table` for the velocity intervals of the 22 collisions and 21 changes of closest pass. A lower bound of zero leaves contact undecided. A list with two entries usually means uncertainty. In the second example [both alternatives and an exact tie occur](../../ThreeBody/SpatialNoiseResults.lean#L29).

## Check the mathematics in Lean

Use the pinned project and mathlib cache. These commands build and replay the forecasts, the examples and the probability bounds. The optional [batch script](build.py) limits the number of arithmetic targets requested from Lake at once. It can be run again after an interruption. It does not cap the memory of an individual process.

```sh
lake exe cache get
python3 -B checks/moments/build.py
lake env leanchecker --fresh ThreeBody.SpatialNoiseResults
```

If the mathlib cache is already present, omit the first line. Use `--batch 1` on the second line for smaller batches, or `--list` to inspect the plan. With sufficient resources, `lake build ThreeBody.SpatialNoiseResults` also builds the same target. Allow several gigabytes of memory and substantial time for the arithmetic. A [full project check](../../docs/Verification.md#run-from-source) also audits the named declarations and replays individual modules.

* [The enclosure and its transfer to the motion](../../ThreeBody/WaveSevenReadout.lean#L22) use 150 generated proof modules. [Sixteen deliberate errors](../../ThreeBody/WaveSevenControls.lean) check that changes to signs, forces, cells and other data are rejected.
* [The count](../../ThreeBody/WaveSevenResults.lean#L25) concerns **different velocities at any one fixed outward speed**. [The diagram](../../ThreeBody/WaveSevenResults.lean#L46) controls the entire future, including times outside the computed list.
* [The reader theorem](../../ThreeBody/WaveSevenUse.lean#L24) starts with an exact rational input and a successful return value from [the Lean function](../../ThreeBody/SpaceFlyoutPreciseCompute.lean#L44). It applies to every real launch covered by the reading. [Direct reductions](../../ThreeBody/WaveSevenExample.lean#L22) check examples using `decide +kernel`.

## Compare the two readers

After the Lean build, run

```sh
printf '%s\n' '-18031521 10000000000000 0 1' | lake env lean --run checks/moments/RunForecast.lean
lake env python3 -B checks/moments/reader_check.py
```

The [Lean command](RunForecast.lean) reads four integers per line separated by single spaces. Give the numerator and positive denominator of the center, then those of the error radius. On success it prints `ok`, two bounds as numerator-denominator pairs, the candidate count and the index and two rational dates for each candidate. An out-of-range reading returns `outside`. Malformed input returns `invalid`.

[The comparison](reader_check.py) checks **1,134 cases** with exact equality of all fractions and candidate lists. The test includes 835 singletons, 284 two-entry lists, one full list, eight outside readings and six malformed inputs. This tests the command interface. Parsing, printing and the Python program run outside the formal theorem.

## Regenerate the certificates

```sh
python3 -B checks/moments/reproduce.py
python3 -B checks/moments/graph.py | cmp - docs/data/precision.svg
```

[The first script](reproduce.py) checks the small rational calculations, runs [the Lean exporter](WaveSevenExport.lean) and uses [the generator](kernel7.py) with [the shared arithmetic code](../wavekernel/assemble.py). It checks the output against the 150 committed files byte for byte and tests that changing the temporary seal breaks the comparison. The [drawing](graph.py) independently checks each quadratic segment of the distance bounds at a fourth point before rounding its coordinates.

| SHA-256 input | Digest |
| --- | --- |
| Raw order-seven data | `08afc8cc2180ffa15ae6d338609fc1cf78aab3c52910093bcf42eaac2ef332d3` |
| Ordered list of proof-file checksums | `41649ce5d23a9b2fd16a81e077868d023a7d925f2f73f3faba05a78b09ada6c2` |

## Try to contradict the predictions numerically

With a C++17 compiler available as `c++` or in `CXX`, run

```sh
python3 -B checks/moments/probe.py --full
```

[The integrator](trajectory.cpp) evolves regularized coordinates from the initial data without using the order-seven polynomial. The [comparison](probe.py) runs 188 trajectories and checks 4,512 late passes. It compares two integration settings on six reference launches, checks both sides of all 22 collision intervals and 21 changes of closest pass at the two endpoint speeds, and rejects seven damaged diagnostic rows. Without `--full` it runs 16 trajectories.

These checks can expose a disagreement with the statement or its interpretation. Finite-precision agreement alone cannot establish exact contact or exclude a still closer future pass. Neither the integrator nor the Python scripts are premises of the Lean theorem.
