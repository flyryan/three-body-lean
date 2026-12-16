# Reproduce the calculations

[Project](../README.md) · [Technical drafts](../docs/drafts/README.md) · [Run Lean separately](../docs/Verification.md)

Run `python3 checks/verify_markdown.py` from the repository root to check the guides and drafts for misplaced math delimiters, including formulas inside tables. The script uses only the Python standard library.

Check the rendered equations on GitHub too. In a display equation, leave a space between a less-than sign and the next letter, as in `i < j`. Without the space, the browser can mistake the comparison for an HTML tag and drop the rest of the equation.

Start with the [nine Python checks](#run-from-the-repository-root). For a specific result, go to the [series tests](#finding-positions-from-one-series), [prediction solver](#predicting-positions), [collapse threshold](#the-collapse-threshold), [repeating orbits](#orbits-and-lineups), [prescribed lineups](#checking-prescribed-lineups), [flyby](#checking-the-almost-symmetric-flyby) or the [seven-pass coefficient check](../docs/Verification.md#checking-the-seven-pass-calculation).

For [the unique sideways velocity](../docs/Wave.md), [compare 30 intervals](shooting/README.md#reproducing-the-checks) from independent Lean and Python implementations, or reproduce the polynomial checks and the separate numerical trajectory test. [The safe interval checks](shooting/README.md#safe-intervals) use the same velocity enclosures to test 29 ranges of starting data.

[Reproduce the order-five kernel proof](wavekernel/README.md) for the closest approach, the number of collision velocities and the probability bound at a fixed distance. You can regenerate each numerical proof file and check its bytes separately.

[Try the order-seven reader](moments/README.md) to see which pass comes closest, including when a velocity reading has an error bar. The [kernel replay and independent simulation](moments/README.md#check-the-mathematics-in-lean) check different parts of the prediction.

[Two other programs](wave/README.md#two-short-examples) predict the final rotation, find a launch for a chosen rotation or calculate both launches for a small gap on late passes. The checks cover 794 numerical intervals and the effect of rounding.

Each check tests examples or intermediate bounds. The [proof index](../docs/ProofIndex.md) lists what Lean verifies.

## Run from the repository root

Use Python 3.12 with a virtual environment. These commands install the [tested package versions](requirements.txt) in a directory ignored by Git. Run them in Bash or Zsh on macOS or Linux. Type `deactivate` when you finish.

```sh
python3.12 -m venv .local/checks
source .local/checks/bin/activate
python -m pip install \
  -r checks/requirements.txt
python checks/run.py
```

A successful run ends with **Passed 9 of 9 selected calculation checks.** The program stops on a failed assertion or missing dependency. Keep Python assertions enabled. To run one group, add its name to the last command.

| Group | What it checks |
| --- | --- |
| `encounters` | Two counts and the times on either side of a distant deadline |
| `probability` | Constants in the bounds for uncertain initial conditions |
| `size` | Three-body and two-body collision expansions, including the degree-20 test |
| `collapse` | Energy minima, pairs of collapse times and the deadline estimates |

After installation, the checks run locally. For the separate [seven-pass calculation](../docs/Seven.md#reproducing-the-coefficient-checks), run the following command.

```sh
python3 -B docs/data/check_readings.py
```

## When two sides exchange order

Run `python3 checks/verify_side_order.py` with Python 3.10 or newer. It uses standard-library decimal arithmetic to integrate a [release from rest](../docs/SideOrdering.md#a-specific-release) with masses 1, 2 and 3 at two step sizes. It estimates a crossing at about 0.00044474959. The [Lean proof](../ThreeBody/BoxCrossing.lean#L44) independently proves exactly one crossing through time 0.001 and places it strictly between 0.000375 and 0.000548.

## A lineup with three growing distances

Run `python3 checks/verify_expanding.py` with Python 3.10 or newer. This [moving example](../docs/MovingLineup.md) uses masses 3, 2 and 1. Two fourth-order Runge–Kutta calculations give a first sign change of the oriented area near time 0.999906814. The program checks the order at the lineup and the growth of the distances at sampled times. The [Lean theorem](../ThreeBody/GrowingMotion.lean#L66) independently proves the time window, order and strict increase for the full interval.

## Reconstructing two falls to one triangle

Run `python3 -B checks/verify_snapshot.py` with Python 3.10 or later. The standard library is sufficient. For the [3–4–5 picture](../docs/Snapshots.md), the program solves once with fixed energy and once with fixed elapsed time. It checks the masses, final coordinates, kinetic energy and agreement after refinement. Use `--svg picture.svg` to draw the two trajectories. The output is numerical. Lean separately proves [existence, uniqueness and bounds for both falls](../ThreeBody/SnapshotExample.lean#L66).

## Starting almost on a line

Run `python3 -B checks/research/verify_brake_map.py` in the environment above. Leave Python assertions enabled. The [boundary example](../docs/LineupBoundary.md#why-the-time-matters) uses the masses 3, 4 and 5. As the initial height decreases from one tenth of the base to one billionth, the test encloses the first zero of a two-by-two determinant. For a flat start this is a transverse focus. The bodies remain collinear throughout.

The [interval routine](src/brake_map.py) checks the sign before the root, a negative derivative on the crossing interval and positive final distances. The test also compares a symmetric case with an alternating series, checks the signs in four separate spatial integrations, exchanges two labels and tries inputs that should fail. Its ordinary chart can return `UnverifiedStep` near a singularity or with too little work. A failed enclosure gives no classification.

## A close pair at the first lineup

With the C++17 and GMP dependencies installed, run

```sh
python3 checks/verify_close_pair.py
```

The [script](verify_close_pair.py) follows a flat limiting release with the left gap initially one. It uses the square root of the gap and a change of clock to avoid dividing by a nearly zero distance. The check requires a unique first zero of the transverse variation before any collision. It prints outward-rounded intervals for the final spacing, the quadratic correction and the ratio of the measured time change to its predicted leading term.

The three mass triples are (1, 1, 1), (3, 5, 4) and (1, 2, 7). Each has five starting fractions. Six cases run again with smaller steps and higher precision. In three additional examples the [ordinary matrix equation](src/brake_map.py) must give overlapping intervals for the time, gap and spacing. Both calculations use [the same interval integrator](src/global_taylor.py). The [proof of the limits](../docs/ClosePair.md) uses neither calculation.

## Changing the starting angle

Run from the repository root with the same Python, C++17 and GMP dependencies.

```sh
python3 checks/verify_angles.py
```

The [moving triangle check](verify_angles.py) uses the [planar Levi-Civita equations](src/planar_regularized.py). The masses are listed as the two members of the pair followed by the distant body. The first experiment places that body across from the pair’s center of mass. The second puts it at equal distances from the two members. The code prints enclosing intervals for the [gap ratio approaching 49](../docs/Angles.md).

It checks 18 matched pairs and repeats six individual cases at smaller steps. Further tests cover very flat triangles, changes of mass order and gravity, and agreement with [a second set of equations](src/brake_map.py) for five cases. Both formulations use the same interval integrator. A separate symmetric test must leave the two zeros unresolved. Assigning either member to the middle there would be an error.

The [collision-angle check](../docs/Angles.md#how-precisely-can-we-aim) compares 18 pairs of starts using the first term and both terms of the formula. At 4,096 units, each pair runs again with smaller steps and higher precision. Moving the cubic correction one percent up or down puts opposite members of the pair in the middle in all three mass examples. The distances in this test are examples. The proof gives no numerical cutoff for the whole family.

## Forecasting from positions and velocities

The [Lean program](../RunPositions.lean) reads one query per line. Enter 24 integers or fractions separated by spaces. Use a positive denominator, as in `-3/7`. Blank lines and lines beginning with `#` are ignored.

| Entries | Meaning |
| --- | --- |
| 1–4 | The three positive masses, then the positive gravitational constant |
| 5–13 | Three starting positions, each in x, y, z order |
| 14–22 | Three starting velocities in the same order |
| 23–24 | Requested time relative to the start, then the positive position tolerance |

After building the library, try one query from the repository root.

```sh
mkdir -p .local
echo '3 4 5 1  1 3 0 -2 -1 0 1 -1 0  1/1000000 0 1/1000 -3/4000000 0 -1/500 0 0 1/1000  1/100000000000 1/100000000000000000000000000' > .local/one.txt
lake env lean --run RunPositions.lean .local/one.txt
```

Expect `spin true terms 16 bits 160` followed by one row of exact fractions per body. The 160 bits refer to the accuracy requested for each coefficient. The three positions include the motion of the center of mass. See [the proof and limitations](../docs/Cartesian.md).

By default the program tries 8, 16, 32 and 64 terms. A final argument of `0` tries only 8 terms. In general level `d` allows up to $`8\cdot 2^d`$ terms. A line beginning with `limit` means this search was inconclusive. Each level may require more than one attempt at the arithmetic. The option `auto` removes the level limit when angular momentum is nonzero. It keeps the default limit for zero angular momentum. **Use the bounded mode first.** The automatic run may take an impractically long time.

To reproduce all twelve queries, use the Python environment above.

```sh
python checks/series/cartesian.py > .local/positions.txt
lake env lean --run RunPositions.lean .local/positions.txt > .local/bounded.txt
lake env lean --run RunPositions.lean .local/positions.txt auto > .local/automatic.txt
cmp .local/bounded.txt .local/automatic.txt
python checks/series/cartesian.py .local/automatic.txt
```

Expect identical output and **12 queries and 36 absolute position vectors** to pass. The [independent check](series/cartesian.py) uses the initial acceleration and a bound on its rate of change. It verifies that all eight nonzero-time queries resolve the effect of gravity.

## Checking a time before running the forecast

Use the [same 24 input numbers](#forecasting-from-positions-and-velocities). With `screen` the [program](../RunPositions.lean) computes no part of the trajectory. The `spin` field tests for nonzero angular momentum. The `quadratic` field checks whether the [lower bound on size](../docs/Safety.md) stays strictly positive. Either condition gives `guaranteed true`. A false result is inconclusive.

With `certified`, the program runs a search without a level limit on each guaranteed query and prints `inconclusive` for the others. A guaranteed computation can be very slow. For the large comparison file below, use `screen` only.

```sh
mkdir -p .local
python checks/series/screen.py > .local/screen.txt
lake env lean --run RunPositions.lean .local/screen.txt screen > .local/screen.out
python checks/series/screen.py .local/screen.out
python checks/series/cartesian.py > .local/positions.txt
lake env lean --run RunPositions.lean .local/positions.txt certified > .local/certified.txt
python checks/series/cartesian.py .local/certified.txt
```

Expect **274 cases, four exact ties and 79 inconclusive results** in the first test. Of the 195 guaranteed queries, 67 have zero angular momentum. The [independent checker](series/screen.py) chooses rational pair distances so that it can compare the endpoints and any interior minimum with exact fractions. The second test checks 36 positions for twelve short queries, six at zero angular momentum.

## Checking the radial time

The [theorem](../docs/RadialTime.md) covers any ordinary start at negative energy. The script below checks the formula against a separate calculation in specific examples.

```sh
python checks/series/radial_time.py
```

Expect **281 radial Kepler arcs** with inward, stationary and outward starting velocities. A deliberate time shift of $`10^{-70}`$ must fail each comparison. The script also checks two starts with the same time estimate and different outcomes, 512 starts with a nonradial component, and four perturbations as small as $`10^{-40}`$. It uses exact fractions for the sample data and 512-bit interval arithmetic for the comparisons.

## Testing the whole future

[What the answers mean](../docs/Future.md) · [Lean program](../RunPositions.lean) · [Proof of the tests](../docs/AuditFuture.md)

**`inspect n`** reads the [24 numbers for a position query](#forecasting-from-positions-and-velocities). It checks the input without constructing a trajectory. The integer `n` controls the number of terms of the lower time estimate and the number of bisections for the energy. A lower estimate is printed only for inward motion at nonnegative energy. A positive floor on the moment of inertia is printed when the time passes the series test. The verdict also considers spin, the quadratic bound and any deficit in inward speed.

**`future b limit`** reads the first 22 numbers of each query. Omit time and tolerance. The program rounds the deadline upward to a multiple of $`2^{-b}`$. It first tries the immediate checks. For zero angular momentum and nonnegative energy it can try the position solver at that deadline, with the specified level limit. Use `0` to keep the test short. A higher limit can require much more work. At negative energy this command can certify a complete future using nonzero angular momentum. Treat every `undecided` as inconclusive.

```sh
mkdir -p .local
python checks/series/future.py .local/future
lake env lean --run RunPositions.lean .local/future.positions inspect 3 > .local/future.inspected
lake env lean --run RunPositions.lean .local/future.states future 8 0 > .local/future.tested
python checks/series/future.py .local/future --check
```

The [independent test](series/future.py) groups equal square roots up to rational factors and bounds the remaining radicals by rational intervals. It checks each reported field, including the direction of time, rounding, strict inequalities and the floor. The 495 inputs include seven boundary and comparison cases and the 488 states from the [endpoint tests](#testing-the-collapse-time). This set was chosen to exercise the code. Its success rate says little about randomly selected systems.

| Series terms | Horizon bits | Guaranteed query times | Additional guarantees beyond spin and quadratic | Complete futures |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 416 | 1 | 300 |
| 2 | 6 | 417 | 2 | 300 |
| 3 | 8 | 419 | 4 | 300 |
| 8 | 24 | 419 | 4 | 300 |

For the other rows change `inspect` and `future` accordingly, regenerate both outputs and pass `--terms n --bits b` to the last command. The level limit stays at zero. In every row the 300 positive answers are explained by spin and speed alone. Of those 300, 66 have zero angular momentum. The general guarantee for increasing the search limit is a [theorem](../ThreeBody/SpatialPositiveDecision.lean#L31).

**`forecast n`** actually computes the positions on guaranteed queries. Use the small [position tests](#forecasting-from-positions-and-velocities) for this step. Some times in the larger file would be prohibitively expensive.

```sh
python checks/series/cartesian.py > .local/positions.txt
lake env lean --run RunPositions.lean .local/positions.txt forecast 3 > .local/forecast.txt
python checks/series/cartesian.py .local/forecast.txt
lake env lean --run RunPositions.lean .local/positions.txt certified > .local/certified.txt
cmp .local/forecast.txt .local/certified.txt
```

All twelve small queries pass, including the independent check on 36 position vectors. The outputs agree byte for byte.

## Checking the collapse time bounds

At [zero and positive energy](../docs/PositiveTime.md), the time of a total collision lies between two sums. The following test uses `python-flint`. It compares both series to a separate expression for the integral of radial fall time. It also computes the time from the acceleration of one outer body on a symmetric line.

```sh
python checks/series/positive_time.py
```

The test varies the initial distance, gravity and speed in 128 cases. It checks the first 96 brackets for each of the two series, including cases where the ratio of successive powers is very close to one. Expect `256 comparisons with the fall integral, 24576 finite brackets`. These checks test the arithmetic in examples. The [Lean proof](../ThreeBody/RadialSeriesDates.lean#L44) applies without a symmetry assumption.

## Testing the earliest date

[The three answers](../docs/Endpoint.md) · [Lean proof](../docs/AuditEndpoint.md) · [Rational checks](series/first_date.py)

`endpoint` takes the same 22 numbers per row as `radial`. Give the three masses, gravity, the three position triples and the three velocity triples. Omit a target time and tolerance. The program first runs tests on the starting data alone. Optional arguments `bits limit` also allow a [bounded search](#testing-the-whole-future) when the answer would otherwise be `beyond`.

```sh
mkdir -p .local
cat > .local/starts.txt <<'EOF'
1 2 7/9 4725/208 0 0 0 3 0 0 0 4 0 2 0 0 -7 0 0 0 -8 0
1 2 7/9 28080/3587 0 0 0 3 0 0 0 4 0 0 0 0 -3 0 0 0 -4 0
1 1 1 2/5 -1 0 0 0 0 0 1 0 0 1 0 0 0 0 0 -1 0 0
1 1 1 1 -1 0 0 0 0 0 1 0 0 2 0 0 0 0 0 -2 0 0
1 1 1 1 -1 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
EOF
lake env lean --run RunPositions.lean .local/starts.txt endpoint
```

Expect `complete` for the first row, `beyond` at 2/3 for the second, and `impact` for the last three. Row three ends at exactly 2/3. The positive and negative energy examples print `formula`. The [time formulas](../docs/Endpoint.md) specify the date in those cases.

To run all 773 comparisons with the independent calculations, use the Python environment above. The test uses nearby rational inputs, permutations, translations and changes of inertial frame. The `inspect` command tests whether a position request is guaranteed to finish. It does not run the position calculation itself.

```sh
python checks/series/first_date.py .local/grid
lake env lean --run RunPositions.lean .local/grid.states endpoint > .local/grid.out
lake env lean --run RunPositions.lean .local/grid.queries inspect 3 > .local/grid.screen
lake env lean --run RunPositions.lean .local/grid.states endpoint 8 0 > .local/grid.zero
python checks/series/first_date.py .local/grid --check
```

All 773 matched, with 419 complete futures, 61 impacts at the bound and 293 motions lasting past it. The test includes 40 exact speed equalities and 14 queries at the exact date. The endpoint rules guaranteed 52 more position requests than the comparison using three terms alone. [Lean’s kernel](../ThreeBody/SpatialEndpointTests.lean) checks the two special cases directly.

## Testing the collapse time

For [the two examples on a line](../docs/RadialTime.md#same-time-estimate-different-outcomes), supply just the 22 numbers describing the starting state. They are the three masses, the gravity constant, the three position vectors and then the three velocity vectors. Write fractions as `numerator/denominator`. Omit the time and tolerance.

```sh
mkdir -p .local
cat > .local/endpoints.txt <<'EOF'
1 1 1 429/311 -1 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
1 1 1 429/311 3/7 0 0 -8/7 0 0 5/7 0 0 -13/7 0 0 2/7 0 0 11/7 0 0
EOF
lake env lean --run RunPositions.lean .local/endpoints.txt radial
```

Expect the following output.

```text
query 1 velocity true central true endpoint collapse
query 2 velocity false central false endpoint continues
```

`velocity` tests uniform scaling relative to the center of mass. `central` checks the gravitational accelerations. The endpoint refers to [the calculated time](../docs/RadialTime.md#computing-the-time) for this start. `continues` leaves open any collapse after that time. `nonnegative` means this negative-energy theorem does not apply.

For a larger comparison, the [reference program](series/endpoint.py) groups square roots whose ratios are rational and compares differences of the accelerations. It uses outward rational bounds for the energy. The cases include all six labelings of a collinear configuration with masses 1, 8 and 32, translated and moving triangles, and small perturbations around exact equality.

```sh
python checks/series/endpoint.py > .local/endpoints-all.txt
lake env lean --run RunPositions.lean .local/endpoints-all.txt radial > .local/endpoints.out
python checks/series/endpoint.py .local/endpoints.out
```

Expect 488 records. Of those, 58 give `collapse`, 246 give `continues` and 184 have nonnegative energy. The [two line examples](../ThreeBody/SpatialEndpointTwins.lean#L39) and the [displaced triangle](../ThreeBody/SpatialEndpointTilt.lean#L29) also have direct Lean proofs.

## Reconstructing a collision

The [six test inputs](../docs/Impact.md) include all three choices of a colliding pair. Each starts at a time when the three bodies are still apart, either before or after contact. Run the commands from the root after building the project.

```sh
mkdir -p .local
lake env lean --run RunImpact.lean all both 192 0 6 > .local/ordinary.txt
python checks/series/impact.py --all .local/ordinary.txt
```

Expect **6 ordinary starts, 114 input scalars, 0 impact outputs and 114 negative controls**. The fourth argument `0` requests the data only. Each record contains a pair index (0, 1 or 2), an offset, a precision in bits, a signed time and six rows of three coordinates. Positions come first, then velocities. The [independent calculation](series/impact.py) differentiates the Hamiltonian and takes the ratio of the position and time derivatives. It also checks energy, angular momentum and which pair is close.

The argument choices are `12`, `23`, `31` or `all`, followed by `-`, `+` or `both`, display bits, number of search levels and decimal places of accuracy. A positive level count asks the solver to try to reach contact. Each level can be expensive. The word `limit` means the search ended without a certificate.

To find the impact positions, use `single` to set the working precision directly. This avoids repeated low-precision attempts. Allow several minutes for the six searches and the separate arithmetic check. The exact fractions can occupy many lines on a terminal.

```sh
lake env lean --run RunImpact.lean single all both 192 960 26 > .local/impacts.txt
python checks/series/impact.py --all --hits --resolve .local/impacts.txt
lake env lean --run RunImpact.lean single 12 - 96 16 26 | tail -1
```

The first check should report **6 ordinary starts, 114 input scalars, 6 impact outputs and 132 negative controls**. The `--hits` flag requires a certificate in every case. The `--resolve` flag checks that the starting gap is larger than four times the tolerance and that the answer moved by more than one tolerance. The last command deliberately sets the precision too low. Expect `limit`.

## Crossing a collision

The [crossing proof](../docs/Crossing.md) also checks rounding at the end of a calculation. To test this step on the same six fresh starts, run the following commands after the full-precision test above.

```sh
lake env lean --run RunImpact.lean short all both 192 960 26 > .local/short.txt
python checks/series/impact.py --all --hits --resolve .local/short.txt
wc -c .local/impacts.txt .local/short.txt
```

Expect the same six successes and 132 negative controls. The `short` mode uses half the error allowance for the solver and the rest for rounding. The output shrinks from 512,383 to 24,248 bytes with Unix line endings. This command tests the final rounding step on direct returns to contact.

To test a complete [trip through contact](../docs/Crossing.md#testing-the-round-trip) on the shared tables, run the following. Allow about half an hour on a laptop. The executable moves away from a known collision, stores a bounded approximation to the internal state and comes back through the collision in reverse time.

```sh
lake env lean --run RunCrossing.lean 23 - 2 96 388 24 > .local/crossing.txt
python checks/series/crossing.py .local/crossing.txt
```

Expect seven queries, 63 position coordinates and 75 negative checks. The arguments select the pair, direction of travel, two half steps of preparation, a mesh with $`2^{96}`$ subdivisions, 388 bits and a tolerance of $`2\times10^{-24}`$.

## Following the orbit to time 12

The [time-12 run](../docs/Twelve.md) checks the motion between samples. Use the Python environment above with `python-flint==0.9.0` and a completed Lean build. Allow a few minutes and about 50 MB for the generated file. Timing varies by computer.

```sh
mkdir -p .local
python checks/series/newton_witness.py --adaptive --out .local/seven.wtn
lake env lean --run RunTwelve.lean .local/seven.wtn > .local/twelve.txt
lake env lean --run RunTwelve.lean challenge .local/seven.wtn
python checks/series/newton_disks.py .local/seven.wtn .local/twelve.txt > .local/minima.txt
cat .local/minima.txt
```

The generator uses 432 bits and maximum degree 144 by default. The [checker](../RunTwelve.lean) fixes the physical problem independently. Expect 478 accepted steps and final time exactly 12. The first line reports the step count, time, final position and velocity error limits and the number of stored coefficients for the first coordinate of body A. The second line gives the smallest guaranteed separation and largest position and velocity error limits. Then come three position vectors and three velocity vectors. Read the numbers as fractions.

For comparison, our run gave these SHA-256 digests with Unix line endings.

| File | SHA-256 |
| --- | --- |
| `seven.wtn` | `378dec3ffa6e9e3a46cfac7f8b3c31eb93b42265c1444aa2aaf0bd4d11fb1ce3` |
| `twelve.txt` | `b04e5880d7bfca4f383f4e83c90090849f19bb8b754aa8553dafc4c85b1714a9` |

The generator uses floating point to choose candidate step lengths. Another machine may choose different steps. The acceptance test checks the actual numbers submitted. Matching a digest is not a condition for acceptance.

`challenge` accepts the first two steps and rejects ten changes to the input, including a wrong starting velocity, a wrong force, a wrong step length and an omitted step. The [independent interval calculation](series/newton_disks.py) starts from the positions alone on each step and reconstructs the forces. Expect 9,560 conservation checks, 18 tests of altered answers and 21 events. The events consist of seven entries below 0.6, seven minima and seven exits. The script compares all fourteen measurements with the predicted intervals and the 28 stored bounds. To draw the [figure](../docs/data/seven-passes.svg), run the following command.

```sh
python checks/series/newton_plot.py .local/seven.wtn .local/minima.txt > .local/seven-passes.svg
```

For a tighter test, use 544 bits and maximum degree 192. The independent calculation below also increases its working precision.

```sh
python checks/series/newton_witness.py --adaptive --bits 544 --degree 192 --out .local/precise.wtn
lake env lean --run RunTwelve.lean .local/precise.wtn > .local/precise.txt
python checks/series/newton_disks.py .local/precise.wtn .local/precise.txt --bits 768
```

## Rebuilding the encounter matrices

Run `python3 -B checks/research/encounter_witnesses.py` from the repository root. The [generator](research/encounter_witnesses.py) reads the [response table](../docs/data/response_cube.json) and checks the complete and restricted tables and all 91 proposed inverses against the Lean source. With an empty directory as its argument it writes the 15 generated Lean files there. The [verification guide](../docs/ReadingTable.md#check-in-lean) includes tests that should fail after changing an input.

## Counting all seven encounters

Use the two files generated [above](#following-the-orbit-to-time-12). The first test below checks all seven minima and their separation into distinct visits. The second uses narrower bounds for the [comparison with fourteen predictions](../docs/Encounters.md). Allow several minutes for each Lean run.

```sh
lake env lean --run RunTwelve.lean seven .local/seven.wtn > .local/seven.txt
lake env lean --run RunTwelve.lean controls .local/seven.wtn
python checks/series/newton_disks.py .local/seven.wtn .local/seven.txt
lake env lean --run RunTwelve.lean nominal .local/precise.wtn > .local/nominal.txt
lake env lean --run RunTwelve.lean nominal-controls .local/precise.wtn
python checks/series/newton_disks.py .local/precise.wtn .local/nominal.txt --bits 768
```

After the eight position and velocity lines, look for `counts 7 7 threshold 3/5` and seven `pass` lines. Each gives a pair (23 for B–C, 13 for A–C), then the lower and upper times and the lower and upper distances. The [interval script](series/newton_disks.py#L507) tests all fourteen bounds against its own results. Each controls run tests parts of the checker separately and rejects 15 trajectory changes and 70 encounter changes. The latter include wrong pairs, misplaced intervals, missing and duplicate visits and a proposed separation time inside a visit.

| File | SHA-256 from our run |
| --- | --- |
| `seven.txt` | `7e6e20378f98bd5e6f7e349ecdba9396e7b5c8f963b904a4ad80aeb7810f7b5e` |
| `nominal.txt` | `67514533fb228fb9a0ea7c0cbbd19bba4a0668898e1247cd66bc945aff7fc9b5` |

## Checking permanent escape

To search using [the starting data alone](../docs/Detector.md), try the two launches in [escape.txt](examples/escape.txt).

```sh
lake build ThreeBody.SpatialKeplerExample ThreeBody.SpaceFlyoutPartition
lake env lean --run RunEscape.lean checks/examples/escape.txt launch 32
lake env lean --run RunEscape.lean checks/examples/escape.txt search 2
lake env lean --run RunEscape.lean examples
```

The [input format](../docs/Detector.md#supply-another-system) uses 22 rational numbers per line. A positive result establishes eventual escape of the first body from the other pair. An inconclusive search gives no negative verdict. [Review the kernel checks and the interpreter runs](../docs/Detector.md#what-the-kernel-checks) separately.

Use [`--contacts`](../docs/Ejection.md) to test for negative energy and linear departure of A. The [example on a line](examples/line.txt) has infinitely many binary collisions. Both [the launch verdict](../ThreeBody/SpaceFlyoutSeparation.lean#L34) and [the all-time theorem](../ThreeBody/SpaceFlyoutHitReports.lean#L65) are checked in Lean.

```sh
lake env lean --run RunEscape.lean --contacts checks/examples/line.txt launch 32
lake env lean --run RunEscape.lean --contacts checks/examples/contacts.txt search 0
lake env lean --run RunEscape.lean --contacts examples
```

Use [`--bounded`](../docs/Bounded.md) for a pair that stays within a fixed distance. This works at any energy and allows collisions. [The three examples](examples/bounded.txt) all pass immediately. [Lean checks each launch](../ThreeBody/SpaceFlyoutLiterals.lean#L63) in the kernel at precision 32.

```sh
lake build ThreeBody.SpaceFlyoutEverySpeed
lake env lean --run RunEscape.lean --bounded checks/examples/bounded.txt launch 32
lake env lean --run RunEscape.lean --bounded checks/examples/bounded.txt search 1
lake env lean --run RunEscape.lean --bounded examples
```

For [the limiting orbit of each pair](../docs/Kepler.md#reproduction) in the two right-triangle examples, the optional `--orbits` check reuses the two numerical proof builds.

For [energy and periodic separation](../docs/EnergyRecord.md#check-in-lean) and [mass recovery](../docs/Weigh.md), build `ThreeBody.SpatialSignalWeigh` and pass `--readings` to `checks/series/observations.py` with both triangle proof directories and a fresh output path. This adds [eight proofs](../Readings.lean). It also works together with `--orbits`.

For [three separate distance records](../docs/SideRecord.md#run-the-test-in-lean), build `ThreeBody.SpatialSideIsolated`. The note includes five exact calls to the rational comparison program.

For [the number of motions sharing a record](../docs/SameMotion.md#count-the-possibilities-in-lean), build `ThreeBody.SpatialCongruenceCount`. Run `python3.12 -B checks/research/distance_derivatives.py` with the pinned SymPy to check all three sharp examples directly in Cartesian coordinates.

For [masses from lengths and accelerations at release](../docs/SixReadings.md#run-the-solver-in-lean), build `ThreeBody.SpatialWeighRelease` and run the four calls in the note.

For [the size graph near one or more contacts](../docs/ImpactRecord.md#check-in-lean), build `ThreeBody.SpatialSignalImpact`. For the independent decimal times run `python3.12 -B checks/research/collision_readout.py` with the packages in [requirements.txt](requirements.txt). It uses two different step grids and polynomial orders for each contact, checks conserved quantities and compares nearby samples with the predicted limits.

For [seven exact quantities at a collision and the inverse problem for a recurrent pair](../docs/LateWeights.md#check-in-lean), run `lake build ThreeBody.SpatialSignalIdentified`. The example and the general statements are Lean proofs.

For [the full inverse theorem](../docs/OneGraph.md#check-in-lean), build `ThreeBody.SpatialImprintFull`. Run `python3.12 -B checks/research/first_record.py` with [python-flint](requirements.txt) for the [first collision](../docs/OneGraph.md#check-the-first-collision-numerically). The script checks two integration meshes, recovers masses from seven quantities and checks the sign of the eighth quantity’s directional term in two unequal-mass encounters.

For [a single contact of two unequal partners](../docs/AxialContact.md#reproduce-the-calculation), build `ThreeBody.SpatialRaySharp`. Run `python3 -B checks/research/axial_record.py` with Python 3.12 and `python-flint==0.9.0`. Two meshes bracket the first encounter, infer the masses, and test the signed term with the partner order reversed.

Run `python3 -B checks/research/axial_threshold.py` for the [mass-ratio cutoff](../docs/AxialThreshold.md#two-numerical-checks). It checks an interval of width 10⁻¹⁵ by exact rational interpolation, then computes the three bodies’ series with `python-flint` for two examples where all eight readings agree. The first resolved difference in each pair is at degree 14 of the cubic clock.

Run `python3 -B checks/research/impact_jets.py` and `python3 -B checks/research/impact_angles.py` for the [all-angle comparison](../docs/AnyContact.md#independent-series-checks). Both use only the standard library. The first tests 149 series through degree 14. The second checks 36 pairs through degree 18 at the exceptional angles.

Run `python3 -B checks/research/impact_orders.py` with `python-flint==0.9.0` for the [sharp observation orders](../docs/SharpOrders.md#check-the-proofs). It tests 54 rational series and 21 pairs of different mass triples, including a ratio within one quadrillionth of the threshold. The algebraic examples use 640-bit intervals.

For [two escaping orbits with different mass triples](../docs/TwoOrbits.md#review-the-result), run `python3 -B checks/research/impact_twins.py` with `python-flint==0.9.0`. It refines the parameter bracket, checks the arithmetic of the escape conditions and resolves a difference at degree 18. Run `python3 -B checks/research/impact_masses.py` for 38 further series with exact algebraic coefficients. [Lean proves exact agreement through degree 17](../docs/AngleTest.md#check-the-proof) for the escaping pair.

The second script also checks [the two global motions through order 19](../docs/CollisionData.md) against a separate Newtonian series calculation. It verifies the collision parameters under the change of scale and the exact difference at order 20. The [Lean proof](../ThreeBody/SpatialLiftCount.lean#L81) gives existence and counts the orbits for those parameters.

For the [rational orbit comparison](../docs/OrbitTest.md#run-the-examples), build `ThreeBody.SpatialScaleObservation`. The examples evaluate five expressions. The [theorem audit](../docs/AuditOrbitTest.md) covers correctness, finite observation lists and a counterexample to unrestricted recovery.

For the full Lean proofs, [run the 36–77–85 example](../docs/RightTriangle.md#reproduction) or [Burrau’s 3–4–5 triangle](../docs/Kernel.md#reproduction). They require separate generated modules. [A second verification](../docs/Kernel.md#the-escape-speed-and-two-unit-windows) uses Burrau’s completed build to check the stronger escape and timing estimates. With both builds in place, [check the observation times](../docs/Detection.md#check-the-observation-times) on both examples.

From the repository root run `python3.12 -I -S -B -O checks/burrau/run.py`. The [integer calculation](burrau/README.md) follows the exact release from rest through time 72 in 3,895 steps. It requires no third-party packages. For the full [proof inside Lean’s kernel](../docs/Kernel.md#reproduction), use the separate 3,896-step build. The [spatial test](burrau/spatial/README.md) covers a wider range of launches with a calculation outside the kernel.

## Checking the longer trajectories

The [longer runs](../docs/LongRun.md) start at time zero. Each stops at a different time. Use the setup above, including `python-flint==0.9.0` and the completed Lean build. The generated files total about 2.2 GB. Keep an additional few GB free for the build and working space. A check can take tens of minutes. The program writes progress to standard error. Keep the text report on standard output.

**Through time 24.** A fixed upper degree with adaptive truncation is enough for this check.

```sh
mkdir -p .local
python checks/series/newton_witness.py --adaptive --bits 920 --degree 334 --stop 24 --out .local/long24.wtn
lake env lean --run RunTwelve.lean 24 .local/long24.wtn > .local/long24.txt
lake env lean --run RunTwelve.lean 24-controls .local/long24.wtn
python checks/series/newton_propose.py .local/long24.wtn --out .local/long24.visits
python checks/series/newton_disks.py .local/long24.wtn .local/long24.txt --stop 24 --visits .local/long24.visits
```

Expect 942 steps, 13 passes, 14 separator times and 145 rejected changes to the Lean tests. The interval calculation checks 18,840 conservation bounds and finds 39 events. The tests of its comparison code reject 18 changes to final coordinates and 41 changes to encounter reports.

**Through time 49.** Use a C++17 compiler, GMP with its C++ headers and `pkg-config`. The [integer arithmetic](series/newton_jets.cpp) speeds up the proposal step. The program that checks the steps uses Lean’s own rational arithmetic.

```sh
mkdir -p .local
c++ -std=c++17 -O3 -Wall -Wextra -Werror -isystem "$(pkg-config --variable=includedir gmpxx)" checks/series/newton_jets.cpp -o .local/newton_jets $(pkg-config --libs gmpxx)
python checks/series/newton_fast.py --bits 1200 --stop 49 --out .local/long49.wtn
python checks/series/newton_reprice.py .local/long49.wtn --stop 49 --out .local/swift49.wtn
python checks/series/newton_propose.py .local/swift49.wtn --out .local/long49.visits
lake env lean --run RunTwelve.lean stream-49 .local/swift49.wtn > .local/stream49.txt
python checks/series/newton_disks.py .local/swift49.wtn .local/stream49.txt --stop 49 --visits .local/long49.visits
python checks/series/newton_history.py .local/long49.visits > .local/long-visits.svg
```

The [streaming test](../ThreeBody/SpatialLongScan.lean#L42) reads one step at a time. The [second generator](series/newton_reprice.py) keeps the polynomial coefficients and changes the proposed error margins to suit this test. `newton_propose.py` regenerates the [time and distance bounds](../ThreeBody/SpatialTwentySeven.lean) and the separators. The Lean program uses fixed rational tables. `newton_disks.py` checks the output of both programs against its own intervals.

To run the full test as well, use the original file. This mode holds the entire sequence in memory.

```sh
lake env lean --run RunTwelve.lean 49 .local/long49.wtn > .local/long49.txt
lake env lean --run RunTwelve.lean 49-controls .local/long49.wtn
python checks/series/newton_disks.py .local/long49.wtn .local/long49.txt --stop 49 --visits .local/long49.visits
```

Expect 1,888 steps, 27 passes, 28 separators and 285 rejected changes to the Lean tests. The interval calculation checks 37,760 conservation bounds and finds 81 events. Its comparison tests reject 18 changes to final coordinates and 83 to the encounter reports. Each controls run changes both trajectory and event tests, using the steps needed by each test. It does not run the entire trajectory once for every change.

**SHA-256 of the generated files** on the reference runs

```text
f84030da9450325a5340d3282e070839c0ff975ce1917a75836bee83b2992324  long24.wtn
23308be38f50f83e02b0fc82a7eae8b0e2c6e074df6203e6230eb2d84920060e  long24.txt
283916ab6be7fa2cc45384f22721fd3fe6d2afe9643b3d57e849bf24a218e431  long24.visits
f5a2bf4947d42e4fb45409b9ee13d93573c721ed38964b3f7837cf43405982ff  long49.wtn
b6c70a960de4ff685ed074f8056dc7b182b20663a309af1a488b7c1d5f95c286  swift49.wtn
6859d6f408ca1b75642d3d27ece230cecba44f100bb735e3216188a1fb9740e3  long49.visits
b7a6ed035a57a50fa19469173eff420ad4ab8776352ec5da3c21edb9fa502d79  long49.txt
9c7c2a445f1da14ee68c9a94119704d9cbbb7f329639940a7610c02a2d533433  stream49.txt
```

The [mathematical conclusions](../ThreeBody/SpatialLongConfirm.lean) depend on acceptance of the parsed steps. The parser, generators, compiled execution and checksums are outside Lean’s kernel. A different valid proposal can have a different digest.

## Checking entry and exit times

Use the generated `seven.wtn` from [time 12](#following-the-orbit-to-time-12) or `swift49.wtn` and `long49.visits` from [the long run](#checking-the-longer-trajectories). The profile modes check the trajectory, visits and threshold crossings together. [The proof](../docs/Crossings.md) explains how to turn those crossings into durations.

```sh
python checks/series/newton_propose.py .local/seven.wtn --time 20 --distance 18 --radius 3 --out .local/short12.visits
python checks/series/newton_ports.py .local/seven.wtn .local/short12.visits --digits 19 --out .local/short12.ports
lake env lean --run RunTwelve.lean profile-12 .local/seven.wtn > .local/profile12.txt
python checks/series/newton_disks.py .local/seven.wtn .local/profile12.txt --visits .local/short12.visits --ports .local/short12.ports
```

Expect 14 crossings and 30 deliberately changed crossing reports rejected. The first 12 units include about 1.214491 units below the threshold.

```sh
python checks/series/newton_ports.py .local/swift49.wtn .local/long49.visits --digits 34 --out .local/long49.ports
lake env lean --run RunTwelve.lean profile-49 .local/swift49.wtn > .local/profile49.txt
python checks/series/newton_disks.py .local/swift49.wtn .local/profile49.txt --stop 49 --visits .local/long49.visits --ports .local/long49.ports
```

Expect 54 crossings and 110 altered crossing reports rejected. The reported time below 0.6 should be about 5.235923 units. Alongside the tests of event times and distances, the comparison script rejects missing, duplicated, reversed and misplaced crossing intervals. To retest these modes, use the generated step files. The shorter `.ports` and `.visits` files only supply numbers for comparison.

Each `cross` line has four fractions. The first two bracket the arrival and the last two bracket the departure, in visit order. The program reads its own [fixed intervals for time 12](../ThreeBody/SpatialTimingSeven.lean#L18) or [time 49](../ThreeBody/SpatialTimingInputs.lean#L20). The [independent comparison](series/newton_disks.py#L446) uses a separate reconstruction of the forces and finds the crossings itself.

```text
056da18c6e6b5208b2b674dcdf6f659ded19c0d948ebba63a70b3c3f6953cdb9  short12.ports
88bc8fc8f37d5d3d4350dfa586728f020cd0bd58595fbff3ee09ff8f7f3bc2fe  profile12.txt
e0b49cbb5510f1a59c1743c536b3d375493733f6ad7d2dadeac93e6c6df01c92  long49.ports
d4dd31dbdc7baade9fa994e9f20745ab2c5aa3abfdb3d6050032deafb2f2fa49  profile49.txt
```

## Changing all the inputs

These runs use [two boxes of real inputs](../docs/Families.md). The input limits, crossing intervals, time limits and required final accuracy are fixed in [the two Lean test cases](../ThreeBody/SpatialFamilyCases.lean#L20). A file supplies only a proposed sequence of steps and margins. The [mathematical guarantee](../ThreeBody/SpatialFamilyTest.lean#L59) applies simultaneously to all inputs in the indicated box.

**Generate the smaller files directly.** Use the Python environment above and build [the integer polynomial generator](#checking-the-longer-trajectories) first. These commands need no existing trajectory. The 12 and 49 runs are independent.

```sh
python checks/series/newton_sizing.py --bits 304 --cube 256 --stop 12 --out .local/small12.wtn
lake env lean --run RunTwelve.lean family-12 .local/small12.wtn > .local/small12.txt
lake env lean --run RunTwelve.lean box-tests-12 .local/small12.wtn
python checks/series/newton_disks.py .local/small12.wtn .local/small12.txt
```

```sh
python checks/series/newton_sizing.py --bits 800 --cube 736 --stop 49 --out .local/small49.wtn
lake env lean --run RunTwelve.lean family-49 .local/small49.wtn > .local/small49.txt
lake env lean --run RunTwelve.lean box-tests-49 .local/small49.wtn
python checks/series/newton_disks.py .local/small49.wtn .local/small49.txt --stop 49
```

`--cube b` asks the generator to allow an error of $`2^{-b}`$ on every input. The receiving Lean program uses its own fixed value for each duration. `--bits` sets the initial precision for polynomial coefficients. The direct generator used 46,537 coefficient rows in 478 steps and 372,573 in 1,888 steps. Neither run needed to shorten a proposed step and try again.

**Reuse the original polynomials.** Start with [`seven.wtn`](#following-the-orbit-to-time-12) and [`long49.wtn`](#checking-the-longer-trajectories). The following procedure changes only the position and velocity error margins, keeping the coefficients and step times.

```sh
python checks/series/newton_tight.py .local/seven.wtn --stop 12 --out .local/robust12.wtn
lake env lean --run RunTwelve.lean family-12 .local/robust12.wtn > .local/robust12.txt
lake env lean --run RunTwelve.lean box-tests-12 .local/robust12.wtn
python checks/series/newton_disks.py .local/robust12.wtn .local/robust12.txt
python checks/series/newton_tight.py .local/long49.wtn --stop 49 --out .local/robust49.wtn
lake env lean --run RunTwelve.lean family-49 .local/robust49.wtn > .local/robust49.txt
lake env lean --run RunTwelve.lean box-tests-49 .local/robust49.wtn
python checks/series/newton_disks.py .local/robust49.wtn .local/robust49.txt --stop 49
```

Both ways of generating the steps give identical event reports for each end time. The position estimates and their error bounds may differ. The independent interval code checks the nominal motion on the proposed path. It does not bound the effect of perturbing the starting values. The box tests check the first two steps and reject 20 changes per file, including altered masses times the gravitational constant, larger uncertainty, a missing step and a repeated step.

**SHA-256 of the generated files**

```text
7755bfb3d0635d344eea3149f80c358275192ed5b600a893c6f64f1123c5eb1a  small12.wtn
febef94fca18e20523ce4f057a457491c2ea5d3fcfed489180e63010a02cb73c  small12.txt
e1e7e3c299f3928fb68c9f589f43eca824a4381a7dedce976ec319e69d07ed24  robust12.wtn
6ae2fc6f929a728bcba883878f0b612c63582cee97f8d578274d00732241b103  robust12.txt
ffd601260d8abb66a52762079e11f1a6d8c83e1cb8a10bc07011201e3cc9a358  small49.wtn
819a44b9303b31b358e39f952292be82389328b109c7335af941379e324df978  small49.txt
8292afc7ed653b5735331552ea286cb73c19136cc0fcd89b9b3c985f9ea7d7f1  robust49.wtn
6160ff4550a0ac97a26ef2f1064891e3a14e660e93ca93152487aa8bdf2ca6d8  robust49.txt
```

## Checking the speed formulas

Use the same [478-step file](#changing-all-the-inputs) as the short test with independent input changes. The `predict-12` command narrows the time and distance intervals to the ones used in the [comparison with the formulas](../docs/Predictions.md).

```sh
python checks/series/newton_sizing.py --bits 304 --cube 256 --stop 12 --out .local/small12.wtn
lake env lean --run RunTwelve.lean predict-12 .local/small12.wtn > .local/pred12.txt
python checks/series/newton_disks.py .local/small12.wtn .local/pred12.txt
```

The saved report has SHA-256 `a0382b4533fd5d3b465cdedb96f3d2cefb61eed31af8541370de065444cfb04f`. The independent calculation checked all 21 events on the original trajectory and rejected 30 altered crossing reports and 23 altered event reports. The [Lean implication](../ThreeBody/SpatialResponseResult.lean#L43) is what extends a successful program run to continuously varying inputs.

## Tracking signed errors

[What the three runs establish](../docs/Transport.md) · [Lean checker](../RunTwelve.lean) · [Proof steps](../docs/AuditTransport.md)

Build [the C++ proposal program](#checking-the-longer-trajectories) from the current source. The corner tests use the version that accepts changes to the masses and gravity. Use the Python environment above. Run these commands from the root of the repository.

**Generate the files.** Each `.wtn` contains proposed paths. The corresponding `.var` file has 21 response curves per step. The suffix on each name gives the exponent in the per-input error $`2^{-p}`$. Commands for different values of $`p`$ are independent.

```sh
python checks/series/newton_transport.py --out .local/transport41 --bits 112 --cube 41 --degree 18 --weight 128 --stop 12
python checks/series/newton_transport_events.py .local/transport41 --bits 64

python checks/series/newton_transport.py --out .local/transport144 --bits 224 --cube 144 --degree 18 --weight 128 --stop 12
python checks/series/newton_propose.py .local/transport144.wtn --out .local/transport144.visits --time 34 --distance 33 --radius 1000
python checks/series/newton_ports.py .local/transport144.wtn .local/transport144.visits --out .local/transport144.ports --digits 34

python checks/series/newton_transport.py --out .local/transport62 --bits 144 --cube 62 --degree 18 --weight 512 --stop 49
python checks/series/newton_transport_events.py .local/transport62 --bits 78
```

**Check the files.** The event intervals, final error allowances and input limits are fixed in Lean. The program consumes both files in step order. Progress messages go to standard error. The time-49 test can take about an hour under the Lean interpreter.

```sh
lake env lean --run RunTwelve.lean transport-12 .local/transport41.wtn .local/transport41.var > .local/result41.txt
lake env lean --run RunTwelve.lean table-12 .local/transport144.wtn .local/transport144.var > .local/result144.txt
lake env lean --run RunTwelve.lean transport-49 .local/transport62.wtn .local/transport62.var > .local/result62.txt
```

| Run | Steps | Response curves | Total bytes in the two files |
| --- | ---: | ---: | ---: |
| Seven visits | 478 | 10,038 | 48,734,948 |
| Seven visits and [fourteen predictions](../docs/Predictions.md) | 478 | 10,038 | 128,383,254 |
| 27 visits | 1,888 | 39,648 | 278,366,822 |

The SHA-256 checksums cover the two input files and the report for each run.

```text
822699028efe57f96ba860f3d879f0da50cacde31fd3010828e839f705a07cdf  transport41.wtn
b88460573c6c8d00a7c62609d6bca5ae8849cd59e1f90e3a2ba83feca5df4fde  transport41.var
6a0c3445af9eeab022b0753ee5f778681cc6b54853045de6da2fcc53629f3739  result41.txt
49a51d5e7e426c5526b9eaafb0de6cd6bbd182115db7bede53c5d197c387c910  transport144.wtn
0f365b5fd51404c1a09e8ff51d62ab7eb771d90d8b71937323e8f8a693c92402  transport144.var
660512ea86c9056016655468fdfe7fb0c54cb93dd8ea9b53feff64ccbeb79672  result144.txt
fec5abd09a74f681edd6e1794d1f413632944f85d425d4bf9fb7774ed4cc3986  transport62.wtn
3d45da5485d567d5763c5c3fc4198c0a3701ae485498559a8549d48403d1092c  transport62.var
f3dd587b6041bebd459e8f423cba1da6891f346c389046dd0f260aa0c7567873  result62.txt
```

**Try damaged inputs.** These short tests accept the first two steps, then reject 23 changes each. They include changing the force, swapping responses and corrupting a quadratic term while keeping its initial value and slope intact.

```sh
lake env lean --run RunTwelve.lean transport-tests-12 .local/transport41.wtn .local/transport41.var
lake env lean --run RunTwelve.lean table-tests-12 .local/transport144.wtn .local/transport144.var
lake env lean --run RunTwelve.lean transport-tests-49 .local/transport62.wtn .local/transport62.var
```

**Recalculate particular trajectories.** Use the high-precision reference files from [the crossing checks](#checking-entry-and-exit-times). The [first script](series/newton_compare.py) verifies the unperturbed trajectory with independent interval bounds, compares every reported event to the generated intervals and tries altered reports. The [second script](series/newton_corners.py) keeps the reference step lengths and degrees but recomputes the path coefficients twice. It pushes all 22 numbers to the limits of their allowed changes, then reverses all 22 signs. For each trajectory it checks the events, final errors and conservation laws with interval arithmetic.

```sh
python checks/series/newton_compare.py .local/seven.wtn .local/profile12.txt --case 41 .local/result41.txt .local/transport41 --case 144 .local/result144.txt .local/transport144
python checks/series/newton_corners.py .local/seven.wtn .local/result41.txt --cube 41
python checks/series/newton_corners.py .local/seven.wtn .local/result144.txt --cube 144

python checks/series/newton_compare.py .local/swift49.wtn .local/profile49.txt --case 62 .local/result62.txt .local/transport62
python checks/series/newton_corners.py .local/swift49.wtn .local/result62.txt --cube 62
```

For $`p=41`$, the two corner trajectories differ by about $`1.49\times10^{-11}`$ in the time of their closest pass and $`2.81\times10^{-13}`$ in the distance. The [uniform bounds](../docs/Transport.md#how-far-can-a-pass-move) allow for every pair of inputs in the box. These two corner trajectories need not give the largest difference.

## Checking the full speed range

[Seven visits for all multipliers](../docs/Ribbon.md) · [Estimating the launch](../docs/Recovery.md) · [Lean proof](../docs/AuditRibbon.md)

**Try the formulas first.** After the Lean build, these commands take no trajectory files. The first predicts fourteen times and distances in alternating order, with error intervals. The second and third infer the multiplier from two rounded times, with absolute error at most 0.00000000005 in each input.

```sh
lake env lean --run RunMeasurements.lean forward 1 0
lake env lean --run RunMeasurements.lean two 0.00000000005 0 1.8793464531 6 6.8976789824
lake env lean --run RunMeasurements.lean two 0.00000000005 0 1.8793464531 6 6.8976990967
```

`forward` takes a multiplier in the range from −2 to 2 and its absolute error. Output fields are slot number, visit number, pair, quantity, estimate, radius, lower bound and upper bound. `two` takes a noise bound and two distinct slot numbers with readings. Slot 0 is the first time. Slot 1 is the first distance. Slot 13 is the final distance. The last two calls should give estimates near −0.999998 and 0.821641, each with error at most 0.003751. The last two fields give the interval clipped to the allowed range.

`robust` takes a noise bound and fourteen readings in slot order. Use a quoted `'?'` for a missing value. At most six entries altogether can be missing or wrong. The guarantee always depends on the supplied error limits. The program cannot tell if the measurements came from this experiment.

**Rebuild the evidence.** Use Python with `python-flint==0.9.0`, a C++17 compiler, GMP with its C++ bindings and `pkg-config`. Run from the root of the repository. Allow several gigabytes of free space and time for a long calculation. The procedure streams a 1.28 GB file, which contains 37,288,645 integer coefficients including zeros. The table is exported from Lean. The generator uses it to propose a path. The checker takes its expected predictions directly from the Lean definitions.

```sh
mkdir -p .local
lake env lean --run RunRibbon.lean table > .local/ribbon.targets
python checks/series/ribbon_grid.py .local/ribbon.targets .local/family.grid
c++ -std=c++17 -O3 -pthread checks/series/ribbon_quick.cpp -o .local/ribbon_quick $(pkg-config --cflags --libs gmpxx)
.local/ribbon_quick 2 < .local/family.grid > .local/family.ribbon
lake env lean --run RunRibbon.lean challenge .local/family.ribbon
lake env lean --run RunRibbon.lean .local/family.ribbon
```

The 2 selects two worker threads. The challenge checks 26 conditions including altered inputs and an incorrect pair. The full pass should report 480 steps, seven visits, fourteen predictions, scale $`2^{352}`$, input radius $`2^{-256}`$, 24 padding bits, separation 1/128 and 8,640 masks. It also rejects three altered tests of the gaps between visits.

| File | SHA-256 with Unix line endings |
| --- | --- |
| `ribbon.targets` | `f3981aad0b1719f8f2209d5015b01555227b8e4f7123e98c3c37366d563121c3` |
| `family.grid` | `2861bdb2abc5626c69f7cbc6c236b4cf3235f3b95fda75590d5eabbad0721eed` |
| `family.ribbon` | `a5fc28dc2029cb7711837669ff8907fef2ce2e4b34d907761fb1b8f84946adca` |

**Cross-checks.** The slower generator should reproduce all 1,283,390,479 bytes. The cost script checks the sizes and parts of the arithmetic independently. It omits the large integer masks. Use the Lean command above for the complete test.

```sh
c++ -std=c++17 -O3 checks/series/ribbon_jets.cpp -o .local/ribbon_jets $(pkg-config --cflags --libs gmpxx)
.local/ribbon_jets < .local/family.grid > .local/second.ribbon
cmp .local/family.ribbon .local/second.ribbon
python checks/series/ribbon_cost.py .local/family.grid .local/family.ribbon .local/ribbon.targets --test 244 245 256
```

The remaining checks use `seven.wtn` from [the time-12 calculation](#following-the-orbit-to-time-12) and `transport144.visits` from [the signed error calculation](#tracking-signed-errors). The drawing uses only the table.

```sh
python checks/series/ribbon_sample.py .local/seven.wtn .local/ribbon.targets
python checks/series/ribbon_reader_check.py .local/ribbon.targets .local/transport144.visits lake env lean --run RunMeasurements.lean
python checks/series/ribbon_plot.py .local/ribbon.targets > .local/two-times.svg
cmp .local/two-times.svg docs/data/two-times.svg
```

The [independent interval calculation](series/ribbon_sample.py) tests eight trajectories. All 112 time and distance predictions passed. The [calculator tests](series/ribbon_reader_check.py) check all 91 pairs, all fourteen individual ambiguities in the formulas, the forward errors, missing and corrupted data, and six invalid requests. These samples complement the proof for every real multiplier.

## Checking changes in the errors

[What two measurements establish](../docs/Secants.md) · [Lean statements](../ThreeBody/SpatialRibbonExact.lean) · [Missing data](../ThreeBody/SpatialRibbonSeparation.lean)

Run both checks below on **the same file** from [the full speed test](#checking-the-full-speed-range). The second uses the same input parameters and adds a bound on how the prediction errors change with the multiplier.

```sh
lake env lean --run RunRibbon.lean .local/family.ribbon
lake env lean --run RunRibbon.lean sensitivity .local/family.ribbon
```

The second pass should end with `sensitivity accepted 480 steps`, a tolerance of $`10^{-14}`$ in the normalized variable and seven rejections with the tolerance set to zero. Each visit line gives upper bounds for the time and distance error changes per unit of that variable in multiples of $`10^{-22}`$. A successful second pass alone does not verify the first.

**Missing data.** `mixed` takes a noise bound followed by fourteen entries. Use `'?'` for each missing entry, keeping the other entries in their original slots. At least two readings must be present. For $`m`$ present readings the bound holds with up to $`\lfloor(m-2)/2\rfloor`$ arbitrary errors among them. The command below deliberately discards twelve.

```sh
lake env lean --run RunMeasurements.lean mixed 0.00000000005 1.8793464531 '?' '?' '?' '?' '?' 6.8976789824 '?' '?' '?' '?' '?' '?' '?'
```

The estimate should match the first `two` example above. The [independent calculator tests](series/ribbon_reader_check.py) exercise every retained count from two to fourteen, each with the maximum allowed number of hidden errors. They also check that the program rejects a single reading and an empty list of readings.

## Improving the launch estimate

[Two additional integrations](../docs/Refine.md) separate two launches whose multipliers differ by $`2^{-90}`$. Start with the [verified family and table](#checking-the-full-speed-range). You need the compiled `.local/newton_jets` helper, Python 3.12 with python-flint 0.9.0, and `.local/ribbon.targets` from `RunRibbon.lean table`. Run from the repository root. The numerical guarantees depend on the [two successful family checks](#checking-changes-in-the-errors) on the same `.local/family.ribbon` file.

```sh
lake build ThreeBody.SpatialRibbonCorrections
python3.12 -B checks/series/ribbon_refine_check.py .local/refine .local/ribbon.targets --pair --mixed --faults --direct
```

Use a fresh work directory for a fresh calculation. The [test](series/ribbon_refine_check.py) checks any existing trajectory in that directory again before using it. It generates four integrations of 478 steps each, using about 225 MB for the polynomial files. The two simulated observations use the true multipliers. The two reference integrations use multipliers calculated by the inverse program. The latter receive no access to the true values.

Expect two intersecting intervals after zero and one corrections, then two disjoint intervals at 102 bits plus the propagated measurement error. The two launches used the same reference points. The test compares each estimate with separate rational arithmetic, checks all thirteen possible retained counts for both launches, rejects bad inputs and compares cached results with a direct physical replay.

**To inspect the individual steps**, use the files from that run.

```sh
lake env lean --run RunRefine.lean .local/refine/first.measure
lake env lean --run RunRefine.lean .local/refine/first.measure .local/refine/anchor0
lake env lean --run RunRefine.lean .local/refine/first.measure .local/refine/anchor0 .local/refine/anchor1
```

The three lines of a measurement file are

1. `six` for at least eight good readings out of fourteen, `pair 0 1` to use just two known good slots, or `mixed` to allow missing entries and mistakes.
2. The nonnegative absolute error bound on each good slot, expressed as an integer, fraction or decimal.
3. Fourteen entries, with time followed by distance for each encounter. Use `?` in missing slots in `mixed` mode. If $`m`$ entries remain, at most $`\lfloor(m-2)/2\rfloor`$ may be arbitrarily wrong.

The last output line requests a multiplier and a number of bits. To continue, run `python3.12 checks/series/ribbon_reference.py BASENAME MULTIPLIER BITS` using a new basename and exactly the two values printed on that line. Append the basename to the previous Lean command. A proposed trajectory may fail verification. The current generator accepts requests from 90 to 512 bits.

The default command checks every supplied trajectory from its `.key`, `.wtn` and `.visits` files. For repeated tests, `RunRefine.lean reference BASENAME` prints a compact summary. `RunRefine.lean --cached MEASUREMENTS SUMMARY...` checks the query, precision and slot labels, then trusts the summary values. Use that shortcut only with unchanged output from the reference command. The `--direct` test checks the two corrections again without trusting summaries.

## Following the bodies after contact

For [six complete crossings](../docs/Passage.md) from ordinary positions and velocities, use the following. Allow several minutes. You can replace `all both` with `12 -` to run just one starting point. Omit `--full` in that case.

```sh
lake env lean --run RunPassage.lean all both 960 5 40 > .local/passage.txt
python checks/series/passage.py --full .local/passage.txt
```

Each run starts at series parameter −1/257 or 1/257. The sign selects the starting side. The solver works at 960 bits. It starts with a short step of length $`10^{-6}`$ using 24 terms, then takes five steps of length 16 using 40 terms each. These lengths refer to the internal clock. The first answer (tag `-1`) is halfway from the starting point to impact in physical time. Tag `0` means contact. The other four tags give the elapsed physical time beyond contact.

Expect 36 answers, 324 coordinates, 354 negative checks and 1,344 coefficient vectors across all six paths. The [checker](series/passage.py) reads both clock uncertainties, verifies that the first step crosses zero and checks the positions against [a separate integration](series/defects.py). It tests 324 changes to individual coordinates and rejects reuse of the contact positions at the 30 other queries. As failure controls, `12 - 960 0 40` leaves the first query beyond contact unresolved and `12 - 960 5 2` fails the step check.

## Many times in one run

[RunWindow.lean](../RunWindow.lean) takes the same first 22 numbers as the [single-time program](#forecasting-from-positions-and-velocities). Next give **the positive tolerance first**, then one or more times. Each input line builds one table. After the filename, supply a step count for each direction, the exponent $`k`$ for a grid with $`2^k`$ subdivisions, and the number of accuracy bits. Smaller values can give `inconclusive`. The interpreter can take several minutes for these examples.

```sh
mkdir -p .local
python checks/series/window.py > .local/window.txt
lake env lean --run RunWindow.lean .local/window.txt 0 116 178 > .local/window.out
python checks/series/window.py .local/window.out
python checks/series/window.py --chain > .local/chain.txt
lake env lean --run RunWindow.lean .local/chain.txt 2 90 141 > .local/chain.out
python checks/series/window.py --chain .local/chain.out
```

Expect **12 and 7 successful queries** and **108 and 63 altered coordinates rejected**. The [checker](series/window.py) compares against [a direct Newtonian estimate](../docs/Cartesian.md#how-we-checked-the-answers-independently) for the short times in these tests. It also checks the denominator of each printed fraction, which centers were used and the recorded operation counts. The first run uses 17,515,355 scalar recurrence operations per table. The second uses 56,484,750. See [what the count includes](../docs/Reuse.md#running-a-smaller-table).

As a negative control, repeat the first run with `0 2 3` in place of `0 116 178`. Expect twelve `inconclusive` lines. [Lean proves correctness](../ThreeBody/SpatialWindowShort.lean#L32) of successful outputs even for small plans. The command-line parser and the Python tests run separately.

## Finding positions from one series

After setting up Python above, run these two additional checks from the repository root.

```sh
python checks/series/check.py
python checks/series/certify.py
```

Both commands print a summary. Add `--output report.json` to either to save the detailed results. Use a different file name for each report.

1. [Exact arithmetic](series/check.py) compares [interpolation and power series arithmetic](series/recurrence.py) using two descriptions of the field. Look for 234 exact agreements in each of four examples. That covers all 26 coordinates at orders 0 through 8. From coefficients through order 25 the [physical checks](series/physical.py) test the constraints and the Newton equations with denominators removed, the latter through order 23. Each example must catch three changes. One drops a term of the recurrence, one reverses the clock coordinate, and one alters a coefficient of a four-vector.
2. [Position checks](series/certify.py) use 72 terms with 640-bit interval arithmetic. For the scalene triangle the target times are −10⁻¹¹, 0 and 10⁻¹¹, and the requested position error is 10⁻¹⁷. Each of the three collision examples starts the search from an earlier state with distinct positions. The targets are −10⁻³⁵, 0 and 10⁻³⁵ with error 10⁻²⁷. The search keeps the original clock. Only the subsequent comparison uses the known parameter of the collision. The results include the bracket endpoints, the clock margins and the position intervals.

[The proof guide](../docs/Series.md) relates the checks to the [exact examples](../ThreeBody/SpatialCaseProof.lean#L42). The two Python programs have finite budgets and run separately from Lean. The short times are useful for checking an exact impact. They do not measure the cost of predicting a distant event.

## Computing coefficients in Lean

After building the library and installing the Python dependencies above, run these commands from the repository root.

```sh
mkdir -p .local
python checks/series/rational.py --seed > .local/rational.seed
lake env lean --run RunSeries.lean --seed .local/rational.seed 8 > .local/rows.txt
python checks/series/rational.py .local/rows.txt 8
```

The input has one line per example. Each line gives eight parameters and a starting row of 26 numbers as signed numerators and positive denominators. [Lean](../RunSeries.lean#L191) evaluates the field and computes nine rows per example, including the starting row. The [independent calculation](series/rational.py) checks **104 field entries, 936 series entries and 12 deliberate changes**. The [guide](../docs/Arithmetic.md) explains why the impact examples can use fractions throughout.

## Searching from transformed inputs

The [integer program](../docs/Dyadic.md) takes the same four input lines as the exact coefficient test. It generates all the rows needed by the time search. The only input file is the seed. From the repository root, run the commands in order.

```sh
mkdir -p .local
python checks/series/rational.py --seed > .local/rational.seed
lake env lean --run RunSeries.lean --dyadic .local/rational.seed > .local/forecasts.txt
python checks/series/dyadic.py .local/forecasts.txt
```

Expect **12 forecasts, 16,224 entries and 5,408 distinct indices**. The [driver](../RunSeries.lean#L208) uses masses 1, 2 and 5. It tests a deliberately inadequate working precision on each input. The [independent calculation](series/dyadic.py) uses the gradient of the Hamiltonian and a separate time search. It checks the negative, zero and positive times for every input.

## Checking a rational forecast

Build the Lean library with [the verification instructions](../docs/Verification.md#run-from-source) and use the Python environment above. From the root of the repository run

```sh
python checks/series/packets.py .local/tables
lake env lean --run RunSeries.lean .local/tables/*.packet
```

The [table generator](series/packets.py) reruns the position checks. It writes four files with 72 terms of 26 coordinates each. Its interval calculations check a 550-bit absolute accuracy requirement for every entry. The [Lean test harness](../RunSeries.lean) then runs three checks per target time.

* Repeat the reference bracket test using exact fractions and compare all nine position coordinates. Reject six changes, including reversed endpoints, too few terms and the wrong target.
* Search from the fixed interval −1/2 to 1/2 using 72 terms, without seeing the reference bracket.
* Let the [adaptive solver](../ThreeBody/SpaceSearchBounded.lean#L25) choose its own interval, number of terms and precision with a limit of four levels. Expect `N=16 k=160` for the scalene triangle and `N=64 k=544` for the impact cases. Each search result is checked again and compared with the reference.

All twelve queries should pass in each of the three checks. The [guide](../docs/Search.md) explains why rounded inputs suffice and where their accuracy enters the proof. The comparison with the reference uses the same coefficient data, so it can detect search errors without ruling out a shared error in the data.

For a separate test of the executable interpolation weights, run

```sh
lake env lean --run RunSeries.lean --weights > .local/weights.tsv
python checks/series/weights_check.py < .local/weights.tsv
```

The [weight comparison](series/weights_check.py) checks orders 0 through 12, 24 and 72 against exact polynomial division. Expect 1,755 weights on the interpolation grid and 30 outside it. The check also tests 1,755 monomial identities.

## Moving the center

Use the Python environment above. Run the four commands in this order from the repository root.

```sh
python checks/series/costs.py
python checks/series/recenter.py --jobs 2
python checks/series/recenter_ref.py
python checks/series/recenter_ref.py --compare
```

* [Term counts](series/costs.py) prints the data for [the chart](../docs/Steps.md). For each row it checks the first passing count for the single series and its predecessor using interval arithmetic.
* [Direct calculation](series/recenter.py) takes twenty half steps on each of four examples, once with 91 terms per step and again with 142. It checks all eight blocks after each step and at the start. The 168 roundings all use less than a quarter of their allowance. A deliberately shifted first coordinate fails every time. Omit `--jobs 2` to run on one core.
* [Taylor series and composition](series/recenter_ref.py) checks a twenty-step trip out and back, then starts ten half steps before each known state and advances twenty steps. It checks that the middle time interval contains zero and the position intervals contain the known positions. Steps immediately before and after give strictly negative and positive times. [How the second calculation bounds its error](../docs/Steps.md#an-independent-check-of-the-arithmetic)
* The final command recalculates the finite sums from all **160** stored step inputs by the second method and checks the rounding bounds. The two methods share the polynomial field and Python FLINT.

The scripts write `recenter.json`, `reference.json` and 20 traces of integer vectors under `.local/steps/`. The [formal proof](../ThreeBody/SpaceTightChain.lean#L41) covers the propagation of errors meeting the assumptions. The scripts provide separate numerical evidence for the four fixtures.

## Bounding the second clock

Run `python checks/series/horizon.py` to [evaluate the time estimate](../docs/Horizon.md) for the exact [seven-pass initial conditions](../ThreeBody/SevenVelocity.lean#L19). The script checks the starting invariants with fractions, evaluates the radicals with interval arithmetic and repeats at higher precision. The 256-bit enclosures for the perimeter, the clock bound and its positive lower bound must contain their 768-bit counterparts.

The upper bound on the auxiliary time is about $`5.42\times10^{4674}`$ for a physical time of 12. This calculation does not read the recorded encounters or run the orbit.

## Evaluating the position budget

Run `python checks/series/plan.py` to evaluate the [position budget](../docs/Plan.md) for time 12 and a tolerance of one millionth of a distance unit. The script uses 20,000 and 32,000 bits of working precision. Both runs must produce the same integer limits, including a 4,682-digit step count and 19,617 bits of state accuracy. It checks the margins and compares a formula for the sum of the term counts with 268 small sums calculated directly. The script stops after evaluating the bounds.

## Reusing the series

Run `python checks/series/reuse.py` in the same environment to check the [shared table counts](../docs/Reuse.md). The script tests every possible dividing point on grids of size 0 through 256, trying both outcomes there. It also tests selected points on both enormous grids for the seven-pass input. The two precision runs must agree on all counts. Expect **19,651 comparisons per query**. The script allocates no trajectory table.

## Predicting positions

Use the Python environment above. The high-precision calculations also need a C++17 compiler, GMP and its C++ bindings. The [build instructions](#checking-prescribed-lineups) explain how the compiler finds them. Run the commands below from the repository root. The parentheses keep your shell in the repository root.

```sh
(cd checks && python -m src.predict --example triangle)
(cd checks && python -m src.predict --example binary)
(cd checks && python -m src.predict --example triple)
(cd checks && python -m src.predict --example seven)
python checks/research/verify_prediction.py
```

The program prints lower and upper bounds for each quantity. The [binary example](research/benchmark_spatial_collision.py) includes the positions of the two colliding bodies at time 1/4096. The [triple example](examples/triple.json) reaches the origin at time 1 by a special exact identity. In the [seven-pass example](examples/seven.json), look for a search count of 7 and a smallest distance of about 0.00852846. The [comparison](research/verify_prediction.py) checks the displayed intervals against the internal results and compares the seven passes with 864 separate steps.

To try your own data, copy [triangle.json](examples/triangle.json), edit the numbers and supply the file to `python -m src.predict` from the `checks` directory. Use integers or quoted fractions and decimals. The body indices start at zero. Keep the default finite budget if you are unsure that the requested times are reachable. Exhausting a budget leaves a question unresolved. Read the [scope of the termination argument](../docs/Motion.md#three-different-guarantees) before using `--complete`.

## The collapse threshold

```sh
python checks/research/verify_first_lobe.py \
  --refine
```

The [energy example](../docs/CollisionCounts.md) uses a triangle of height 0.133. Look for **Deliberately shifted samples rejected** and two lines giving the energy bracket. Divide each printed endpoint by 10 to the power 72. On both meshes the resulting interval lies strictly between 0.05126394983418244 and 0.05126394983418245. The [verifier](research/verify_first_lobe.py) checks bounds over a region and then uses three closely spaced trajectories. On both runs, look for **Three height and log-radius readings satisfy the Lean input bounds.** These comparisons feed the [sharper conditional estimate](../docs/CollisionCounts.md#why-the-interval-is-narrower). The program prints the original, wider bracket. The [argument excluding all remaining trajectories](../docs/drafts/first_lobe.md) needs mathematical review.

## Orbits and lineups

```sh
python checks/research/verify_zero_spin.py \
  --refine --propose
python checks/research/audit_zero_spin.py
python checks/research/verify_rotation_response.py \
  --refine
python checks/research/verify_word_boxes.py \
  --refine
```

Run these separately if you only want one comparison. The final command is much slower. Use `--model equal` or `--model unequal` to select just one of its two cases.

* [Connecting orbit](research/verify_zero_spin.py). The two meshes have 657 and 987 cells. Both recover the crossing list 32132222222. The initial numerical estimate only proposes a direction. The proof calculation checks an interval around it.
* [Physical coordinates](research/audit_zero_spin.py). A second implementation checks the same crossing list in different variables using ball arithmetic. Look for **Physical Jacobi audit passed**.
* [Rotation](research/verify_rotation_response.py). The two meshes test the change in the angle needed to close a loop in a fixed frame. Each must reject four deliberately incorrect inputs and print **ROTATION RESPONSE PASSED**.
* [Minimum separation](research/verify_word_boxes.py). The program rebuilds a table from [nine starting guesses per system](research/word_seeds.json). It checks 4,374 overlapping windows per mass choice and mesh. Both the primary and refined runs must pass for each system.

The [periodic motion guide](../docs/PeriodicMotion.md) separates these calculations from the arguments about arbitrarily long sequences. Keep assertions enabled throughout.

## The observation clock

```sh
python checks/research/verify_observation_clock.py
```

The [experiment](../docs/drafts/clock_experiment.md) combines 36 observation times into a question about ever visiting a region. The program should report 194,677 phase comparisons, nine assignments out of 32, and 64 formula controls. It checks that the schedule, interval lengths and distance tolerances match the [Lean inputs](../docs/Uncertainty.md#which-steps-are-checked-in-lean). For this example the decoder succeeds with 56 fractional bits and rejects precisions from 1 to 55. It also checks a single observation with two different initial distributions. Two separate step sizes test the beginning of the orbit in Cartesian coordinates. The later phase estimates use the written argument.

## Checking prescribed lineups

The [lineup guide](../docs/LineupSequences.md#could-we-keep-the-starting-triangle-fixed) explains the two examples. Each system has six cases to check. The middle body can be 1, 2 or 3, and the triangle can face either way before the crossing.

Use Python 3.12, a C++17 compiler and the development files for GMP with its C++ interface, `gmpxx`. The [build helper](src/global_taylor.py) reads `CXX` if set and uses `pkg-config` to find `gmpxx` when available. Otherwise the compiler must find the headers and libraries on its usual search paths. It builds a temporary executable. No third-party Python packages are required for this check.

```sh
python3.12 -I -B \
  checks/research/verify_lineup.py \
  --refine
```

The [checker](research/verify_lineup.py) first compares the shape equations with Newton’s equations at 80 ordinary states. Two controls introduce deliberate errors in the rotation sign and the order of the pair distances. It also rejects singular choices of the starting directions. To run only the controls and the clock arithmetic, replace `--refine` with `--quick`.

With `--refine` the program tests all six cases for both systems at 320 and 384 bits. Expect **24 rows** and a final **LINEUP CHECKS PASSED**. The two meshes use different step sizes, polynomial degrees and subdivisions. They share the same [interval code](src/lineup.hpp) and [rational inputs](research/lineup_centers.json).

* **`sigma`** measures the size of a correction relative to the allowed range. It must stay below 0.05 in these tests.
* **`ratio`** bounds the smallest pair distance divided by the size of the system. It must stay above 0.69.
* **`time`** encloses the duration from a minimum of the system’s size to an adjacent lineup. The two numbers must lie between 1.755 and 1.757 in the original time units.

The checker compares the exact bounds against the [mesh table](../docs/drafts/exact_words_check.md#geometric-checks). To compare a run by eye, take the largest `sigma` and smallest `ratio` across the six rows for each system and precision. These values are rounded to six decimal places.

| Masses | Bits | Max `sigma` | Min `ratio` |
| --- | ---: | ---: | ---: |
| Equal | 320 | 0.045167 | 0.704645 |
| Equal | 384 | 0.041087 | 0.705521 |
| Unequal | 320 | 0.010503 | 0.692507 |
| Unequal | 384 | 0.009625 | 0.693473 |

The [mathematical argument](../docs/drafts/exact_words_check.md) explains why these finite checks would control the joins in an infinite sequence. The [fixed-clock draft](../docs/drafts/inertia_alphabet.md) uses the unequal-mass bounds for a second purpose. The checker verifies the timing inequalities and the separation of its three size ranges. Both arguments still need independent review.

## Checking the almost symmetric flyby

These calculations test the particular starting numbers in the draft. The [Lean theorem for all tolerances](../ThreeBody/EscapeExample.lean#L25) uses a separate proof and needs no numerical bounds from this calculation.

Use the same C++17 compiler and GMP libraries as the [lineup calculation](#checking-prescribed-lineups). From the repository root, run

```sh
python3.12 -I -B \
  checks/research/verify_isosceles_escape.py
```

The [checker](research/verify_isosceles_escape.py) verifies the [example’s exact starting data](../docs/AlmostSymmetric.md#an-example-with-exact-starting-data), compares the equations with physical accelerations at 64 states and tests 128 deliberately incorrect signs. It then uses interval bounds for the whole range of squared tilts from zero through one millionth. The proposed collision-free result requires a **nonzero** tilt.

The two runs should give the following results and finish with **ISOSCELES ESCAPE CHECKS PASSED**.

| Precision | Steps | Shape factor below |
| --- | ---: | ---: |
| 196 bits | 336 | 3.133 |
| 224 bits | 464 | 3.085 |

The factor multiplies the absolute tilt parameter to bound the sine of the distance from the isosceles circle during the computed interval. The [argument for the unbounded interval](../docs/drafts/near_isosceles.md#the-infinite-tail) uses a factor of four. Both calculations enclose the same endpoint using different grids and polynomial degrees.

These checks use the same [equations](src/near_isosceles.py) and [error estimates](src/global_variations.hpp). The numerical bounds and the arithmetic for the escape estimates can be repeated. Extending those bounds to all time requires the written proof.

## Counting distant encounters

Run `python checks/run.py encounters`.

The [late-encounter replay](research/verify_cycle_jump.py) uses [two specified systems](src/cycle_jump.py). The masses are 1, 2 and 3 in one and 1, 1 and 3 in the other. The distance from the third body to the inner pair’s center starts at $`2^{96}`$.

Both runs should count **699,970,842,190** minima of the inner distance before time $`2^{40}`$. The checks use the times of the last minimum before that deadline and the first after it. They also compare two different expansion orders and reject invalid inputs. The symmetric example includes exact two-body collisions.

Read the [indexing argument](../docs/drafts/cycle_jump.md#counting-minima-from-the-same-coefficients) for why there is one minimum per window. This replay omits the separate short integrations described in the note. It does not evaluate every minimum in sequence or resolve the seven-pass example.

## Uncertain starting data

Run `python checks/run.py probability`.

The [probability replay](research/verify_flux_budget.py) checks constants by a separate numerical evaluation and tests an inequality on finite examples. It should report **360 directed factor checks** and **2,187 maximal inequalities**. At zero energy the clearance exponents are 54, 36 and 22 for the three models in the [specified distribution](../docs/drafts/forecast_probability.md#worked-uncertainty-model).

The values come from formulas. This check does not sample a population of orbits or establish the proposed probability theorem.

## Recovering motion from size

Run `python checks/run.py size`.

Five scripts test the [proposed reconstruction results](../docs/SizeRecords.md).

1. [Two spatial collision examples](research/verify_collision_trace_coefficients.py) compare exact coefficients calculated in different ways. These two records agree through degree 12 and differ at 13.
2. [Binary identification](research/verify_binary_identification.py) checks the normalized coefficients and tests mass and direction recovery, including exceptional cases.
3. [Polynomial elimination](research/verify_binary_uniqueness.py) treats the moving case through degree 20. It also runs an alternative check through degree 22 for the stationary case.
4. [The real bounds](research/verify_binary_cutoff.py) address the stationary case through degree 20 in 65,688 subdivision nodes. A separate construction checks that a pair of histories agrees through degree 19 and differs at 20.
5. [Triple collision](research/verify_collapse_inertia.py) tests symbolic identities for recovery of the motion and masses. It also compares 133 cases using high-precision series calculations.

The two pairs of examples in steps 1 and 4 have different starting conditions. The calculations test parts of the derivation. They still require review of how the algebra represents every allowed physical state.

## Collision coefficients at any order

[Run the example with three unit masses](../docs/AllOrders.md#try-three-equal-masses) from the repository root. To compare the [Lean recurrence](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L71) with a separate Newtonian calculation, use Python 3.12 with the standard library.

```sh
lake build \
  ThreeBody.SpatialAllRowsExample
python3 -B checks/research/impact_ledger.py
python3 -B checks/research/impact_program.py \
  lake env lean
```

The [first script](research/impact_ledger.py) checks 2,016 coefficients through order 20 and another 2,016 after relabeling the bodies. Of 96 cases, 66 have a nonzero scalar triple product. The calculation also detects deliberate changes in each of the eleven inputs.

The [second script](research/impact_program.py) compares 2,604 exact fractions across 100 rows from the [Lean program](research/ImpactRows.lean). Twelve original cases go through order 32 and the rest through 24. Four more rows reverse time. The theorem proves the recurrence for all orders. These runs check the output independently on particular inputs.

## Two orbits through order 23

[The result and Lean commands](../docs/LongMatch.md#check-the-proofs) cover the physical orbits, their exact first difference and the accuracy needed to distinguish them. Run these independent checks from the repository root with Python 3.12. They require only the standard library.

```sh
cd checks/research
python3 -B impact_root.py
python3 -B impact_certificates.py
python3 -B impact_resolution.py
```

* [Root checks](research/impact_root.py) bound the residual and contraction for each system with integer intervals and reject six damaged inputs.
* [Source checks](research/impact_certificates.py) reproduce both Lean certificates byte for byte. To write a separate copy, use `--out` with a new directory.
* [Measurement checks](research/impact_resolution.py) verify both gaps at orders 24 and 26 and reject twelve incorrect intervals. At the critical error one pair still has a common possible record. A single sample distinguishes the other.

The [eight negative controls in Lean](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxControls.lean#L66) change the width, center, one matrix column or the proposed output interval. Each change affects both examples. Lean checks these failures independently of Python.

## Opposite energy signs

[The proof and review commands](../docs/HiddenEnergy.md#check-the-proofs) cover two pairs agreeing through order 25. To regenerate the proposed certificates and check the energy intervals and first two differences, run these commands from the repository root with Python 3.12.

```sh
cd checks/research
python3 -B impact_unknown.py
python3 -B impact_precision.py
```

[The generator](research/impact_unknown.py) compares both Lean certificate files byte for byte. [The interval check](research/impact_precision.py) also rejects 24 incorrect intervals. Both scripts use the standard library and files in this directory, including [the root check](research/impact_root.py) and [the certificate generator](research/impact_certificates.py). Lean checks the proposals without executing Python.

## Three alternatives at a collision

[The Lean proof](../docs/ThreeChoices.md#check-the-proofs) includes two examples with three motions giving the same size coefficients through order 17. To regenerate their proposed certificates and compare the Lean files byte for byte, run the following command from the repository root with Python 3.12.

```sh
python3 -B checks/research/impact_three.py
```

[The script](research/impact_three.py) uses the standard library and the adjacent [interval](research/impact_root.py) and [certificate](research/impact_certificates.py) routines. Each box has 15 coordinates. The printed differences at order 18 are rounded for display. Lean checks the bounds with integers. The proof of the two and three reading minimums uses explicit ordinary launches and requires no numerical certificate.

## Five motions and a pair with fixed masses

Rebuild the three proposals for [motions with matching size measurements](../docs/MoreOrbits.md) from the repository root with Python 3.12.

```sh
python3 -B checks/research/impact_clusters.py
python3 -B checks/research/impact_known.py
```

[The first script](research/impact_clusters.py) checks groups of three and five with varying masses. [The second](research/impact_known.py) checks a pair with identical masses. Both compare their generated Lean source byte for byte. Printed decimals are for orientation. The [formal proofs](../docs/MoreOrbits.md#check-the-proofs) independently check every integer bound and include deliberately corrupted proposals.

## The order-19 example

[The increasing example](../docs/Reversal.md#why-order-19-matters) uses the same masses in both motions. From the project root run

```sh
python3 -B checks/research/impact_slope.py
python3 -B checks/research/impact_slope_newton.py
```

[The first](research/impact_slope.py) checks a rational interval certificate for a root in nine variables and compares the generated Lean source byte for byte. [The second](research/impact_slope_newton.py) evaluates Newton’s equations at the rational centers of both fixed-mass examples. The agreeing coefficients there differ by less than $`2^{-230}`$. [Lean proves exact agreement at the enclosed roots](../docs/Reversal.md#check-the-proofs).

## The mass calculator

Build the [verified functions](../docs/MassTest.md#check-the-proofs) before using the [command-line interface](../MassOrder.lean). Run these checks from the repository root.

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialMassInputsExamples
python3 -B checks/research/impact_order.py --run
python3 -B checks/research/impact_ratios.py
```

[The arithmetic check](research/impact_order.py) uses a separate rational subdivision on 51 triples. It shares the underlying equations with the proof. It found 29 cases of order 18 and 22 of order 16. The Lean runtime agreed on all 51, including the four interval endpoints described in [the examples](../docs/MassTest.md#try-the-calculator).

[The interface check](research/impact_ratios.py) covers 21 triples, 31 pairs of ratios and 8 rejected inputs. It includes permutations, common changes of units, exact decimals, fractions and boundary values.

## The three exceptions

With the lighter masses 41 and 59, [one threshold and three isolated points](../docs/ThreeRatios.md#the-split-41-to-59) determine the required order. Both scripts use the Python standard library. The optional runtime comparison needs a built checkout.

```sh
python3 -B checks/research/impact_places.py
python3 -B checks/research/impact_exceptions.py --run
```

[The modular check](research/impact_places.py) reconstructs the two tables from the reduced equations. It checks 19 and 107 witnesses respectively and rejects the corresponding 126 alterations. [The root check](research/impact_exceptions.py) encloses four roots with contractions and rational subdivision, rejects 16 shifted boxes and reproduces the eight endpoint orders using `MassOrder.lean`. The endpoints around the transition have orders 16 and 18. All six endpoints around the isolated exceptions have order 18.

The [Lean proof](../docs/ThreeRatios.md#check-the-proofs) verifies the global counts and physical implications. It confirms the full 40-place interval for the boundary. It uses wider enclosures for the other three values.

## Checking the transition polynomial

To [reproduce the data](research/impact_discriminant.py) for [the degree-29 transition](../docs/TwoSigns.md), use SymPy 1.14.0 from the pinned requirements.

```sh
python3 -B checks/research/impact_discriminant.py
```

Run again with `--emit` and compare its output with the lines between the two certificate markers in [SpaceRarityDiscData](../ThreeBody/SpaceRarityDiscData.lean#L16). For `--orbit` compare with [SpaceRarityDiscField](../ThreeBody/SpaceRarityDiscField.lean#L16). We reproduced both blocks byte for byte. Lean checks the identities without running Python.

## Checking the measurement limit

For [the ratio measurement problem](../docs/MassPrecision.md), [this check](research/impact_farey.py) uses Python 3.10 or later and the standard library. It shares the polynomial with Lean. It finds neighboring fractions by inserting one mediant at a time. For the eight smallest caps it also scans all denominators. It checks all 16 bit counts and rejects 48 altered certificates.

```sh
lake build ThreeBody.SpatialFareyWitness
python3 -B checks/research/impact_farey.py --run
```

With `--run` the script compares all 16 pairs and bit counts to the Lean program. It searches 227 intervals directly and checks the validity and minimum denominator of each returned witness. All four outcomes occur. Omit `--run` to run just the Python checks on the global limits.

## Checking the two changes in the count

[The smaller share of the lighter pair](../docs/LightSplit.md) determines exactly how many choices of the heaviest mass require orders 19 or 20. For a separate check of where that number changes, run

```sh
python3 -B checks/research/impact_splits.py
```

[This calculation](research/impact_splits.py) uses only the standard library and adjacent scripts. It shares the reduced equations with Lean and uses a different method to check the two transition points. It encloses the solutions of two systems of three equations with rational intervals and rejects twelve shifted boxes. The extra digits come from this calculation. [The proof in Lean](../docs/LightSplit.md#check-the-proofs) gives the global count, endpoint rules and its own bounds for both cutoffs.

## Checking the critical mass ratio

[The cutoff and its unique split](../docs/CriticalMass.md) have separate Lean proofs. These two scripts use the Python standard library and the other files in this directory’s `research` subdirectory.

```sh
python3 -B checks/research/impact_optimum.py
lake build ThreeBody.SpatialMassInputsExamples
python3 -B checks/research/impact_band.py --run
```

[The first script](research/impact_optimum.py) uses rational intervals around a stationary point to check 120 places of the ratio and 60 of the lighter share. It excludes six shifted boxes and tests four pairs of heavy ratios. The global argument that this is the unique optimum is in [Lean](../ThreeBody/SpaceRarityOptimal.lean#L38).

[The second script](research/impact_band.py) searches for the ends of the interval on an integer grid. It finds 6, 78 and 214 splits in the three examples. Add `--run` to compare the two inside and two outside cases per example with the mass calculator. The search relies on the [single interval theorem](../ThreeBody/SpatialMassBandRule.lean#L30) for the chosen ratios.

[The count proof](../docs/MillionSplits.md) uses twelve sets of trial numbers. Run `python3 -B checks/research/impact_band_points.py` to generate them. Each line gives the heavy mass, the smaller lighter mass, then two or three numerators with common denominator 10 to the 30th power. [The generator](research/impact_band_points.py) uses decimal arithmetic. Lean independently checks the rational numbers and the resulting counts.

For the [automatic search](../docs/GridSearch.md), run `python3 -B checks/research/impact_grid.py --run`. [This check](research/impact_grid.py) compares the executable with exhaustive tests for eight small totals and separate endpoint searches for the three examples. It also checks the upper limit on the lighter total and nine rejected inputs.

### The exact mass threshold

[The proof guide](../docs/CriticalAlgebra.md) connects the physical threshold to a degree-401 polynomial. Rebuild the integer tables with the standard library. Then run the independent identities check with `python-flint` installed from [the pinned requirements](requirements.txt).

```sh
python3 -B checks/research/impact_tables.py
python3 -B checks/research/impact_401.py ThreeBody
```

[The generator check](research/impact_tables.py) compares the seven generated Lean files and both Bézout lists. Its inputs are [three lists](research/optimum_full.json) and a [support file](research/optimum_support.json). The generator divides the first list by its content to obtain the primitive polynomial and differentiates the original list to obtain the denominator. The next two lists are numerators. The support file supplies the third numerator. [The identities check](research/impact_401.py) tests the original squared speed equation and its tangent determinant. It rejects 17 changed inputs. Lean checks the link to the global optimum independently.

## Checking direct rounding

[The rounding test](../docs/Rounding.md) assumes masses 41, 59 and a rational heaviest mass. Run the [independent arithmetic checks](research/impact_rounding.py) from the repository root with Python 3.10 or later. The script uses the standard library and shares the polynomial and the Python fraction search in `impact_farey.py`.

```sh
lake build ThreeBody.SpatialRoundingHistory
python3 -B checks/research/impact_rounding.py --run
```

For the first 48 caps the script tries every allowed fraction between 56 and 57, including the endpoints, across a finite range of grids. It checks 186 changes of unit. With `--run` it compares 62 rows against Lean, including the two working precisions, the absolute error budget and the divisor for relative error. Lean proves the complete set of working precisions without running this script.

## The order-20 cutoff

[Lean proves the identification result for every positive mass triple](../docs/Twenty.md#check-the-proofs). To cross-check the last part of the proof, run this from the repository root with Python 3.12.

```sh
python3 -B checks/research/impact_twenty.py
```

[The script](research/impact_twenty.py) reads polynomials from the Lean sources. It checks 84 rational interpolation points and 32 normalizations. It retains the known example before using order 20 and excludes it with order 20. Changing the subdivision order and using rational endpoints gives 550 terminal boxes at maximum depth 17. Lean checks [291 terminal boxes](../ThreeBody/SpaceFlyoutCoulombImpactKnownBoxes.lean#L304) using [outward bounds on a grid](../ThreeBody/SpaceFlyoutCoulombImpactKnownDyadic.lean#L44) with spacing $`2^{-48}`$. Neither calculation relies on rounding to the nearest floating-point number.

## Negative energy

Run `python checks/run.py collapse`.

* [Energy curve](research/verify_direct_fold.py) checks two mass triples, the intervals enclosing the minimum energies and four pairs of distinct arrival times. It also checks label permutations, examples outside the two geometric tests and rejections of inconsistent data. Floating-point work helps find trial paths. The [interval checker](src/collapse_action.py) bounds the error using rational arithmetic.
* [Deadline](research/verify_prompt_collapse.py) checks the inequalities used to exclude earlier lineups, two dyadic grids and a separate decimal-grid comparison with 218,052 cells. It tests that the three example energies lie within the claimed range of the deadline test.

For masses 8, 9 and 10, the lines beginning with `Pair -9.575` should give times near **0.9788860153** and **1.0342265782**. The [negative-energy guide](../docs/NegativeEnergy.md) explains why the count near this minimum still needs review.

For a second test, run `python checks/research/verify_negative_count.py`. It checks the [size criterion](src/two_direct.py), five pairs of arrival times and rejection of incompatible data. Each time interval has width at most $`2\cdot10^{-11}`$. The search receives no time estimates. For the triangle with masses 17, 26 and 41 at energy −35/8, look for **1.10596763579** and **6.15243830555**. The line for energy −9.90 uses masses 3, 4 and 5 and a size ratio above 0.82, inside the [larger exact range](../docs/TwoLaunches.md).

Lean checks the [number of direct launches and the two initial signs](../ThreeBody/UnequalLaunch.lean#L62) in the 17–26–41 example at −35/8. The decimal times use [separate error estimates](../docs/drafts/collapse_action.md). The claims about earlier lineups in the [calculation](research/verify_negative_count.py) also rely on the [draft argument](../docs/drafts/negative_count.md).

## What is included

The [Python runner](run.py) starts each of the nine Python checks in a separate process. The [calculation modules](src/) contain the parts used by these replays. The [verification scripts](research/) test them. Other programs mentioned by name in the technical drafts belong to the wider research project. The full trajectory solver and the Lean proofs are independent of this Python environment.
