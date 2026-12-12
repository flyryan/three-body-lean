# Reproduce the calculations

[Project](../README.md) · [Technical drafts](../docs/drafts/README.md) · [Run Lean separately](../docs/Verification.md)

The [nine Python checks](#run-from-the-repository-root) cover close encounters, uncertainty, recovery from measurements and collapse. Three checks run separately. The [lineup](#checking-prescribed-lineups) and [flyby](#checking-the-almost-symmetric-flyby) calculations also use C++. The [seven-pass calculation](../docs/Verification.md#checking-the-seven-pass-calculation) uses only the Python standard library.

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

The [late-encounter replay](research/verify_cycle_jump.py) uses [two specified systems](src/cycle_jump.py). The masses are 1, 2 and 3 in one and 1, 1 and 3 in the other. The distance from the third body to the inner pair’s center starts at $2^{96}$.

Both runs should count **699,970,842,190** minima of the inner distance before time $2^{40}$. The checks use the times of the last minimum before that deadline and the first after it. They also compare two different expansion orders and reject invalid inputs. The symmetric example includes exact two-body collisions.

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

## Negative energy

Run `python checks/run.py collapse`.

* [Energy curve](research/verify_direct_fold.py) checks two mass triples, the intervals enclosing the minimum energies and four pairs of distinct arrival times. It also checks label permutations, examples outside the two geometric tests and rejections of inconsistent data. Floating-point work helps find trial paths. The [interval checker](src/collapse_action.py) bounds the error using rational arithmetic.
* [Deadline](research/verify_prompt_collapse.py) checks the inequalities used to exclude earlier lineups, two dyadic grids and a separate decimal-grid comparison with 218,052 cells. It tests that the three example energies lie within the claimed range of the deadline test.

For masses 8, 9 and 10, the lines beginning with `Pair -9.575` should give times near **0.9788860153** and **1.0342265782**. The [negative-energy guide](../docs/NegativeEnergy.md) distinguishes a certified numerical interval, the draft argument for how many launches exist, and the more limited count proved in Lean.

## What is included

The [Python runner](run.py) starts each of the nine Python checks in a separate process. The [calculation modules](src/) contain the parts used by these replays. The [verification scripts](research/) test them. Other programs mentioned by name in the technical drafts belong to the wider research project. The full trajectory solver and the Lean proofs are independent of this Python environment.
