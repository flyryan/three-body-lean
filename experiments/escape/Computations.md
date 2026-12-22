# Tests of the escape calculations

[Extension and open steps](README.md) · [Steps 721–755](Steps.md) · [Checked paper](../../papers/escape/README.md)

The two comparisons below combine a direct evaluation of force terms with a second expression for the outcome. The code tests finite grids and selected real data. The separate Lean files have the hypotheses written in those files. An application to an actual trajectory must also supply the hypotheses.

## Two radial lifts

[Direct kernel](tests/fly-coupling/modes.cu) · [Independent formula](tests/fly-coupling/oracle.cc) · [Counts, timings and hashes](tests/fly-coupling/report.json) · [Rational controls](tests/fly-coupling/rational.py)

The sweep modulo 8,191 visited 67,076,100 pairs. Of these, 24,568 were marked degenerate. Each signed reading vanished 8,186 times on the remaining pairs. The two lists were disjoint. The unweighted sum missed 16,372 resonant cases. The weighted sum survived every regular case. All four altered entries were detected. The earlier [discarded calculation](tests/fly-modes) omits a derivative product. It is retained only to exhibit that error.

The [two-lift bound](tests/fly-coupling/LiftPair.lean) and [physical sign control](tests/fly-coupling/PhysicalLift.lean) passed separate Lean checks and fresh replay. The second check took 93.17 seconds. Opposite signs in scaled units can correspond to the same physical sign if the width changes sign. Both physical examples in the second file have $d>2$. The [width calculation](tests/fly-coupling/width.py) checks both signs directly.

## Three distinct poles

[Direct kernel](tests/fly-radial-test/poles.cu) · [Independent formula](tests/fly-radial-test/oracle.cc) · [Counts, timings and hashes](tests/fly-radial-test/report.json) · [Rational controls](tests/fly-radial-test/rational.py)

Normalize the middle mass and sum of gaps to one. The test modulo 499 visited 123,257,988 triples with both exterior masses and both gaps nonzero. It identified 247,009 cases with zero total mass and 246,519 coinciding-pole configurations. The regular inputs had 244,048 rank losses and 246,022 simultaneous zeros of the longitudinal readings, with no overlap. The code caught an extra inverse gap in an earlier formula and detected four altered entries.

Over the rationals, masses $(1,32,2)$, gaps $(3,5)$ and transverse offsets $(1,-5)$ give a simultaneous cancellation of the transverse readings. The spin is nonzero and a longitudinal test remains positive. [StraightRows](tests/fly-radial-test/StraightRows.lean) proves real inequalities, a finite set of candidate slopes and the conditional row tests. Its standalone fresh replay took 113.91 seconds. The [complete route from the trajectory](StraightExitPlan.md) needs independent verification.

## Repetition

The original comparison used a CUDA device with architecture `sm_89`, NVRTC, Python 3.12 and g++ with OpenMP. Use the [shared driver](../turning/review/cuda-probes/gpuwork.py) and set `NVRTC_SO` to your installed libnvrtc. Start in this directory. The drivers write temporary binaries and result files, so run them in fresh copies.

```bash
set -eu
export PYTHONPATH="$PWD/../turning/review/cuda-probes"
work=$(mktemp -d)
for test in fly-coupling fly-radial-test
do
  cp -R "tests/$test" "$work/"
  (cd "$work/$test" && python3 -B rational.py && python3 -B bench.py)
done
(cd "$work/fly-coupling" && python3 -B width.py)
```

| Test | Three CPU workers | GPU kernel | GPU driver total |
| --- | ---: | ---: | ---: |
| Two lifts | 13.438 s | 0.00541 s | 0.295 s |
| Three poles | 6.804 s | 0.00528 s | 0.333 s |

The totals include context creation, runtime compilation, transfers and teardown. Input generation and the independent formulas are timed separately in the linked records. These measurements describe the original runs. They imply no general performance or existence theorem.
