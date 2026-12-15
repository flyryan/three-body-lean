# Checking final rotation and distance calculations

[Physical interpretation](../../docs/Spin.md) · [Lean statements](../../docs/AuditSpin.md) · [Polynomial construction](../shooting/README.md)

Run the commands from the repository root after [setting up Lean](../../docs/Verification.md). The supplied transcripts are results of executing Lean. Their digits depend on the runtime. The implications of successful returns are [proved in Lean](../../ThreeBody/SpaceFlyoutShiftBatch.lean#L47).

## Two short examples

```sh
lake build ThreeBody.SpaceFlyoutShiftAllow
lake env leanchecker --fresh ThreeBody.SpaceFlyoutShiftAllow
lake env lean --run WaveProbe.lean 192 6 6 p 1 1 f 0 0 1 i 1 1 1000000
lake env lean --run WaveDistance.lean 192 8 6 p 1 1 1 1 1000000000000000000000000
python3 -B checks/wave/examples.py
```

The fresh replay checks dependencies too. You can omit it when you only want to try the programs.

The first three numbers select the arithmetic precision in bits, polynomial order and number of inverse refinements. Then give `p` for speed or `e` for energy followed by a numerator and a positive denominator. Both examples use outward speed one. Replace `p 1 1` with `e -2 3` for energy −2/3.

* [WaveProbe](../../WaveProbe.lean) takes any number of groups of four arguments. Use `f` to turn a launch velocity into a final rotation, or `i` for the inverse. The next three integers are the lower numerator, upper numerator and common positive denominator. The example asks for the rotation from a standing start and the launch that gives final rotation $`10^{-6}`$.
* [WaveDistance](../../WaveDistance.lean) takes triples of integers describing positive target distances in the same format. Here the limiting gap is $`10^{-24}`$. The program requires disjoint intervals before printing a result.

Each output line starts with the mode, speed or energy, precision, order and number of refinements. A probe then prints the direction, the two input endpoints and the two output endpoints. A distance request prints its two input endpoints followed by the lower launch interval and then the higher one. The pairs are inclusive. For example, [the fifth output line](distance8.txt#L5) has four velocity bounds for the second example.

The [short Python check](examples.py) uses only exact fractions from the standard library. It checks the printed decimals, the allowed rounding in [both examples](../../docs/Spin.md#an-example-with-room-to-round) and the limits of the test. It accepts the extra margin $`9.99\times10^{-15}`$ at order eight for the gap $`10^{-24}`$ and rejects $`10^{-14}`$.

To check the command-line error cases, run `lake env python3 -B checks/wave/refusals.py` from the root. [Fourteen test cases](refusals.py) cover invalid inputs and a request at order six for two intervals too close to separate. The test requires a nonzero exit code, the expected diagnostic and no numerical output.

For an example with the numerical tests checked by the Lean kernel, see the [order-five proof](../wavekernel/README.md).

## Independent calculation

Use Python 3.12 with `python-flint==0.9.0` for the larger orders. The [probe checker](probe.py) and [distance checker](distance.py) use a [separate harmonic expansion](../shooting/homology.py), [bounds on the derivative](../shooting/bracket.py) and outward rounding on a grid of width $`2^{-240}`$. Every reported interval must overlap its independently calculated counterpart. Both checkers require the complete query list for each order. The last two commands in each group also check strict inclusion in the earlier result for every shared query.

```sh
python3 -B checks/wave/probe.py checks/wave/probe6.txt 6
python3 -B checks/wave/probe.py checks/wave/probe8.txt 8 --earlier checks/wave/probe6.txt
python3 -B checks/wave/probe.py checks/wave/probe12.txt 12 --one --earlier checks/wave/probe8.txt

python3 -B checks/wave/distance.py checks/wave/distance6.txt 6
python3 -B checks/wave/distance.py checks/wave/distance8.txt 8 --earlier checks/wave/distance6.txt
python3 -B checks/wave/distance.py checks/wave/distance12.txt 12 --earlier checks/wave/distance8.txt
```

| Order | Speed or energy choices | Rotation and inverse intervals | Launch intervals for distance requests | Point targets passing the width test, by branch |
| --- | --- | --- | --- | --- |
| 6 | 14 | [224](probe6.txt) | [140](distance6.txt) | 108 of 112 |
| 8 | 14 | [224](probe8.txt) | [168](distance8.txt) | 134 of 140 |
| 12 | 1 | [16](probe12.txt) | [22](distance12.txt) | 16 of 20 |

All 464 probe intervals and 330 distance-branch intervals overlapped. For requests repeated at higher precision, 240 probe intervals and 152 distance-branch intervals were strictly nested. The last column counts each branch of a single-distance request separately. It excludes requests covering a range of distances. It tests zero added padding. An unsuccessful width test leaves open whether a particular rounded velocity works.

## Recompute every output

The [replay script](replay.py) runs each query batch again and compares the resulting bytes to the corresponding text file. It leaves the saved files in place. The full sweep is substantially slower than reading the transcripts. On the machine used here the two order-twelve calculations alone took about an hour together.

```sh
lake build ThreeBody.SpaceFlyoutShiftAllow
for degree in 6 8 12
do
  lake env python3 -B checks/wave/replay.py probe "$degree"
  lake env python3 -B checks/wave/replay.py distance "$degree"
done
```

For a quicker check, try just the first command inside the loop with `6` as the final argument. Input validation rejects negative denominators, reversed endpoints and values outside the [supported ranges](../../docs/Spin.md#what-can-we-ask). A low order or precision can also leave two intervals overlapping. Increasing the order has no general guarantee of success.
