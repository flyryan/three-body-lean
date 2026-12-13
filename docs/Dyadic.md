# Forecasts from transformed starting data

[Project](../README.md) · [Series](Series.md) · [Exact arithmetic](Arithmetic.md) · [Time search](Search.md) · [Proof index](ProofIndex.md#36-from-starting-rows-to-positions) · [Every audited step](AuditDyadic.md) · [Run these checks](../checks/README.md#searching-from-transformed-inputs)

The [search for a physical time](Search.md) needs more coefficients whenever the current approximation fails its accuracy test. Where do those coefficients come from? **The [Lean program](../ThreeBody/SpatialDirectProgram.lean#L28) can now produce them as it searches.** You give it the starting state in the coordinates of the series, the eight system parameters, the requested time, two mass fractions and the position tolerance. You do not have to supply any later state, interval around the target or series table.

For ordinary starting positions and velocities, the [program for physical data](Cartesian.md) also computes the initial row and restores the motion of the center of mass.

## The guarantee

At an ordinary start, [the input conditions](../ThreeBody/SpatialDirectProgram.lean#L38) tie those numbers to the physical system. For instance, they require that the starting row represents the transformed positions and momenta for the chosen coordinates. A sequence of increasingly accurate integer intervals can describe a number even when it has no exact representation as a fraction.

Under those conditions, for any positive rational tolerance,

* [Every successful search](../ThreeBody/SpatialDirectCertificate.lean#L33) gives a certificate, a physical time inside the flight and all three positions within the requested tolerance, after adding the motion of the center of mass.
* [Increasing the search limit](../ThreeBody/SpatialDirectCertificate.lean#L39) eventually produces an answer exactly for times in the flight.
* [The version without a limit](../ThreeBody/SpatialDirectCertificate.lean#L46) needs a proof that the target is reachable. The proof is used to establish termination. It supplies no numbers to the computation.

The returned coordinates are relative to the center of mass. The test can succeed at a two-body collision. If all three meet and the chosen time is beyond that endpoint, no successful certificate exists. Lack of an answer at a particular search limit leaves that question open.

## How much precision is enough?

Store a midpoint $`m`$ and an error radius $`r`$ as two integers. At precision $`n`$ they represent all $`x`$ such that

```math
|x-m\,2^{-n}|\le r\,2^{-n}.
```

[Integer arithmetic](../ThreeBody/SpatialProduct.lean#L83) keeps that guarantee through every multiplication, addition, subtraction and rational constant. Even at a single precision, a radius can grow when two numbers are multiplied. The program inspects every radius before using a table. If a coefficient needs $`k`$ accurate bits, the [integer test](../ThreeBody/SpatialPrecision.lean#L30) is $`r\,2^k\le 2^n`$.

For any **fixed finite** number of rows and any requested accuracy, [all the entries pass simultaneously](../ThreeBody/SpatialCompute.lean#L42) once the working precision is high enough. The proof uses convergence of the input intervals and the [error propagation rules](../ThreeBody/SpatialNames.lean#L44). Each attempt starts with fresh inputs at the new precision. The [search starts at](../ThreeBody/SpatialPrecision.lean#L17) $`k+32`$ bits and doubles the working precision on failure. It [keeps the successful table](../ThreeBody/SpatialBatch.lean#L17) for all the time comparisons at that level.

This argument places no limit on how fast the input intervals must shrink. A runtime estimate would need to account for that as well as the work per arithmetic operation.

## How the program avoids repeated work

The [field](Arithmetic.md#from-one-row-to-the-next) has 26 outputs. They share many of the same intermediate quantities. The program lays out an ordered list of operations so it can calculate each common quantity just once per power of the series.

Consider a product of two series. To find its coefficient at degree $`j`$, use

```math
[ u^j ]\,A(u)B(u)=\sum_{i=0}^j A_i B_{j-i}.
```

The [convolution proof](../ThreeBody/SpaceArithCircuitConvolution.lean#L36) justifies that operation. The [table theorem](../ThreeBody/SpaceArithCircuitTable.lean#L56) relates the stored entries to the same series as the [interpolation calculation](Arithmetic.md). A [checker](../ThreeBody/SpaceArithCircuitVerify.lean#L60) verifies a proposed list of operations against the equations and [falls back to a proved construction](../ThreeBody/SpaceArithCircuitProposal.lean#L54) if necessary.

## Twelve forecasts

All examples use masses 1, 2 and 5. The first starts with a triangle with unequal sides. Each other example starts at the exact collision of a different pair. We ask for three times per example.

| Starting state | Requested times | Position tolerance | Terms chosen | Required bits per coefficient |
| --- | --- | ---: | ---: | ---: |
| Unequal-sided triangle | $`-10^{-11},0,10^{-11}`$ | $`10^{-17}`$ | 16 | 160 |
| Pair 1 and 2 in contact | $`-10^{-35},0,10^{-35}`$ | $`10^{-27}`$ | 64 | 544 |
| Pair 2 and 3 in contact | Same | Same | 64 | 544 |
| Pair 3 and 1 in contact | Same | Same | 64 | 544 |

[Lean generated the tables](../RunSeries.lean#L208) from four rational starting rows. It rejected a deliberately inadequate four-bit calculation on each example. A [separate interval calculation](../checks/series/dyadic.py) started with the Hamiltonian and used 1,152 bits of working precision. It checked the input time, mass fractions, every coefficient used, both ends of the time interval and all nine position coordinates. **All twelve forecasts passed.** There were 16,224 coefficient comparisons covering 5,408 distinct combinations of example, series order and coordinate. Each starting row serves three targets.

These are short intervals. In the three collision examples the impact is the center of the series. The [earlier-start tests](Search.md#what-happened-in-the-tests) use tables prepared at an ordinary state before contact. The formal physical guarantee above starts with three distinct positions. The separate [coefficient theorem](../ThreeBody/SpatialReadout.lean#L61) applies to the transformed rows even at contact.
