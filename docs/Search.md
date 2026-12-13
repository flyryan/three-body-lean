# Finding the requested time with rational arithmetic

[Project](../README.md) · [Series solution](Series.md) · [Run the program](../checks/README.md#checking-a-rational-forecast) · [Proofs by subject](ProofIndex.md#31-the-search-for-a-time) · [Every audited step](AuditSearch.md)

A series gives positions and a clock together. We usually know the time we want, such as noon, and need to find the point in the series that corresponds to it. Two bodies could collide exactly then. The clock still increases through contact, but its rate drops to zero. That makes a decision based on a rounded clock reading especially risky.

[An executable Lean program](../ThreeBody/SpaceSearchBounded.lean#L25) finds the time using fractions. When it succeeds, it returns **positions and the finite data needed to repeat the calculation**. Its inputs include a way to ask for more precise coefficients. The [accuracy requirement](../ThreeBody/SpaceSearch.lean#L29) matters. A table of numbers by itself cannot establish that it describes the intended motion.

The [integer version](Dyadic.md) computes its own tables from the transformed starting state. We also tested the time search in isolation to check its decisions independently of the coefficient generator.

## What happened in the tests

The three impact examples each start the search at a time before the collision. We ask for positions just before, exactly at and just after contact. A fourth example starts with a [triangle whose relative velocities leave its plane](../checks/series/cases.py). For each of its three target times all three bodies are apart.

| Example | Target times | Terms used per answer | Requested coefficient precision | Final interval width in the series parameter |
| --- | ---: | ---: | ---: | ---: |
| Scalene triangle | 3 | 16 | 160 bits | 2⁻⁶⁶ |
| Bodies 1 and 2 meet | 3 | 64 | 544 bits | 2⁻¹⁰³ |
| Bodies 2 and 3 meet | 3 | 64 | 544 bits | 2⁻¹⁰³ |
| Bodies 3 and 1 meet | 3 | 64 | 544 bits | 2⁻¹⁰³ |

The [adaptive search](../RunSeries.lean) chose an order, precision and interval for each target. It used neither the known impact parameter nor the independently calculated bracket. Each result passed the rational test a second time. We compared the nine coordinates for each answer with a separate calculation. We also tested six ways of spoiling each reference calculation. The checker rejected all 72.

The [test data](../checks/series/packets.py) come from 640-bit interval calculations in Python. They supply 72 terms to an absolute error below 2⁻⁵⁵⁰ per coordinate. The four search levels in this test ask for at most 64 terms and 544 bits. This is a numerical check of the data supplied to the Lean program. The [general theorem](../ThreeBody/SpatialPacket.lean#L68) states what the program guarantees whenever its inputs meet the specified accuracy.

## How the search makes decisions

The [clock](Series.md#why-the-clock-is-part-of-the-answer) has two coordinates $`X,h`$ with $`h>0`$. For target time $`T`$ we compare $`X-Th`$ with zero. The [test](../ThreeBody/SpaceSearch.lean#L61) includes allowances for the terms left out, the errors in the coefficients, and uncertainty in the supplied time.

Imagine we know the clock is before noon at the left end of an interval and after noon at the right. Check its reading in the middle.

* Definitely before noon? Try the right half.
* Definitely after noon? Try the left half.
* Too close to call? Try the middle half.

In the last case the new interval could miss the target. **Every proposed answer must pass fresh tests at both ends.** The program drops a failed attempt and can start again with more terms and more precise input.

At level $`j`$, starting with zero, the [schedule](../ThreeBody/SpaceSearchStage.lean#L19) uses $`N=8\cdot2^j`$ terms and $`k=8N+32`$ bits of absolute precision. It tries up to $`j+1`$ intervals, each allowing at most $`k`$ halvings. The initial half-widths are 1/4, 5/8, 13/16 and so on, approaching 1. The [proof of convergence](../ThreeBody/SpaceSearchConverge.lean#L68) uses the way each fixed finite sequence of decisions settles at high precision. The clock can hit the target exactly at a midpoint.

## What a pass means

For an ordinary start, choose any valid [initial coordinates](../ThreeBody/SpatialSeeds.lean#L51) and any positive rational tolerance.

1. Supply approximations to the target time and the series coefficients with error at most $`2^{-k}`$ whenever the program asks for $`k`$ bits. The program also needs two [mass fractions](../ThreeBody/SpaceSearchProduce.lean) to that accuracy to reconstruct positions about the center of mass.
2. [The search succeeds at some finite level](../ThreeBody/SpatialPacket.lean#L68) exactly when the time lies inside the longest flight. Nonzero angular momentum ensures this for every time. Every sufficiently large level limit [returns the same first success](../ThreeBody/SpatialPacket.lean#L51).
3. The [finite record](../ThreeBody/SpaceSearchPacket.lean#L31) includes the bracket, the terms used, the precision, the target time and the two mass fractions. For the supplied values it uses only fractions to check the inequalities and reconstruct all nine coordinates relative to the center of mass. Given [the accuracy of these entries](../ThreeBody/SpaceSearchPacket.lean#L34), a [verified record](../ThreeBody/SpaceSearchPacket.lean#L53) proves the stated accuracy. Adding the known center-of-mass motion [restores physical positions](../ThreeBody/SpatialPacket.lean#L29).

The program can also [stop at a chosen level](../ThreeBody/SpaceSearchBounded.lean#L80) and report that no test passed within that budget. This leaves both a slow calculation and a time outside the flight possible.

## The role of interpolation

The coefficient recurrence needs [rational weights](../ThreeBody/SpaceWeight.lean#L33) for the values of a polynomial at integer points. Lean proves that an executable table of weights gives exactly the coefficients of the Lagrange basis used in the [series proof](Series.md#3-compute-the-coefficients). A separate check compares 1,755 weights with exact polynomial division, plus 30 values outside the interpolation grid. The [Lean coefficient generator](Arithmetic.md) uses these weights. We tested it separately on rational starting states. The position runs above use precomputed coefficient tables.
