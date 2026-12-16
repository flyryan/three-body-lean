# How accurately must we measure the mass ratio?

[Try a reading](#try-a-reading) · [The exact limit](#the-exact-limit) · [Large denominators](#large-denominators) · [Lean](#check-the-proofs)

A pair of bodies collides. We want to know how much of the [size graph at that instant](Twenty.md#how-much-do-we-have-to-measure) we need to identify the motion. Suppose the two lighter masses are 41 and 59. If we know the heaviest mass only approximately, can we still choose the right order?

**Yes, when the error is small enough.** Write the masses as $`100q,41,59`$. Assume $`q`$ is a fraction at least 0.59. Suppose its denominator in lowest terms is at most a million. An absolute error of at most $`2^{-38}`$ in $`q`$ always suffices. Give up one binary place, allowing twice as much error, and the same reading can fit two different answers.

This tells us **how much information to collect**. Order 16 means keeping the exact coefficients through $`J_{16}`$ in the expansion of the moment of inertia at time $`t=\tau+u^3`$, where $`\tau`$ is the collision time. Order 18 goes two places further. We want the least order that works for **every** motion with those masses when the energy is unknown. Identifying the actual trajectory still calls for the exact masses, gravity and coefficients, with the [usual symmetries](Twenty.md). The error bound here concerns only the ratio $`q`$.

If the instrument [rounds the heaviest mass ratio directly](Rounding.md), fewer places may suffice. The choice of rounding grid matters. There is a separate [rounding test for the two lighter masses](LightSplit.md#what-rounding-changes). It predicts how many real choices for the third mass would require going beyond order 18.

## Try a reading

Let $`D`$ bound the reduced denominator. Report $`p`$ with an error at most $`e`$ in either direction. The calculator considers every allowed ratio in the closed interval $`[p-e,p+e]`$. It returns a fraction with the smallest denominator for each possible answer.

| $`D`$ | Reading | Error | What fits? |
| ---: | ---: | ---: | --- |
| 100 | 56.368 | 0.0001 | No allowed fraction |
| 100 | 56.368 | 0.00025 | Only 16, for example $`4904/87`$ |
| 100 | 56.3684 | 0.0001 | Only 18, for example $`1071/19`$ |
| 100 | 56.368 | 0.0005 | Both, for example $`3833/68`$ and $`1071/19`$ |

In the first row the measurement conflicts with the assumptions. In the last row a more precise measurement could settle the question. If we simply want a safe order, 18 covers both possibilities.

From the repository root, after [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialFareyWitness
lake env lean --run MassPrecision.lean --bounded 100 56.368 0.0005
lake env lean --run MassPrecision.lean --interval 56.368 0.0001
lake env lean --run MassPrecision.lean --cap 100 1000000
```

* `--bounded D p e` checks [exactly which orders fit](../ThreeBody/SpatialFareyWitness.lean#L37). For each order it intersects the allowed range with the reading and [finds a fraction of smallest denominator](../ThreeBody/SpatialFareyRational.lean#L38) by continued fractions. If even that denominator exceeds $`D`$, the order is impossible.
* `--interval p e` drops the denominator bound. Now the first row allows order 16. [Ambiguity means both orders really occur](../ThreeBody/SpatialFareyInterval.lean#L47). Keep halving the error and [every fixed rational input eventually gives a definite answer](../ThreeBody/SpatialFareyRefine.lean#L50).
* `--cap D` gives the closest opposing fractions and the number of binary places that guarantee a decision **before** seeing any reading.

The [command](../MassPrecision.lean) accepts exact fractions or decimals for $`p`$ and $`e`$. The proofs concern its underlying functions. Parsing, formatting and the execution of a particular command are separate checks.

## The exact limit

For rational $`q`$ the answer changes once, at [an irrational number](TwoSigns.md) a little above 56.36825. For real $`q`$ there are [three further exceptions](ThreeRatios.md#the-split-41-to-59) where orders 19 or 20 occur. All three are irrational, so the promise that $`q`$ is a fraction matters.

Fix any positive integer $`D`$. Find the last allowed fraction $`L=l/u`$ that needs 16 and the first $`R=r/v`$ that needs 18. The two satisfy the familiar Farey neighbor identities

```math
\begin{aligned}ur-lv&=1,\quad u,v\le D < u+v,\\ R-L&=\frac{1}{uv}.\end{aligned}
```

To check there is no intervening fraction $`x/y`$, observe that $`xu-ly`$ and $`ry-xv`$ would be positive integers. Multiply the first by $`v`$ and the second by $`u`$ and add. The sum is $`y`$, so [the denominator would have to be at least](../ThreeBody/SpatialFareyGap.lean) $`u+v`$.

**The error must be strictly less than half the gap.** Below that limit, compare the reading with the midpoint of $`L`$ and $`R`$. At the limit, the midpoint itself is a valid reading for both ratios. [No decision rule can always succeed](../ThreeBody/SpatialFareyRadius.lean#L72), even if we let it use [all the coarser readings too](../ThreeBody/SpatialFareyReports.lean#L76). Both sets of measurements could report that same midpoint up to the precision allowed, then give the exact respective values forever.

In particular, a guarantee of absolute error at most $`2^{-n}`$ works for every input precisely when

```math
2^n>2uv,\qquad n_{\min}=\lfloor\log_2(2uv)\rfloor+1.
```

For $`D=100`$ the two closest ratios are $`4904/87`$ and $`1071/19`$. Half their gap is $`1/3306`$. Thus $`1/4096`$ is small enough and $`1/2048`$ is too large. The same argument gives the following [kernel-checked examples](../ThreeBody/SpatialFareyExamples.lean).

| Denominator at most | Binary places needed in the worst case |
| ---: | ---: |
| 100 | 12 |
| 1,000,000 | 38 |
| $`2^{53}`$ | 104 |
| $`2^{64}`$ | 125 |
| $`2^{128}`$ | [256](../ThreeBody/SpatialFareyLarge.lean#L23) |
| $`2^{256}`$ | [510](../ThreeBody/SpatialFareyLarge.lean#L35) |

These are places **after the binary point** under a bound on absolute error. A floating-point format with a given number of significant bits has a different error model.

## Large denominators

* If $`D=2^m`$, then $`2m+2`$ places always suffice since both denominators are at most $`D`$.
* For [arbitrarily large](../ThreeBody/SpatialFareyGrowth.lean#L61) $`m`$, even $`2m-2`$ places can fail. The proof finds arbitrarily large caps where the two denominators differ by [at most a factor of two](../ThreeBody/SpatialFareyBalance.lean#L49), then rounds the cap up to a power of two. It makes no assertion about how often those cases occur.
* Without any cap, [no fixed precision](../ThreeBody/SpatialFareyGrowth.lean#L35) covers every rational input. Each individual input still lies a positive distance from the threshold.

[The search](../ThreeBody/SpatialFareySolver.lean#L14) starts between 56 and 57. A single step could insert the fraction $`(l+r)/(u+v)`$, then use [the polynomial test](TwoSigns.md#the-test) to decide which side to keep. The program uses binary search to combine consecutive moves in one direction. Every unfinished round at least doubles the left denominator. Lean proves a bound of $`2(\lfloor\log_2 D\rfloor+1)^2`$ on the number of recorded search probes. This counts offsets tested during one search. It excludes the cost of arithmetic on large integers and the separate search for witnesses.

## Check the proofs

Save this as `Review.lean` after building the module above.

```lean
import ThreeBody.SpatialFareyWitness
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey

#print Possible
#print Solves
#check Box.Ready.sharp
#check sharp
#check measurement
#check work
#check scale
#print Budget
#check all_replies
#check undecided
#check refine_until
#print Match
#check all_orders
#check witnessed
#check exhaustive
#eval (solve 1000000).1.bits
#eval [16,18].map (witness 100 (56368/1000) (1/2000))
#print axioms sharp
#print axioms work
#print axioms scale
#print axioms all_replies
#print axioms refine_until
#print axioms all_orders
#print axioms witnessed
#print axioms binary256_cost
```

```sh
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialFareyWitness
python3 -B checks/research/impact_farey.py --run
```

The evaluations give 38 and two witnesses for the last row of the first table. The [Python check](../checks/README.md#checking-the-measurement-limit) uses a different search and the same polynomial. It also scans all allowed denominators directly for small examples.

[All declarations](AuditMassPrecision.md) · [Exact mass test](MassTest.md) · [Measurements](Measurements.md) · [Proof index](ProofIndex.md)
