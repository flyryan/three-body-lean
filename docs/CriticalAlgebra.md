# Why the first mass threshold has no formula in radicals

[The physical question](#the-physical-question) · [The proof](#how-the-proof-works) · [Other mass ratios](#other-mass-ratios) · [Check in Lean](#check-in-lean)

The first mass ratio that can make a collision harder to identify is about **11.70128794**. There is an exact way to specify it. Pick the unique zero of a particular polynomial between 0.94 and 0.9401, then divide 11 by that zero.

Could we write the ratio using fractions, arithmetic and roots? **No.** [Lean proves this](../ThreeBody/SpatialCriticalThreshold.lean#L58) even if we allow roots of any positive integer order, nested as deeply as we like in a finite formula, and allow complex numbers along the way. The same conclusion holds for the unique split of the two lighter masses at this threshold.

## The physical question

Two bodies collide while the third stays separate. We know the masses, gravity and collision time. We observe one quantity, the moment of inertia about the center of mass. It tells us how spread out the three bodies are. The [reconstruction theorem](Twenty.md) asks how much of this record identifies the motion, up to a fixed change of frame and exchanges of equal masses. We need no advance identification of the colliding pair.

Here an order counts powers of the cube root of time measured from the collision. Order 16 means the first **17 exact coefficients**, including the constant. We want a guarantee for every motion with the given masses. Some individual records need less.

Call the heaviest mass $`A`$ and the lighter masses $`B\le C`$. Write

```math
q=\frac{A}{B+C},\qquad x=\frac{B}{B+C}.
```

The [cutoff theorem](CriticalMass.md#the-cutoff) identifies a unique pair $`D,X`$. For $`q<D`$ every split needs at most order 16. At $`q=D`$, exactly one split, $`x=X`$, requires order 18. All other splits there need 16.

| Quantity | Approximation | Degree |
| --- | ---: | ---: |
| Heavy ratio $`D`$ | 11.7012879378312 | 401 |
| Smaller share $`X`$ | 0.48617872152587 | 802 |

Degree 401 means that the heavy ratio solves a polynomial equation of degree 401 and no equation of lower degree with rational coefficients, apart from the identity $`0=0`$. For comparison, $`\sqrt{2}`$ has degree two because it solves $`x^2-2=0`$ and is irrational. Degree 401 by itself would leave open the possibility of a formula in roots. A separate argument rules it out.

One practical consequence is that masses given as fractions can never land **exactly** on the first threshold. They can come close enough to require the longer record. [Six out of 500,000 splits](GridSearch.md) do so in one integer example. The proof concerns ideal, exact observations. It supplies no error guarantee for a noisy measurement.

## How the proof works

### Which root describes the collision?

Let $`P`$ be the [integer polynomial](../ThreeBody/SpaceRarityJoinP.lean) with 402 coefficients listed from constant to highest power. The useful variable is $`r=11/D`$. Lean [isolates a zero](../ThreeBody/SpaceRarityJoin401.lean#L38) in an interval of width $`10^{-150}`$ and proves [uniqueness on the wider interval](../ThreeBody/SpatialGaloisUnique.lean#L29) $`[0.94,0.9401]`$.

The crucial step is connecting this algebraic zero to the original optimization over masses. The certificate supplies four more integer polynomials $`S,U,V,W`$. At the isolated root, $`W(r)>0`$. The three quotients with this denominator give a proposed point satisfying [four equations](../ThreeBody/SpaceRarityJoinPartial.lean#L50) for the boundary and its tangent.

Lean [checks the integer identities](../ThreeBody/SpaceRarityJoinVerified.lean#L69) using divisibility and size bounds on resultants. A resultant is an integer here. If it is divisible by a number larger than its possible absolute value, it must be zero. Irreducibility of $`P`$ then transfers the identities to the root. Lean also [checks the ranges](../ThreeBody/SpaceRarityJoinLocation.lean#L41) that select the physical branch.

A stationary point could still be the wrong extremum. The [global comparison](../ThreeBody/SpaceRarityJoinBest.lean#L19) rules out a better point and identifies the [actual optimum](../ThreeBody/SpaceRarityJoinContact.lean#L40). In particular, [the cutoff itself satisfies the equation](../ThreeBody/SpaceRarityJoinContact.lean#L45) $`P(11/D)=0`$. This is the step to inspect first.

### Why arithmetic and roots fail

The proof uses two primes for different purposes.

* **1733 gives the degree.** Reducing the coefficients modulo 1733, the map $`z\mapsto z^{1733}`$ takes a root through a cycle of length 401. [Lean proves irreducibility](../ThreeBody/SpaceRarityJoin401.lean#L55) over the rationals. Since $`D=11/r`$ and $`r=11/D`$ generate the same field, both have degree 401.
* **71 gives a swap.** The reduction modulo 71 has distinct roots. After 393 iterations of $`z\mapsto z^{71}`$, [exactly two roots trade places](../ThreeBody/SpatialCriticalSwap.lean#L29) and the others stay fixed. [The lifting step](../ThreeBody/SpatialGaloisLiftSwap.lean#L18) gives the corresponding swap in the Galois group over the rationals.

The Galois group records which permutations of the roots preserve their algebraic relations over the rationals. Irreducibility in prime degree, together with this one swap, gives [all permutations of 401 roots](../ThreeBody/SpatialGaloisCandidate.lean#L15). This group is not solvable in the sense of group theory. [The radical obstruction](../ThreeBody/SpatialGaloisRadicals.lean#L28) follows by the Galois criterion for solvability by radicals.

### Why the lighter share has twice the degree

The [squared imbalance](../ThreeBody/SpaceRarityPairDegree.lean#L20) belongs to the field generated by $`r`$.

```math
(1-2X)^2 = \frac{1}{4V(r)/U(r)-3}.
```

Another real root of the same irreducible polynomial gives a [negative value](../ThreeBody/SpaceRarityPairOpposite.lean#L32) for the expression on the right. A square of an element of the smaller field would have to stay nonnegative under every real embedding. Thus adjoining the imbalance really does double the degree. The [field calculation](../ThreeBody/SpaceRarityPairDegree.lean#L35) also proves that the share alone recovers the smaller field. This gives [degree 802](../ThreeBody/SpaceRarityPairDegree.lean#L49) and rules out a radical formula for the share.

## Other mass ratios

Normalize the masses to $`(D,X,1-X)`$. Divide one rational linear combination of these numbers by another. The denominator coefficients must not all be zero. [Lean proves](../ThreeBody/SpaceRarityPairLinear.lean#L51) that this suffices to make the denominator nonzero at the critical masses.

| Coefficient triples | Degree of the result | Example |
| --- | ---: | --- |
| Proportional | 1 | $`2A/A`$ |
| Otherwise, both give equal weights to the two lighter masses | 401 | $`A/(A+B+C)`$ |
| All remaining cases | 802 | $`B/C`$ |

See the [classification](../ThreeBody/SpaceRarityPairReports.lean#L41), [all six ordered ratios of two individual masses](../ThreeBody/SpaceRarityPairAll.lean#L17) and [fractions of the total](../ThreeBody/SpaceRarityPairAll.lean#L35). The [only fields between the rationals and the field generated by the share](../ThreeBody/SpaceRarityPairFields.lean#L44) are the endpoints and the field generated by the heavy ratio. Consequently, [only the proportional case permits a formula by radicals](../ThreeBody/SpatialCriticalThreshold.lean#L41).

## Check in Lean

Use the [pinned toolchain](Verification.md). From the repository root, run

```sh
lake build ThreeBody.SpatialCriticalThreshold
lake env leanchecker --fresh ThreeBody.SpatialCriticalThreshold
```

For a shorter inspection after the build, save the following as `Review.lean` and run `lake env lean Review.lean`. The two variables in `Optimal q x` are the constants called $`D,X`$ above.

```lean
import ThreeBody.SpatialCriticalThreshold
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

#print Optimal
#check optimum
#check Optimal.unique
#check Critical.contact
#check Critical.irreducible
#check Mod71.unique_root
#check Mod71.group_401
#check Critical.split_degree
#check Critical.subfields
#check Critical.all_pairs
#check Critical.fractions
#check Critical.Mix.classification
#check Critical.Mix.radicals_iff_proportional
#check Critical.threshold
#check Critical.physical_threshold

#print axioms Mod71.group_401
#print axioms Critical.physical_threshold
#print axioms Critical.Mix.classification
#print axioms Critical.Mix.radicals_iff_proportional
```

[All 426 named steps](AuditCriticalAlgebra.md) are in the project audit. The polynomial coefficients and witnesses are supplied data. Their correctness for the theorem is checked in Lean. No computation in Python enters as an axiom.

## Independent arithmetic checks

From the repository root, use Python 3.12 and the [calculation environment](../checks/README.md). The first command needs only the standard library. It rebuilds seven Lean data files from the supplied lists and checks both Bézout witnesses. The second uses `python-flint`.

```sh
python3 -B checks/research/impact_tables.py
python3 -B checks/research/impact_401.py ThreeBody
```

The [second calculation](../checks/research/impact_401.py) starts from the squared speed equation and its tangent determinant. It verifies five identities using 15,000 negative integers and a bound proving that the corresponding resultants vanish. It also tries 17 altered inputs. The check shares the proposed polynomial data with Lean. The proof identifying the global optimum is in Lean.
