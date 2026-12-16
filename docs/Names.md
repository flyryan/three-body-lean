# Can a program always tell a collision from a near miss?

[Physical example](Axis.md) · [Undecidability theorem](../ThreeBody/SpatialNamesHalting.lean#L23) · [Distance bound obstruction](../ThreeBody/SpatialNamesReserve.lean#L66) · [Proof index](AuditAxis.md)

It depends on how you give the program the starting velocities. [The same difficulty persists](FixedData.md) if the energy and momenta are fixed and the estimates eventually become exact. A [related result for triple collapse](NearCollapse.md) concerns the end of the motion itself.

In the [three-body example](Axis.md), one speed controls whether the pair collides. A positive speed as tiny as $`2^{-10000}`$ still prevents every collision. A speed of exactly zero produces a collision before time 4. Either way the third body escapes and the pair stays bounded.

**If the speed is an explicit fraction, check its numerator.** That answers the question for the entire family.

**If the speed comes from a program that gives approximations to any requested precision, no algorithm can always answer correctly and halt.** This remains true even if the program always works, even if the speed is guaranteed to be a fraction with a power of two in the denominator, and even if the algorithm gets to inspect the program itself.

## Why a better approximation may never settle it

Consider any program $`c`$ run on input zero. For the moment imagine a light that turns on if that computation finishes.

* While the light is off, a request for precision $`n`$ returns midpoint zero with error at most $`2^{-n}`$.
* If the first successful bounded evaluation is at index $`k`$, the exact value is $`2^{-(k+1)}`$. All requests at precision $`k+1`$ or higher return that midpoint. Earlier intervals already contained it.
* If no evaluation ever succeeds, the value is zero.

Each request performs only finitely many bounded evaluations. Lean proves the [integer midpoint algorithm is primitive recursive](../ThreeBody/SpatialNamesCode.lean#L29) and [the intervals describe the claimed value](../ThreeBody/SpatialNamesValues.lean#L47). Nothing in the algorithm waits indefinitely for the light. The exact value is used as a mathematical specification.

[Use this value to set two opposite velocity components](../ThreeBody/SpatialNamesInput.lean#L32). All masses, positions and remaining velocity components stay fixed. The proof establishes existence of a [maximal three-body motion](../ThreeBody/SpatialNamesInput.lean#L50) for every such program.

| Physical question | Answer is yes exactly when | What a general algorithm can do on this family |
| --- | --- | --- |
| Does A escape linearly while BC stays bounded? | Always | [The bounded-pair search succeeds](../ThreeBody/SpatialNamesInput.lean#L54). |
| Does BC stay above some positive minimum distance at late times? | The program halts | [The annulus search succeeds](../ThreeBody/SpatialNamesAlternatives.lean#L53) precisely in this case. |
| Do B and C collide at some time strictly between 0 and 4? | The program never halts | [No algorithm can recognize every yes instance](../ThreeBody/SpatialNamesHalting.lean#L23) while never falsely reporting a collision. |

The last two conclusions follow from the halting problem. If there were a [total collision classifier](../ThreeBody/SpatialNamesHalting.lean#L37), its answer on these initial data would tell us whether an arbitrary program terminates. Even a method that only had to stop on actual collisions would recognize nontermination. The physical alternatives hold for [every solution with the given data](../ThreeBody/SpatialNamesAlternatives.lean#L61).

## How small a distance must the calculation resolve?

Suppose we ask for less. The algorithm must always return a natural number $`b`$. Whenever a positive late separation exists, it must guarantee that eventually the pair stays at least $`2^{-b}`$ apart. On colliding inputs, any answer is acceptable.

[Even that guarantee is impossible](../ThreeBody/SpatialNamesReserve.lean#L66). The repeated close passes would force $`2^{-b}<u`$ on every positive input. Running the bounded evaluation at index $`b`$ would then decide whether the original program ever finishes.

## Scope

This is a limitation of exact decisions from approximate input. The example uses the familiar [difficulty of testing a real number for equality to zero](https://link.springer.com/article/10.1007/s00224-016-9745-6). The source of the difficulty is visible in the one velocity coefficient. There is no claim that gravity simulates an arbitrary computer.

These results leave open a total decision procedure for **arbitrary explicitly supplied rational data**. They are compatible with accurate predictions to any specified tolerance. A bound on the exponent of a separation distance is also a different question from a bound on the running time of a particular integrator.

## Reproduction

```sh
lake build ThreeBody.SpatialNamesReserve
lake env leanchecker --fresh ThreeBody.SpatialNamesReserve
```

The formal reduction uses [Mathlib’s halting theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Halting.html) and the [project’s interval representation](../ThreeBody/SpatialDyadic.lean). See [all proof checks](Verification.md).
