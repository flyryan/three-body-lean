# Computing the coefficients in Lean

[Project](../README.md) · [The series](Series.md#3-compute-the-coefficients) · [Finding a time](Search.md) · [Proof index](ProofIndex.md#35-computing-the-coefficients) · [All audited steps](AuditArithmetic.md) · [Run the comparison](../checks/README.md#computing-coefficients-in-lean)

The series gives positions and a clock together. How do we get its numbers? Start with one row of 26 numbers. It records the relative motion, the time and a scale factor in coordinates that stay finite at a two-body collision. Each new row says how the state changes at the next power of the series variable.

**[Lean computes the rows](../ThreeBody/SpaceArithTable.lean#L21) and [proves what each entry represents](../ThreeBody/SpaceArithTable.lean#L58).** The program can use fractions for every operation when the starting row and parameters are rational. It can also use intervals if their arithmetic satisfies four conditions.

## What the program needs

The input contains the starting row and [eight scalar parameters](../ThreeBody/SpaceArithData.lean#L27). Those are the three reciprocal masses, three gravitational constants for pairs, the internal energy and the width used in the change of time.

The [exact version](../ThreeBody/SpaceArithRat.lean#L34) uses fractions throughout. Some physical inputs involve square roots when we transform them into the starting row. Even rational positions and velocities can lead to irrational entries.

The general proof uses a [relation between stored numbers and real numbers](../ThreeBody/SpaceArithData.lean#L21). A stored number could be a fraction equal to the real number, or an interval containing it. The program needs to preserve that relation when it reads a rational constant, adds, subtracts or multiplies. Every step of the proof respects the order of those operations. This matters because changing the order can change the error in a rounded calculation.

## From one row to the next

Take the rows through order $`n`$. Regard them as a polynomial in a variable $`u`$. Evaluate the [equations of motion](../ThreeBody/SpaceArithField.lean#L86) on this polynomial at the integers $`0,1,\ldots,10n`$. These are polynomial evaluations. The bodies need never visit those values of $`u`$.

1. [Evaluate the known rows](../ThreeBody/SpaceArithHorner.lean#L35) by working backward from the highest power.
2. [Combine the results](../ThreeBody/SpaceArithNodes.lean#L38) with rational weights to get the coefficient of $`u^n`$ in the equations of motion.
3. Include the correction from the change of time and [append one row](../ThreeBody/SpaceArithJets.lean#L34) using the [recurrence](Series.md#3-compute-the-coefficients).

The program [stores the rows together](../ThreeBody/SpaceArithTable.lean#L25). It can evaluate the [finite sum](../ThreeBody/SpaceArithTable.lean#L63) several times from the same table. If two ways of storing a number [agree on the four operations](../ThreeBody/SpaceArithMap.lean#L15), then changing the representation [commutes with computing the entries](../ThreeBody/SpaceArithTable.lean#L40). For example, we can work at one chosen precision throughout a calculation instead of keeping instructions for every possible precision.

The [integer interval version](Dyadic.md) implements the same recurrence by multiplying series directly. It can increase the precision until every entry meets a given error tolerance.

## An exact cross-check

The [four examples](../checks/series/cases.py) all have masses 1, 2 and 5. One starts with an unequal-sided triangle whose relative velocities leave its plane. The other three start **at** a two-body collision, once for each pair. Their coordinates were chosen to make the transformed starting data rational.

We gave [the Lean program](../RunSeries.lean#L191) just the parameters and the starting rows. A separate Python calculation [differentiated the Hamiltonian](../checks/series/equations.py#L167) and [multiplied power series directly](../checks/series/recurrence.py#L60). It recovered the same fractions.

| Quantity compared | Exact matches |
| --- | ---: |
| Rate of change at the four starts | 104 of 104 |
| Series entries for powers 0 through 8 | 936 of 936 |

The [comparison](../checks/series/rational.py) also detects a reversed sign, one changed input entry and omission of the correction in the third-order row, for each of the four starts. These twelve checks test the comparison itself.

The [position tests](Search.md#what-happened-in-the-tests) use longer tables and start before contact. The exact calculation here checks the coefficient generator. An accuracy guarantee about a physical flight also requires a proof that the inputs describe that flight and that the final time and position tests pass.
