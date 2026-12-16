# When one body escapes and the other two stay apart

[Lean proofs](AuditDeparture.md) · [3–4–5 example](Burrau.md) · [36–77–85 example](RightTriangle.md) · [Comparison with Lemma 6](#comparison-with-lemma-6) · [Escape allowing binary collisions](Ejection.md) · [All energy signs](Bounded.md) · [Sharper radial bound](Work.md)

Suppose a third body is already moving away from a close pair. Three things could still go wrong. It could turn around. It could pull the pair apart. Or the two bodies left behind could collide.

**Two tests in Lean give sufficient conditions to rule out all three outcomes.** Each uses the positions and velocities at one instant. Both work for arbitrary positive masses and gravitational constant, including motions in three dimensions. If neither test passes at the chosen instant, the future is undecided by these tests.

[Can we keep checking until a test succeeds?](Detection.md) If the pair stays between fixed positive distances and the third body’s distance grows at least linearly, six fixed comparisons eventually pass. They use the second test below with parameters determined by the observation.

Call the escaping body A and the pair B and C. Use masses $`a,b,c`$ in that order. Measure $`x=q_C-q_B`$, $`r=\lVert x\rVert`$ and the distance $`\rho`$ from A to the center of mass of B and C. Write $`\kappa=G(b+c)`$ and $`\Gamma=G(a+b+c)`$. The two quantities below are measured per unit reduced mass of the pair.

```math
e=\frac{\lVert\dot x\rVert^2}{2}-\frac{\kappa}{r},\qquad
J=\lVert x\times\dot x\rVert.
```

The first measures how tightly the pair is bound. The second measures how much sideways motion it has. A purely head-on approach has $`J=0`$.

## The test using the pair's energy

Choose an upper radius $`L>0`$. Take $`w=1`$ for simplicity, or any $`w\ge\max(b,c)/(b+c)`$. If the pair stays within $`L`$, each member is within $`wL`$ of its center of mass. Put $`d=\rho-wL`$. Choose a speed $`v>0`$ and a reserve $`j>0`$.

[Check the following inequalities](../ThreeBody/SpatialTidalBounds.lean#L63) at the observation time. Dots denote derivatives in physical time.

```math
\begin{gathered}
d>0,\quad \dot\rho>0,\quad v^2\le\dot\rho^2-\frac{2\Gamma}{d},\\[5pt]
e+\frac{Ga\sqrt{\kappa L/2}}{v d^2}<-\frac{\kappa}{L},\\[5pt]
j+\frac{3GaL^2}{4v d^2}\le J.
\end{gathered}
```

[The conclusion](../ThreeBody/SpatialTidalEscape.lean) holds at every elapsed time $`\tau\ge0`$. All three bodies continue to follow Newton’s equations. In particular, the distances obey

```math
\begin{gathered}
\frac{j^2}{2\kappa}< r(\tau) < L,\qquad \dot\rho(\tau)>v,\\[5pt]
\rho(\tau)\ge\rho(0)+v\tau .
\end{gathered}
```

Both distances from A grow without bound. All three distances have a common positive lower bound $`\min(d(0),j^2/(2\kappa))`$. One can use the test [at launch](../ThreeBody/SpatialTidalEscape.lean#L90) or [after any verified interval](../ThreeBody/SpatialTidalEscape.lean#L60).

## Why the two allowances suffice

1. [Outward motion](../ThreeBody/SpatialTidalOutward.lean). While $`r\le L`$, the inward part of the outer acceleration is at most $`\Gamma/d^2`$. Thus $`\dot\rho^2-2\Gamma/d`$ cannot decrease while the third body moves outward. The positive speed bound keeps it moving outward.
2. [Energy transfer](../ThreeBody/SpatialTidalEnergy.lean). While $`e\le-\kappa/L`$, completing a square gives $`r^2\lVert\dot x\rVert^2\le 2\kappa r(1-r/L)\le\kappa L/2`$. The gravitational pulls on B and C differ by at most $`2Ga r/d^3`$. Multiply by their relative speed and integrate using $`d(\tau)\ge d(0)+v\tau`$. The result is the energy allowance in the test.
3. [Torque](../ThreeBody/SpatialTidalTorque.lean). Only the part of the force perpendicular to the line joining B and C can change their angular momentum. Its torque has magnitude at most $`3GaL^2/(2d^3)`$. [Integration](../ThreeBody/SpatialTidalTransfer.lean) bounds the change in the **whole vector**. The remaining magnitude is at least $`j`$. Negative pair energy gives $`j^2\le r^2\lVert\dot x\rVert^2<2\kappa r`$.
4. [Continuation](../ThreeBody/SpatialTidalContinue.lean). The estimates hold on any initial interval within the proposed bounds. At its endpoint the distance inequalities are still strict. This prevents a first exit. A finite end of the maximal motion would require total collapse, which the lower distance bound excludes.

## Comparison with Lemma 6

[Lemma 6, page 12 of the September report](https://oklo.org/wp-content/uploads/2026/09/pythagorean-burrau-interim-report.pdf#page=12) already treats arbitrary masses. Its conclusion permits an inner binary collision. That is enough for its purpose of ruling out a later return to rest. To compare the formulas, take $`G=1`$, $`L=(b+c)/\eta`$, $`w=1`$ and $`v=\sqrt{2\delta}`$ in the report’s notation.

* The initial gap and radial speed conditions agree. [The energy allowance here is half as large](../ThreeBody/SpatialTidalTerminal.lean#L53). The square completion above replaces $`\sqrt{2\kappa L}`$ by $`\sqrt{\kappa L/2}`$.
* **The additional requirement is enough angular momentum to survive the remaining torque.** If the report’s hypotheses hold and $`J>3GaL^2/(4vd^2)`$, [Lean proves collision-free escape](../ThreeBody/SpatialTidalTerminal.lean#L94). Use the difference as $`j`$.
* Neither set of hypotheses includes the other. The following two examples are checked in Lean. Failure of a test by itself says nothing about the actual fate of that orbit.

### Where the tests give different answers

Take unit masses, $`G=1`$, and place B and C at $`(-1/2,0,0)`$ and $`(1/2,0,0)`$. A moves at velocity $`(5,0,0)`$.

* **A starts at $`(3,0,0)`$.** B and C have velocities $`(0,0,-9/16)`$ and $`(0,0,9/16)`$. The pair has $`e=-175/128`$ and $`J=9/8`$. With $`L=2,w=1,v=4,j=3/8`$, [the pair stays between 9/256 and 2 apart](../ThreeBody/SpatialTidalWitness.lean#L42). A gets at least $`3+4\tau`$ away from their center. [No choice of radius or speed satisfies Lemma 6](../ThreeBody/SpatialTidalComparison.lean#L37). The proof uses two tangent lines to bound the old energy test over the entire possible range.
* **A starts at $`(10,0,0)`$.** B and C start at rest. [The report’s test succeeds](../ThreeBody/SpatialTidalComparison.lean#L67) with $`L=2`$ and even the conservative speed bound $`v=4`$. Zero angular momentum prevents the new test from certifying a positive reserve.

## A second test with no parameters to choose

The [total-energy test](../ThreeBody/SpaceFlyoutCriterion.lean) uses the center-of-mass energy $`E`$, the outer reduced mass $`\mu=a(b+c)/(a+b+c)`$ and the component $`J_z=x_1\dot x_2-x_2\dot x_1`$ in the supplied coordinates. Write $`C=\dot\rho^2-13\Gamma/(6\rho)`$. Check

```math
\begin{gathered}
4r<\rho,\quad \dot\rho>0,\quad C>0,\\[5pt]
4Gbc<\rho(\mu C/2-E),\quad (Ga)^2<144 C J_z^2 .
\end{gathered}
```

[Lean chooses the radius and proves escape](../ThreeBody/SpaceFlyoutClassical.lean#L25) with speed at least $`\sqrt C`$ and angular reserve $`|J_z|-Ga/(12\sqrt C)`$. The factor $`13/6`$ comes from bounding the [mass-weighted attraction](../ThreeBody/SpaceFlyoutMean.lean) on the third body. The first-order offsets of B and C cancel at their center of mass. This test needs the initial ratio $`\rho/r>4`$. The [first example above](../ThreeBody/SpatialTidalWitness.lean#L59) has ratio 3.

[Earlier escape criteria](References.md#conditions-for-escape) use related ideas. The comparison with Lemma 6 concerns the displayed sufficient conditions. It establishes no priority or general superiority over other escape criteria.
