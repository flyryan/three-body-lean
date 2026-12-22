# How many derivatives determine the three distances?

> **Experimental.** Ordinary comparisons only. The later [standalone package](../../../papers/prescribed/README.md) includes a separate proof of sharpness by complete motions. See the [comparison table](../README.md#other-comparisons).

Fix the three positive labelled masses and $`G>0`$. At an ordinary instant of a spatial Newtonian motion, suppose we know all three distances **and their first derivatives**. How far must we continue to differentiate?

| Initial configuration | Least order |
| --- | ---: |
| Collinear | 2 |
| Triangle, including isosceles, but not equilateral | 3 |
| Equilateral with at least two different distance rates | 4 |
| Equilateral with three equal distance rates | 5 |

The order includes everything from the values up to the indicated derivatives. At that order, matching data force the same three distance functions throughout the common collision-free interval containing the observation. The competitor may start in any frame. At one order less, **every** admissible choice of positions and rates has two solutions starting at those very positions with different distance histories. This is a worst case over velocities compatible with the given rates.

For example, put $`A,B,C`$ at the coordinate unit vectors in that order. Give a body at $`P`$ velocity $`(0,1,2)\times P`$. Reverse all three velocities in the second solution. The lengths agree through order four, yet the first solution's fifth derivative of $`AB`$ minus the second's is $`-27Gm_C/2`$.

## The one missing product

Write $`X=B-A`$, $`Y=C-B`$, $`Z=A-C`$, with dots denoting physical time derivatives. For each edge set

```math
S_X=X\cdot X,\quad H_X=X\cdot\dot X,\quad
K_X=\dot X\cdot\dot X,\quad F_X=S_X^{-3/2}.
```

At positive length, passing to squared lengths preserves the order of agreement. In particular $`H_X=|X|\,(d|X|/dt)`$. Set $`T=G(m_A+m_B+m_C)`$ and $`i=Gm_C`$. Subtract the acceleration of $`A`$ from that of $`B`$ to get

```math
\ddot X=aX+bY,\qquad
a=-TF_X+i(F_X-F_Z),\quad b=i(F_Y-F_Z).
```

The other two equations follow by cyclic permutation. The alternating product $`d=X\cdot\dot Y-\dot X\cdot Y`$ is unchanged by that permutation. Thus

```math
\begin{aligned}
\dot S_X &=2H_X,\\
\dot H_X &= K_X+aS_X+b(S_Z-S_X-S_Y)/2,\\
\dot K_X &=2aH_X+b(H_Z-H_X-H_Y-d).
\end{aligned}
```

The second derivatives determine all nine entries $`(S,H,K)`$. These give every inner product of $`X,Y,\dot X,\dot Y`$ except for the split of the sum $`X\cdot\dot Y+\dot X\cdot Y`$. Knowing $`d`$ fixes the split. Equal Gram matrices give a single orthogonal transformation, even in deficient rank. A translation and a common drift then identify the initial conditions, so uniqueness gives the same distances.

If $`Y=tX`$ at the initial instant, $`\dot X\cdot Y=tH_X`$ already fixes the split. The ratio $`t`$ follows from the three lengths by taking the product with $`X`$. This proves the collinear bound.

## When does the missing product appear?

Suppose the two solutions have equal initial rows $`(S_X,H_X,K_X)`$ edge by edge. Within the first triangle let $`j`$ be the first order at which the three squared lengths cease to agree with one another. For $`j=0,1,2`$ the solutions agree through order $`j+2`$, and subtraction gives

```math
\Delta S_X^{(j+3)}
=-2Gm_C\,(F_Y-F_Z)^{(j)}\Delta d
\quad\text{at time zero}.
```

Indeed the derivative of the squared length twice gives $`2K_X`$ plus a function of the squared lengths alone. Differentiate again and use the last equation above. Only $`-2bd`$ involves the missing product. Each derivative of $`b`$ below order $`j`$ vanishes, so induction gives the displayed difference. At least one cyclic coefficient is nonzero since $`s\mapsto s^{-3/2}`$ has nonzero derivative. In the example the three $`K`$ entries are $`9,9,6`$, $`\Delta d=-12`$ and $`(S_Y-S_Z)''=6`$. The formula with $`j=2`$ gives the claimed fifth derivative after dividing by twice the initial length.

If all three edges still agree through order two, all three initial rows coincide. For any scalars $`u,v`$ the vectors $`uX+v\dot X`$, $`uY+v\dot Y`$, $`uZ+v\dot Z`$ have equal lengths, determined by that common row. Apply the same coefficients to both solutions. This two-generator space of paired edge triples contains their initial positions and velocities. It is preserved by acceleration, since every edge now has acceleration $`-T F_X`$ times itself. Local uniqueness and connectedness keep the paired solutions in this space throughout the common ordinary interval. This proves the upper bounds even when $`d`$ remains hidden.

## Two realizations at prescribed rates

For a collinear start $`Y=tX`$, the necessary and sufficient restriction is

```math
tH_Z=(1+t)(tH_X+H_Y).
```

Here $`t\ne0,-1`$. The identity follows from $`Z=-X-Y`$. Take $`\dot X`$ and $`\dot Y`$ along the line with the prescribed products. Add any nonzero vector perpendicular to the line to $`\dot X`$, holding $`\dot Y`$ fixed. This keeps all three products but changes $`K_X`$, and hence $`S_X''`$.

Otherwise set $`N=X\times Y`$. Choose $`z`$ by $`z\cdot X=z\cdot Y=1`$ and $`z\cdot N=|N|^2`$. Then $`z\cdot Z=-2`$. For arbitrary $`H`$ put

```math
q=\frac{2H_X+2H_Y-H_Z}{|X-Y|^2},\qquad
l_X=H_X-qS_X,\qquad l_Y=H_Y-qS_Y,\qquad
l_Z=-l_X-l_Y.
```

Take either common sign in

```math
\dot X^\pm=qX+l_X z\pm z\times X
```

and use the same rule for $`Y,Z`$. The three velocities sum to zero, so they are relative velocities of actual bodies. Taking products with the edges gives precisely the prescribed values. The term with the sign is orthogonal to the other two, so the squared speeds agree. But $`d^+-d^-=-4|N|^2`$. If the three initial lengths and rates are equal, all $`l`$ vanish and $`K_X-K_Z=3`$ because the dot products of $`z`$ with the edges are $`1,1,-2`$. Hence $`j=2`$ in that case. Otherwise $`j`$ is zero or one as in the table. Local existence realizes both choices and the first differing derivative is exactly the one claimed.

## Formal statements

**Ordinary motions.** [FirstRates.lean](FirstRates.lean) is a standalone Mathlib proof. The [equations](FirstRates.lean#L159) hold on open intervals containing zero. [Observations](FirstRates.lean#L1058) are actual distance derivatives. The [measured products](FirstRates.lean#L1878) and [compatibility condition](FirstRates.lean#L1643) give precisely the [feasible inputs](FirstRates.lean#L1995). The [order function](FirstRates.lean#L1865) gives both the [sufficient test](FirstRates.lean#L1929) and the [least order](FirstRates.lean#L2004). [Local existence](FirstRates.lean#L168) supplies the [matching examples](FirstRates.lean#L1976).

The algebraic [comparison theorem](FirstRates.lean#L757) tracks the vanishing or nonvanishing of the derivative differences. The displayed numerical factor in the difference formula and its value in the coordinate example are pen-and-paper calculations. The [direct check](direct.py) uses only Python's standard library. It expands the three particle accelerations in rational arithmetic and tests the coefficient independently in 324 noncollinear examples. Another 108 cover the collinear case. Removing the normal component from the rotation axis in the noncollinear examples destroys the separation, as the mixed-product test predicts.

**Maximal motions.** [GivenRates.lean](GivenRates.lean) attaches the same construction to the [project](https://github.com/flyryan/three-body-lean/tree/33fb2df79e2735b10bd5cc2e5a9127f01dfde441). Both launches are ordinary. Here the [conclusion](GivenRates.lean#L437) is stronger. The entire maximal intervals coincide, with all three distances equal even at any intervening binary encounters. The [examples](GivenRates.lean#L486) are actual maximal flights by the project's existence theorem. They give the same [least order](GivenRates.lean#L514) at every feasible choice. Each derivative comparison takes place at time zero. The theorem imposes no prescribed integrals or velocities. The two solutions need not have the same angular momentum.

**Checks.** With the project's pinned Lean 4.36.0 environment and dependencies already available, compile one file at a time with `lean -j1 -DwarningAsError=true FirstRates.lean` or `lean -j1 -DwarningAsError=true GivenRates.lean`. The second requires the [project import](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialCongruenceDots.lean). The first has no project dependency. Run `python3 -B direct.py` separately for the rational tests.

The standalone scan covers 483 declarations, including 175 named proofs in 1,000 proof lines. The maximal version and scan cover the new material on top of the unchanged library. All scans reported only `propext`, `Classical.choice` and `Quot.sound`. They do not constitute independent kernel replay.
