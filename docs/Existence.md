# Can we aim for any first lineup?

[Project](../README.md) · [Why there is only one earlier shape history](FirstAlignment.md) · [Statement in Lean](../ThreeBody/Conjecture50.lean) · [Verify](Verification.md)

Mark three places on a ruler. You can choose the order of the labels. You can even put two marks at the same place. Leave at least two distinct places. Could three equal masses emerge from the same point, form a triangle and first line up at those marks?

**Yes, in the zero-energy Newtonian model after removing motion of the center of mass.** The shape history is unique once you choose a starting hemisphere and disregard the overall spatial orientation. The argument is about existence. It does not calculate the launch velocity numerically.

A tempting shortcut is to aim for a succession of thinner triangles and take the limit. Three things could go wrong. A pair might collide early, the duration might tend to zero, or every instant of the limiting path might already be a lineup. The proof has to rule out all three.

## 1. Start with a genuine triangle

Use the columns $`X=(x,y)`$ of the [normalized coordinate system](FirstAlignment.md#coordinates). The endpoint is a pair of independent vectors $`p,q`$. For now replace each factor $`1/r`$ in the potential by $`1/\sqrt{\delta+r^2}`$ with $`\delta>0`$. The force is smooth even when two positions agree. Parameterize the trip on $`0\le s\le1`$ and minimize over the physical duration $`T>0`$ as well as the path.

```math
\begin{gathered}
A_\delta(X,T)=\frac{K_x+K_y}{T}+T\int_0^1 V_\delta(X(s))\,ds,\\[5pt]
K_x=\frac12\int_0^1\lVert x'(s)\rVert^2\,ds.
\end{gathered}
```

Here is a detail that matters in the formal proof. The minimizing sequence has good control over positions. We do not have uniform convergence of its derivatives. [Kinetic](../ThreeBody/Kinetic.lean) therefore describes bounds on the kinetic cost by tests involving only positions. For each smooth test path $`u`$ with the same endpoints the constraints include

```math
\begin{gathered}
K_x\ \ge\ K_u-\int_0^1\langle u'',x-u\rangle\,ds+
\frac12\lVert x(t)-u(t)\rVert^2,\\[5pt]
0\le t\le1 .
\end{gathered}
```

This follows by completing a square and bounding the displacement of $`x-u`$ by its integrated kinetic energy. The constraints also include a bound on the displacement between any two times. They are closed under uniform convergence. They admit paths smooth on either side of one corner, a fact used below.

A bound on the cost bounds the time away from zero, bounds it from above and bounds the kinetic costs. [Compactness](../ThreeBody/CompactCurves.lean) and [attainment](../ThreeBody/Direct.lean) give a minimizer of this auxiliary problem. To identify it, construct test paths with the same endpoints and acceleration equal to the softened force evaluated along that minimizer, multiplied by $`T^2`$. Vary toward the tests. Combining the first variation with the displayed inequality forces both displacement terms to vanish. This recovers the equations without assuming regularity of the unknown path. Varying $`T`$ and using conservation of energy gives zero energy pointwise. See [Variation](../ThreeBody/Variation.lean).

An interior lineup would allow a reflection of the initial segment in the line at that time. The reflected candidate would have the same cost. The corner is admissible, so the same regularity argument would make it smooth too. Uniqueness for the smooth differential equation would then force the final triangle to lie on that line. This contradicts independence of $`p,q`$. [SoftArc](../ThreeBody/SoftArc.lean) checks this step for any ambient dimension admitting the pair.

## 2. Keep control as the artificial parameter disappears

In normalized time the equation is $`X''=-XL`$ with a positive semidefinite matrix $`L`$. It includes the factor $`T^2`$. Zero angular momentum and independence give a symmetric matrix $`R`$ satisfying $`X'=XR`$ and $`R'=-R^2-L`$. The same barrier as in the [comparison argument](FirstAlignment.md#why-the-clocks-must-agree) gives

```math
-\frac{\mathrm{Id}}{1-s}\preceq R(s)\preceq\frac{\mathrm{Id}}s.
```

Several different estimates follow.

* **Compactness.** Write $`I=\lVert X\rVert^2`$ and $`D=\langle X,X'\rangle`$. The softened equations give $`D'\ge T^2 V_\delta=\lVert X'\rVert^2/2`$. The endpoint bound $`0\le D(s)\le2I(1)`$ gives $`\lVert X(b)-X(a)\rVert^2\le4I(1)(b-a)`$ for $`a<b`$. An interior sample of $`L_{11}`$ also bounds the duration from above. See [TrackBounds](../ThreeBody/TrackBounds.lean) and [ArcLimit](../ThreeBody/ArcLimit.lean).
* **Positive duration.** For any $`\epsilon>0`$, split the pairs at softened distance $`\epsilon`$. With $`U`$ the sum of the potential coefficients, $`T^2V_\delta\le T^2U/\epsilon+\epsilon^2 L_{11}`$. Since $`R_{11}'\le-L_{11}`$, apply the chord estimate on any fixed interior interval. If $`T`$ tended to zero, taking the limit and then letting $`\epsilon`$ decrease to zero would force the path to be constant on every interior interval. Continuity contradicts the distinct endpoints. See [Duration](../ThreeBody/Duration.lean).
* **No interior collision.** On $`[a,a+\eta]`$ away from both ends there is a sample where $`\eta L_{11}`$ stays bounded by a constant depending only on $`a`$. If a separation were approaching zero at $`a`$, then throughout that interval its squared softened value would be at most $`C\eta`$ for sufficiently late paths. Its contribution to $`\eta L_{11}`$ would be at least a positive constant times $`1/\sqrt\eta`$. This fails for small $`\eta`$. See [Impact](../ThreeBody/Impact.lean).
* **Persistence of a plane.** For an orthogonal transformation $`B`$, set $`F=\lVert BX-X\rVert^2`$. Then $`F(s)/s^2`$ is nonincreasing and $`F(s)/(1-s)^2`$ is nondecreasing. Both inequalities pass to the limit. If $`B`$ fixes the columns at one interior point, it fixes both columns throughout. Hence independence anywhere in the interior, or at the final endpoint, implies independence throughout the interior. See [Spread](../ThreeBody/Spread.lean).

At every interior time we can now pass to the limit in the force. [VelocityLimit](../ThreeBody/VelocityLimit.lean) uses short secants and local acceleration bounds to prove convergence of the velocities. [NewtonLimit](../ThreeBody/NewtonLimit.lean) identifies the limiting derivatives. We obtain an exact zero-energy path to each genuine triangle. This construction needs no imported collision-avoidance theorem.

## 3. Move the target onto the line

Choose perpendicular unit vectors $`e,u`$. For an intended terminal pair $`(a e,b e)`$ with $`a^2+b^2>0`$, first aim at

```math
(a e-\epsilon b u,\ b e+\epsilon a u).
```

The Gram determinant is $`\epsilon^2(a^2+b^2)^2>0`$. Use exact Newtonian paths from step 2 and take another limit as $`\epsilon`$ tends to zero. The estimates still apply because the target size stays bounded away from zero. They ensure an exact open-interval motion with finite positive duration, including when the target is a binary collision.

One danger remains. The reflection estimate allows a path that is *always* on a line. But the limiting dilation tends to zero at ejection and is positive later. At $`b_0=1/40`$ of the trip, take an earlier time $`a_0`$ with $`10D(a_0)<D(b_0)`$. If the limiting shape were collinear at $`a_0`$, nearby paths would have $`\zeta(a_0)\le1/20`$ and $`10D(a_0)\le D(b_0)`$. The equal-mass [early-alignment obstruction](../ThreeBody/Horizon.lean) rules that out since $`33b_0\le1`$. Therefore the limit has independent columns at $`a_0`$ and hence everywhere in the open interval. Its first alignment is the chosen endpoint. See [Boundary](../ThreeBody/Boundary.lean).

## 4. From a ruler to the shape disk

Each boundary point has coordinates $`(a^2,ab)`$ with $`a^2+b^2=1`$. [Disk](../ThreeBody/Disk.lean) proves that representation and realizes each point. For an interior point other than the center, choose any triangle of that shape, construct a path to it, extend it a little past the target and apply the finite first-alignment theorem.

[History](../ThreeBody/History.lean) combines these constructions with uniqueness. [Conjecture50](../ThreeBody/Conjecture50.lean) assembles the five conclusions and supplies planar and spatial instances. The proof stops at the first alignment. Its coordinates, time convention and scope are described in the [first-alignment note](FirstAlignment.md).
