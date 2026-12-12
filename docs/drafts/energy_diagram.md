# Counting all launches over a bounded energy range

[Subject index](README.md#collapse-at-different-energies) · [Reader’s guide](../CollisionCounts.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [S · Isolating possible launches](launch_atlas.md)
* [BR · Finitely many velocities near zero energy](isolated_velocities.md)
* [CB · Which energies need separate treatment?](exceptional_energies.md)

</details>

Theorem CB concerns existence of a finite partition even at the high-energy end. Can the computer find a partition without a genericity hypothesis, including all degenerate launches? We give a construction on every specified **bounded** energy interval. It treats energy as one of three unknowns. Near a degenerate solution a tilted plane in those three coordinates can have much better intersection properties than the required constant-energy plane.

**Proposed theorem CC.** Give a noncollinear placement, three positive masses, $`G>0`$, center velocity and any positive rational upper energy $`H`$. Real inputs have the representation of Theorem S. The following algorithms terminate.

* With no equality tests, produce a finite collection of pairs of monic polynomials in two separate variables with computable analytic coefficients in one common real variable. Together with explicit tests on their roots these describe the entire set of velocities and energies $`0\le h\le H`$ giving a first triple collision. All three labels and all earlier isolated binary encounters are retained. The time and the trajectory up to total collision are computable from each valid point.
* Also without equality tests, return a **finite list of real numbers** containing all the energies in the interval at which a real launch is not isolated over the complex numbers. In particular every energy with a continuum of launches is on this list. The numbers are computable from the input, with possible repetitions and false candidates.
* Two successive finite batches of real zero tests for the **whole interval** suffice to partition it into finitely many points and open intervals and give the exact count and complete lists throughout. On the open intervals the answers are finitely many real analytic functions of energy, computable with their trajectories and times. At the point energies the algorithm gives isolated answers and any nonconstant arcs of answers, with computable parametrizations up to their endpoints. The partition can include unnecessary cuts.

This uses no bound on the number of simple or multiple solutions in advance. There is no claim that the sizes of the contour systems are practical. The result about energy intervals includes values where the count jumps. Evaluating a returned description at a real energy can require comparisons with its cuts.

## Complex slices at a fully degenerate launch

Use physical scale and two coordinates of horizontal tangential momentum $`p`$ at the fixed shape, in a fixed analytic basis, with the radial velocity specified by the energy and the inward sign. The bounds on $`d`$ keep this radial square root nonzero. On the compact search set in $`(h,p)`$ the two ordinary analytic equations of (S10) give a transverse definition of the ejection manifold **before** fixing the endpoint shape. Its zeros after fixing shape are the required answer. This means a local definition, with a strict exclusion available at every nonsolution. A fixed large rectangular box and a strict exclusion for insufficient squared radial speed can be used as in Theorem S.

At any real solution there is a plane through it on which the complex germ of the two equations has an isolated common zero. At $`h=0`$ use the constant-energy plane by Theorem BR. At $`h>0`$ the radius coordinates of Theorem CB and the present coordinates differ by an analytic local diffeomorphism when the endpoint shape is fixed. At fixed shape the real incidence has dimension at most one, by Theorem CB and the exclusion of a two-dimensional velocity fiber. We justify the stronger complex statement.

If at least one equation has nonzero differential, solve it for one variable. The remaining equation in two variables is not identically zero since that would give a real surface. The leading Taylor form of this equation in the two coordinates is nonzero along some real line. Impose one linear equation so that the plane cuts the first surface in that direction. The zero is then isolated over the complex numbers.

Suppose now that **both** differentials vanish. In the $`R,q,p`$ variables of Theorem CB, use $`q=B(R,p)`$ on the manifold. Both $`B_R`$ and $`D_pB`$ vanish at the solution. Indeed in coordinates $`(R,p,q)`$ the two equations have rank two, with differential only in the shape columns, since the transformation at fixed shape is nonsingular. Their quadratic parts at fixed shape agree with those of $`B-q_0`$ up to invertible linear combinations and coordinate change. By (CB7)'s first equation $`H_p=0`$, so $`p=0`$ at this point. In this paragraph $`H`$ in derivatives denotes the radial Hamiltonian of (CB7). Differentiation there gives for each constant vector $`\xi`$

```math
   D^2 B[(1,-H_q),(0,\xi)] = H_{pp}\xi .                     \tag{CC1}
```

Here $`D^2`$ acts in all three variables. The matrix on the right is positive definite. Hence the two leading quadratic forms are linearly independent, also in the original coordinates.

Choose a real vertical axis on which both quadratic forms are nonzero. Prepare the two equations in this last coordinate as monic quadratics with analytic coefficients in the other two coordinates, near the solution. Their resultant cannot be identically zero. Otherwise their difference, of degree at most one in the vertical coordinate, would give a real common root over a nonempty real open set arbitrarily close to the base point. In detail the difference cannot vanish identically because the leading quadratic forms would be proportional. Its linear coefficient cannot vanish identically either, since a nonzero constant difference precludes any common root. Where the coefficient is nonzero the common root is the real linear root. The roots tend to the base vertical coordinate by continuity, so this would give a two-dimensional real incidence. Thus the resultant is a nonzero analytic germ. Restrict the two base coordinates to a line on which its leading form is nonzero. This gives the asserted plane of complex isolation.

The use of analytic coordinates centered at a solution in this argument is only to prove existence. In either case nearby choices of the cutting direction work, and the successful contour tests below are strict.

## A list of possible exceptional energies before any equality decision

Use an invertible rational linear change from $`(h,p)`$ to $`(u,v,w)`$, with $`u`$ constant on the chosen cutting planes. At the base $`u=u_0`$, use the two eliminations of Theorem BR in $`(v,w)`$. Choose the slice directions and equation combinations so neither equation vanishes identically on either axis used in preparing the one-variable polynomials. This can be achieved by a generic choice, since neither equation need vanish identically on the slice. Use nested small contours about the base values. The preparation, nonzero boundary bounds and elimination persist for $`u`$ on an interval extending complex analytically a little farther. Thus on a small real box every solution lies among the **pairs**

```math
                         P(u,v)=0,\qquad Q(u,w)=0.              \tag{CC2}
```

Both polynomials are monic in the last variable. The construction retains all multiplicities. The root disks can be taken sufficiently small that **every** pair lies inside the common analytic region of the two original equations, including on a complex neighborhood of the closed $`u`$ interval. This follows by first isolating the base common zero in a small complex bidisk, choosing the individual preparation contours and then the projected resultant contours inside it. Shrink the parameter interval last. The two equations and real box inequalities are still tested on the resulting product of lists.

As in Theorem BR enumerate rational choices with certified strict tests. Near zero energy the defining chart is extended to both signs so that contour tests have open complex domains. A rational bounding box is available by the positive lower bounds on the given gaps and (CB1) in physical units. Velocity coordinates can be chosen independently of $`h`$ at the fixed placement. The compact assignment problem can for example be solved by a finite rational grid subdivision, each closed cell lying strictly inside a verified open exclusion or a box of the construction. The tilt may differ between boxes. Compactness and the local existence proof guarantee eventual success. This already gives the first output. Time and trajectory recovery use (S10).

On one such box form the monic polynomial

```math
            L(u,z)=\prod_{P(u,v)=Q(u,w)=0}
                             (z-h(u,v,w)),                     \tag{CC3}
```

where the product runs over the Cartesian product of root multisets. The inverse linear function $`h(u,v,w)`$ is known, so the coefficients are analytic symmetric expressions. If a specified real solution is nonisolated in its complex fixed-energy germ, take a converging sequence of distinct complex solutions therein. Infinitely many distinct values of $`u`$ must occur, by finiteness in (CC2). Thus $`L(u,h_*)`$ vanishes identically in $`u`$ by analytic uniqueness. In particular $`h_*`$ is a root at any **one rational** $`u`$ of this chart. Take the real parts of all complex roots at one such sample per chart. This finite list has the required property and can be computed without comparisons for equality. The use of the product costs at most $`\deg P\deg Q`$ candidates per chart.

## Reading all energy slices

Here are details of the two batches, including how to avoid separating nearby sheet labels by an equality decision at every energy. Use each box on its closed assigned cell, excluding earlier cells on any shared faces. This ownership condition uses just a Boolean combination of signs of finitely many affine functions of $`(u,v,w)`$. Include the energy endpoints and the box boundaries in these tests.

For $`P,Q,L`$ include the moment determinants (S11) for their distinct-root counts. For **each** of the following real analytic expressions $`f(u,v,w)`$ form the monic polynomial

```math
                        \prod_{v,w}(z-f(u,v,w))                \tag{CC4}
```

over the same pairs as (CC3). Include all its coefficients as functions of $`u`$.

* Use each of the two original equations and each of the affine tests.
* Use $`(\partial_u\partial_z^j L)(u,h(u,v,w))`$ for $`0\le j<\deg_z L`$, taking partial derivatives before evaluation.

For general analytic $`f`$ in (CC4), the power sum of exponent $`l`$ is computed by two contour integrals of $`f^l`$ against $`P_v/P`$ and $`Q_w/Q`$ with the factors $`1/(2\pi i)`$. The logarithmic derivatives count multiplicities. Strict complex extension and enclosing contours free of zeros give computable analytic bounds as in Theorem S. Newton identities give the coefficients. No ordered root choices are used here.

In the **first batch** test each of the indicated analytic scalar functions for identity on its whole $`u`$ interval. For every nonidentity find a surrounding contour and all enclosed zeros as in the proof following (S11). Include the clipped real parts, with repetitions, as cuts of the interval together with the ends. Between consecutive distinct cuts the distinct-root counts and multiplicities are constant and each real root is analytic in $`u`$. The number of pairs for which any one test expression is zero, counted with multiplicity, is constant by the order at zero in (CC4). In fact the zero status on **each** local branch is constant. At each point, the nonzero values stay nonzero in a neighborhood, so the constant total forces all the zero values there to stay zero. This argument includes complex pairs. For real branches the signs of the nonzero values are constant too.

The energy on any one real pair branch is a root of $`L`$ of some constant multiplicity $`m`$. On the open interval,

```math
         h'(u)=-\frac{(\partial_u\partial_z^{m-1}L)(u,h(u))}
                         {(\partial_z^m L)(u,h(u))}.           \tag{CC5}
```

The denominator never vanishes, and the numerator was included in (CC4). Therefore the energy is either constant or strictly monotone with nonvanishing derivative on this branch. No estimates on how close two critical energies can be are needed.

In the **second batch** classify the real roots and test all signs at every cut and every midpoint. This works with repetitions as after (S11), using sorted real parts of all complex roots as candidates. Include equality comparisons of the energies of **every pair of candidates at the cuts** across all boxes, and of these energies with the two prescribed endpoints. Include the distinct-root tests at the cuts and the samples, and all zero tests needed for (CC5) and for membership. The candidate sets are known before these questions. Extraneous real-part combinations lie within the coordinate disks by convexity and the use of real centers. If desired one can simply include all their energy values clipped to $`[0,H]`$ among the final cuts.

Use root continuity and separation to match the real branches up to both ends as in Theorem S. Every assigned monotone open branch covers the interval between its two terminal energy values once, and its inverse there is computable by strict bracketing and analytic by (CC5). At either terminal energy test the actual endpoint separately. A constant branch lies wholly over one of the cut energies and is parametrized directly by $`u`$. A repeated height of distinct branches is allowed. Cell ownership and the explicit cut tests prevent duplication at shared faces. At a cut energy strictly inside the range of another monotone branch also include its inverse value. These rules give the whole partition and all the asserted data. This proves Theorem CC. $`\square`$
