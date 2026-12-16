# Extending the count to all nonnegative energies

[Subject index](README.md#collapse-at-different-energies) · [Reader’s guide](../CollisionCounts.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [R · Nearly straight triangles](near_euler.md)
* [S · Isolating possible launches](launch_atlas.md)
* [CB · Which energies need separate treatment?](exceptional_energies.md)
* [CC · Counting all launches over a bounded energy range](energy_diagram.md)

</details>

Fix a noncollinear physical triangle, positive masses and $`G`$, and the center velocity. The input model is that of Theorem S. One zero test decides whether a specified computable real is zero, relative to the input approximations. Each batch asks finitely many such questions simultaneously. Later batches may depend on the earlier answers.

**Proposed theorem CE.** With at most **eight** successive finite batches one can produce the whole energy diagram described in Theorem CC for $`0\le h<\infty`$. This includes an actual upper threshold beyond which the count is constant and finite, with the individual velocities and times given by computable real analytic functions on the open final interval. It includes exact tests and parametrizations for any exceptional point energies. All positions along each selected solution are computable up to total collision, with isolated binary continuation. No promise of regularity or of separation between different branches is required.

The number eight is an upper bound for the rounds, not a bound on the number of questions or a claim of optimality. This is an algorithm in a model allowing exact equality information. Its implementation by numerical sampling of very large energies alone would not certify the diagram. The construction below proves termination in that model. The long-interval analytic eliminations are not part of the numerical solver.

## A uniform starting section for the high end

Use the ejection scale $`h=1/2`$ of Theorem CB and put $`R=2h_{\rm given}r_0`$. We first produce a finite collection of analytic descriptions for all sufficiently large $`R`$, with computable complex neighborhoods. Use a coordinate rectangle containing the observed oriented shape $`q_0`$ in its interior and compactly inside a noncollinear hemisphere. The small and large choices of constants here can all use rational strict inequalities.

Choose $`B>V(q_0)`$ and a common large rational radius $`R_1`$. From the variation estimate at the end of Theorem CB, the shape change between $`R_1`$ and $`R\ge R_1`$ on any candidate for $`q_0`$ is at most $`\sqrt{2B/R_1}`$ in the unit configuration lift. This holds for a candidate with the limiting velocity shape $`q_0`$ as well. In fact at infinity (CB5) gives $`|p|=O(\log R)`$ for each such motion and (CB1) gives $`d\to V(q_0)`$. The shape coordinates are uniformly Lipschitz on a smaller patch, or use the quadratic shape sphere coordinates directly. Increase $`R_1`$ to put the shape at $`R_1`$ in the interior of the rectangle. Enclose the two tangential components there in another fixed rectangle, using $`|w|\le\sqrt{2V}`$ in (R3). Use a smooth analytic frame on the patch, obtained for example by orthonormalizing the coordinate vectors. Choose the rectangle with slack.

Throughout the four-dimensional box of shapes and velocities, the positive radial square root exists for $`R_1`$ large and the Cartesian velocity is $`Y+O(R_1^{-1/2})`$ by the energy identity. The outward hyperbolic test in Theorem CB therefore holds on the whole box. For an explicit search use a lower bound $`b`$ on every gap of the unit configuration and an upper bound $`C`$ for the norm of each gap map. If all gaps are at least $`b(R_1+s)/2`$, the force norm is bounded by $`L/(R_1+s)^2`$, with $`L=4 C\sum Gm_i m_j/b^2`$ summing over pairs. Check

```math
        C\big(\|\dot X-Y\|+L/R_1\big) < b/2 .
```

This closes the estimate for every future elapsed time $`s`$ by integration, with positive slack.

In the inward direction from this box use (S10) and strict exclusions. Permit the two shape coordinates to vary. On the zero set the two defining equations have independent differentials in these four variables. Indeed on the full zero-spin energy shell the equations are transverse by the direct section graph. Taking a fixed radius removes the flow direction in their kernel, and quotienting removes the rotation direction there. Thus using the analytic implicit function theorem each matched patch has two free real coordinates. All conditions here are strict tests on small boxes. In particular for the implicit theorem enumerate rational linear coordinates and contraction boxes with strict containment of the image, bounding the complex derivative of the iteration below one. The section and ejection time are then computable analytic functions of the free coordinates. Compactness gives a finite covering of the original four-dimensional box by exclusions or the interiors of such local descriptions. Assign states to the first closed covering cell containing them, using a grid subordinate to the verified open sets. The assignment uses only finitely many sign tests of analytic functions.

For the outward chart, the power series solution of (CB4) has effective bounds. One may take a small complex ball about the candidate $`A`$ on which all squared gaps have positive real part, and bound the potential derivatives by direct arithmetic. The integral of
$`(v-1)(1+\log v)/v^3`$ on $`[1,\infty)`$ is $`5/4`$. The contraction and domain tests in (CB4) are therefore strict computable inequalities on smaller polydisks. The integral is computable, for instance by compact quadrature with this integrable tail. To obtain the inverse, propagate an ordinary sample forward to a large finite time, enumerating times, parameter boxes and inverse tests together. Here one may set the time at $`R_1`$ to a fixed positive number instead of using time from collision, translating the constant parameter $`C`$ of (CB4). Search for a contracting analytic inverse with image strictly inside a small box. Existence follows from the nonsingular large-time differential in Theorem CB. The identity with the physical solution follows by ordinary uniqueness at the finite matching time. Shrink the free coordinate boxes if necessary. Another strict analytic inverse gives the ratio $`t/R`$ used after (CB4). Finitely many such boxes cover the compact set, using the same ownership convention.

We now have a finite collection of compact two-dimensional rectangles of labels. On slightly larger complex neighborhoods we have the observed shape at radius $`R`$ as an analytic function of these two labels and of

```math
                         U=1/R,\qquad V_1=(\log R)/R .          \tag{CE1}
```

Here $`V_1`$ is a small argument, distinct from the potential $`V`$. The equality of shape with $`q_0`$ is given by the vanishing of a single nonnegative analytic function $`f`$, the sum of the squared differences of the three real sphere coordinates. Use the analytic square, without conjugation, for complex arguments. On the real boxes solutions give the required motion after alignment, time reversal and the inverse scaling. No binary is present between the large sections.

## The limiting incidence has empty interior

On each label box the function $`f`$ at $`(U,V_1)=(0,0)`$ does not vanish identically on any open label patch. Indeed the set of ejections at $`R_1`$ having the specified shape at infinity is compact. All are in the interior of the four-dimensional box by the variation estimate above, and the property is closed there by properness of the ejection surface and analyticity of the outgoing map. If there were an open piece in this set, the union of all such pieces would also be closed in it by analytic uniqueness on connected local charts. This would give a nonempty compact open part of the ejection surface. The common early labels of Theorem CB map it by local diffeomorphisms into two copies of the plane, impossible for a nonempty compact open image. The same proof applies at the equilateral shape.

Take a generic real vertical direction in the label plane near each limiting zero so that the restriction is not identically zero on that line. The leading nonzero Taylor form ensures such choices. Near a strict nonzero value discard a neighborhood. Otherwise prepare in the vertical variable $`y`$ by a contour free of zeros, as in (S11)'s construction. With $`x`$ the other coordinate we obtain on compact boxes monic polynomials

```math
                            P(x,U,V_1,y).                       \tag{CE2}
```

Their coefficients are computable analytic functions of the first three arguments. Require the vertical disks to lie in the domain of all sign tests. Keep track of the assigned real subboxes and the original cell faces, adding the associated inequalities to the list. Compact subcovers, rational coordinate choices and sufficiently small parameter neighborhoods are found by enumeration with no equality tests. This uses empty interior only to prove termination. There is no need to have already decided which limiting real zeros exist.

For each such box take as horizontal functions $`D(x,U,V_1)`$ the distinct-root determinants (S11) of $`P`$ and all coefficients of the value polynomials

```math
                        \prod_{P(y)=0}(z-g(x,U,V_1,y))
```

for the analytic sign tests $`g`$. Include the shape equation or use the fact that real roots in the chosen disk are its actual zeros. The value polynomials are computed by the one-variable contour version of (CC4). We require a decomposition that keeps the signs of every $`D`$ fixed on each horizontal piece, including its cuts.

## Removing a vanishing factor effectively

Write $`t=1/\log R`$ and $`z=(\log R)/R`$. Then $`U=tz`$, $`V_1=z`$ and

```math
                             z=e^{-1/t}/t,\qquad t>0 .
```

The function $`D(x,tz,z)`$ is analytic near the compact $`x`$ interval and $`(t,z)=(0,0)`$. We describe a three-batch operation on finitely many such functions. It works also when $`x`$ is absent.

1. Test identity of each entire analytic function on the box. This is one zero question per function, since a nonzero value at a rational point can be searched for. An identically zero function is set aside.
2. For each remaining function find an upper bound on the first power $`m`$ of $`z`$ with a coefficient not identically zero in $`x,t`$. Dovetail tests for nonzero rational samples of all the coefficients until one succeeds. Test identity of all the coefficients up to the bound in the next batch and select $`m`$.
3. Within that coefficient use the same procedure for the first power $`n`$ of $`t`$ with coefficient not identically zero in $`x`$. This takes one further batch.

Choose a common integer $`N`$ strictly larger than every $`n`$. Substitute $`z=t^N b`$ and factor each nonidentity as

```math
        D(x,tz,z)=z^m t^n\,\widetilde D(x,t,b),
                \qquad \widetilde D(x,0,0)\not\equiv0 .         \tag{CE3}
```

Indeed after removing $`z^m`$, its constant coefficient in $`z`$ is divisible by $`t^n`$ and the other terms acquire at least $`t^N`$. All divisions have computable analytic bounds on smaller boxes by Taylor expansion with Cauchy estimates. The factors are positive on the actual curve. The new argument $`b=e^{-1/t}/t^{N+1}`$ still tends to zero faster than any power of $`t`$.

For the first application of (CE3), prepare in $`x`$ on subintervals about the entire required compact interval. At $`t=b=0`$ every surviving function has isolated zeros with finite orders. Around each real point choose a small common complex disk with real center whose boundary avoids all zeros of the surviving functions. Its interior covers a smaller closed real interval. Strict tests extend these choices to a complex neighborhood of $`t=b=0`$. Use finitely many closed subintervals with disjoint interiors, each with its own disk and contours. On each take as $`Q(x)`$ the product of the monic polynomials of all zeros in the disk for all surviving functions and the two linear factors of the subinterval ends. Zeros outside the assigned real subinterval do not invalidate the construction. If no horizontal functions survive, just use the two endpoint factors.

Apply the three-batch operation **a second time**, now to the determinants (S11) of the products $`Q`$, as functions of $`t,b`$ alone. In (CE3) the letter $`b`$ now plays the role of $`z`$. After division every nonidentity has a nonzero constant at the origin. Obtain a small positive rational terminal bound on $`t`$ on which each such sign is fixed, using the complex bounds and the rapid decrease of the new second argument. For a power $`t^{-l}e^{-1/t}`$ one can use monotonicity on $`0<t<1/(l+1)`$ and a strict upper test at the right end. Apply the same domain check at every earlier substitution. Thus all large-radius assertions hold beyond an effective threshold after six batches.

## Reading the final interval

The number of distinct complex roots of each $`Q`$ is fixed and known by (S11). No two distinct branches can merge anywhere on the terminal interval, since all nearby roots at a given parameter stay near their respective distinct roots with their multiplicities. Thus each real root depends analytically on $`t>0`$, by a local contour and division by its multiplicity. The number of real roots is constant by conjugation. The roots are computable by the separated disk search of Theorem S with the known distinct count. In particular the endpoint factors give identifiable cuts. To identify them, approximate every distinct root in disjoint disks and locate the known endpoints inside their disks.

Cut each horizontal interval at these real roots. Keep both the graphs of the cuts and the open bands between them. The signs of the horizontal functions $`D`$ are constant on each piece. On a band their zeros have all been excluded, and on a cut each nonidentity either vanishes throughout or never does, since its roots were included as factors in $`Q`$ and each factor retains its local multiplicity at every root. For the latter assertion use small disjoint circles and the argument principle on each factor. As $`t`$ varies, bands and cuts are connected.

In the seventh batch take one rational $`t`$ inside the terminal interval, and test the horizontal functions on each cut and on one interior point of each band, such as its midpoint. This gives all distinct counts needed for the vertical polynomial $`P`$ on the pieces. There again the sorted real roots are computable analytic branches and all sign tests on each have constant status by the argument of (CC4). In the eighth batch evaluate these signs at the sample points on each vertical branch. Use the assigned box conditions, including a unique choice of either side for any shared subdivision endpoint.

Every accepted vertical branch over an open horizontal band would produce infinitely many distinct ejections at **each** energy of an open final interval. Distinct labels on one patch represent different ejection states and therefore different velocities at the target, by uniqueness and strict increase of radius. This possibility is excluded by Theorem CB. Only accepted vertical branches on the graphs of cuts remain. The ownership convention counts each actual ejection once. Each is given by analytic functions for $`t>0`$ with the selection rules just described. Compute the actual ejection velocity and duration by the two regular sections and the analytic chart at infinity, then restore the specified scale. Computability of the full trajectory uses the direct initial portion from total collision and regular continuation between ordinary points, as in Theorem S.

Finally choose a positive rational physical energy threshold strictly inside this high range, using the known $`r_0`$. Start the two-batch computation of Theorem CC on the closed complementary interval at the time of the seventh batch and finish it with the eighth. This proves Theorem CE. $`\square`$

The procedure also explains why looking at the limiting velocities alone can lose information. A multiple root at infinity need not have the multiplicity or even the number of real branches displayed at large finite radius. The second small argument in (CE1) and the exact removal of vanishing coefficients keep those possibilities separate.
