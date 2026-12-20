# Literature and scope

[Project](../README.md) · [Euler argument](Euler.md) · [Verification](Verification.md)

## Burrau’s Pythagorean triangle

Victor Szebehely and C. Frederick Peters, [*Complete Solution of a General Problem of Three Bodies*](https://adsabs.harvard.edu/pdf/1967AJ.....72..876S#page=1), *The Astronomical Journal* 72 (1967), [876](https://doi.org/10.1086/110355). They computed the escape of mass 3 and the permanent binary formed by masses 4 and 5 for the release from rest.

The [verification question](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof) specifies the same initial data. Two earlier sources matter when assessing what has already been proved or proposed.

* The [Oklo certificate table](https://github.com/oklo/pythagorean-burrau/blob/master/docs/SMALL_TRIPLE_CERTIFICATES.md#L28) includes the 3, 4, 5 triangle in rescaled units. Its [terminal lemma](https://github.com/oklo/pythagorean-burrau/blob/master/paper/sections/reductions.tex#L269-L284) explicitly allows a later collision within the binary. Ruling out a return to rest suffices for their nonperiodicity argument.
* Several [submissions to Left to Solve](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+in%3Atitle+pythagorean-three-body-problem-escape-proof) claim permanent escape with **no collision**. [PR 218149](https://github.com/lefttosolve2/open-math-agents/pull/218149) uses a bound on angular momentum at time 64. [PR 262021](https://github.com/lefttosolve2/open-math-agents/pull/262021) stops the integration around time 60.587. [PR 274744](https://github.com/lefttosolve2/open-math-agents/pull/274744) also treats changes of up to $`2^{-265}`$ in eight relative planar components, the closest pass and limiting speed. [PR 285602](https://github.com/lefttosolve2/open-math-agents/pull/285602) discusses the limiting ellipse and its phase for the exact release. These are claims in the submissions. I have not independently certified those calculations.

Here [Lean’s kernel verifies all 3,896 steps](Kernel.md) and their connection to an all-time Newtonian solution, including a spatial neighborhood of the launch and [two-sided bounds for tracing the final ellipse](Ellipse.md). The [wider external calculation](Early.md) treats 18 individual Cartesian components with errors up to $`2^{-55}`$. The perturbations in PR 274744 are expressed as relative planar coordinates. Any comparison must account for the coordinate convention and verification method. We make no claim of priority.

## Conditions for escape

The [September 2026 interim report, Lemma 6, page 12](https://oklo.org/wp-content/uploads/2026/09/pythagorean-burrau-interim-report.pdf#page=12) permits arbitrary masses. Its conclusion allows the remaining pair to collide. The [comparison in Lean](Escape.md#comparison-with-lemma-6) proves an extra sufficient condition for avoiding collision and computes the change in the allowance for energy transfer. [The 36–77–85 triangle](RightTriangle.md) already appears in [the September certificate table](https://github.com/oklo/pythagorean-burrau/blob/master/docs/SMALL_TRIPLE_CERTIFICATES.md#L24).

Junzo Yoshida’s [1972 paper](https://doi.org/10.1093/pasj/24.3.391) already describes an escape criterion applicable to the Pythagorean problem. J. S. Griffith, [*Conditions for Escape and Retention*, section 2](https://doi.org/10.1017/S007418090007056X), derives conditions on radial speed and distance from the barycenter, and discusses earlier work by Standish, Griffith and North, and Yoshida. Junzo Yoshida, [*Improved Criteria for Hyperbolic-Elliptic Motion in the General Three-Body Problem. II*](https://doi.org/10.1093/pasj/26.3.367), takes the system’s angular momentum into account. The angular quantity used [here](../ThreeBody/SpatialTidalTorque.lean) belongs to the inner pair and can change. C. Marchal, J. Yoshida and Yi-Sui Sun also give [an escape test at small distances](https://doi.org/10.1016/0094-5765(84)90082-1). The [six comparisons](Detection.md) also come with a converse for a specific outcome. Every sufficiently late observation must pass if the escaping body recedes at least linearly and the pair stays between two fixed positive distances. Which of the earlier tests imply the same guarantee remains a question for review.

Griffith’s [page 187](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/93F39098080CA018B48A176F29FE2667/S007418090007056Xa.pdf/div-class-title-conditions-for-escape-and-retention-div.pdf#page=3) gives a series bound for general mass ratios. Page 188 already studies the equal-mass force along the line of centers. Our [comparison in Lean](Work.md#comparison-with-griffith) gives a strict improvement to the series expression at a fixed length. The [optimal length](Work.md#choosing-the-length) minimizes the speed requirement within this specific family of tests.

There is earlier work on the speed needed for escape. See [Bozis (1981)](https://doi.org/10.1093/pasj/33.1.67) on the lightest mass and [Marchal, Yoshida and Sun (1984)](https://doi.org/10.1016/0094-5765(84)90082-1) on isolation and close approaches. [Orlov’s 1986 comparison](https://scixplorer.org/abs/1986VeLen.......82O/abstract?ads_compat=1&fromADS=true) covers several tests at negative energy. These pointers use the abstracts. A full comparison of the general-mass formulas and the treatment of equality remains open.

Stefan Ernst’s [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) and [single-date prediction](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/Survivor.lean#L53) use an ellipse measured at one state to estimate a later separation. The [comparison](../forecasts/Estimate.md#direct-test) explains which assumptions exclude the two right triangles, even with a change of units. [These forecasts](../forecasts/README.md) use a corrected energy and count every extremum on the specified intervals.

[Chazy’s 1922 paper, pp. 80–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=53) gives the disturbing potential and rates for the orbital elements. His derivation on page 80 takes the limiting eccentricity of the pair to be distinct from 0 and 1. The [energy calculation here](PairEnergy.md) works with displacement vectors and also allows a circular limiting orbit. The [phase proof](Kepler.md) uses two orthogonal four-dimensional vectors to avoid dividing by eccentricity. Compare [the separate Burrau submission](https://github.com/lefttosolve2/open-math-agents/pull/285602) on the limiting phase for one specified orbit.

[Chazy, 1922, pp. 85–86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=58) also studied vanishing limiting angular momentum. [Jacques Lévy’s 1943 thesis, chapter II](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=35) treats close approaches at positive total energy. See [the comparison](Radial.md#what-was-known) for the distinction between the instantaneous two-body ellipse and the actual three-body minima.

For [the example with no collisions at any time](NearMisses.md), compare Lévy’s [sections 15–18](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=36) on the existence of trajectories with zero limiting angular momentum. The questions for review are the negative-energy case, the exclusion of every finite collision and the two-sided bounds on the leading distance constant.

For [uniqueness and computation](Tuning.md), [Lévy, section 16](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=45) uses continuity and opposite signs. [Section 19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=50) discusses the geometry of the set of initial conditions. Here an [explicit two-sided bound](../ThreeBody/SpaceFlyoutLinkMonotone.lean#L55) makes the dependence strictly increasing on the chosen interval. A [separate estimate](../ThreeBody/SpaceFlyoutKickBounds.lean#L36) bounds the error in a launch calculated without integrating the orbit.

For the [sequence of collision velocities](Collisions.md), compare Lévy’s treatment of [multiple collisions in section 13](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=33), the [exception in section 15](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=37) and the [regions of opposite limiting rotation in section 19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=52). Here the claims to check include one collision launch per numbered pass, the limit of those velocities and [the bounds on the infimum of separation](Collisions.md#how-close-can-they-ever-get).

For the [arbitrary-mass families](Integrals.md), compare the spatial existence argument in [Lévy, section 18](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=49). Here the construction fixes the centered energy, a signed planar angular momentum or a positive spatial magnitude, a sufficiently small [initial pair separation](GapScale.md) and a lower bound on both exterior distances. Priority for these combined conclusions is open.

[Heggie and Rasio (1996)](https://arxiv.org/pdf/astro-ph/9506082#page=3) and [Hamers and Samsing (2019)](https://arxiv.org/pdf/1906.08666#page=2) provide context for the use of tidal forces and orbit averages in distant encounters. The [proof here](Torque.md) takes a limit in the exact equations along an escaping orbit and evaluates the minimum distances even when the limiting eccentricity is one.

[Chazy’s 1929 account](https://www.numdam.org/item/JMPA_1929_9_8__353_0.pdf#page=2) describes motion with one body escaping and limiting orbital elements for the bound pair. The [ellipse estimate](Ellipse.md) gives explicit bounds for the two directions of approximation on every late two-unit interval for the specified 3–4–5 launches.

For [escape with subsequent binary contacts](Ejection.md), compare [Hietarinta and Mikkola on one-dimensional motion](https://arxiv.org/pdf/chao-dyn/9304001#page=11). The exponent $`2/3`$ already occurs in [Marchal and Saari’s 1976 theorem](https://doi.org/10.1016/0022-0396(76)90101-7), [restated as theorem 1.3 here](https://link.springer.com/content/pdf/10.1007/s00222-024-01289-7.pdf#page=3). Our [interval bound](Ejection.md#a-check-using-positions-at-two-times) concerns a specified body at negative energy, includes binary collisions and gives an explicit coefficient and shift.

## Relative speeds and final motions

Chazy’s [1929 paper, pp. 353–356](https://www.numdam.org/item/JMPA_1929_9_8__353_0.pdf#page=2) discusses several types of final motion. [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/pdf/1910.05871#page=1) study expansions for hyperbolic motion. [The seven-way test](FinalMotion.md) uses a single scalar record. A useful comparison would identify earlier derivations of the mass tests and their scope at binary collisions.

[Chazy, 1922, p. 83](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=56) describes the growth of the three distances. [Alekseev, 1981, p. 183](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=3000&what=fullteng#page=3) explicitly takes the ratios of distances to time. The [two right triangles](Speeds.md#two-checked-examples) meet the classical hyperbolic–elliptic description.

For a different formulation see Theorem 1.1 of Guardia, Lamas and Seara, [arXiv version, p. 2](https://arxiv.org/pdf/2407.17343v1#page=2) and [author-hosted version, p. 3](https://web.mat.upc.edu/tere.m-seara/articles/GuardiaLSCMP2025legal.pdf#page=3). The [comparison](Speeds.md#comparison-with-the-literature) concerns the instantaneous speeds of the stated interbody vectors. The [article](https://doi.org/10.1007/s00220-025-05283-9) studies the planar circular restricted problem. Its main results are separate from the introductory classification.

Compare [Guardia, Kaloshin and Zhang, Theorem 1.1, preprint p. 1](https://arxiv.org/pdf/1805.00800#page=1). In addition to the index issue described in [the comparison](Speeds.md#comparison-with-the-literature), there is a difference between relative speed and the [rate of change of distance](Reversals.md). The two checked examples exclude limits of both measurements for the long sides.

For the classical circle traced by a Kepler velocity vector, see [Gibbons on Hamilton’s hodograph](https://arxiv.org/pdf/1509.01286#page=3). The [single-speed test](Speeds.md#the-velocity-calculation) expresses the geometry of that circle in terms of the asymptotic orbit.

## What an exact size record determines

[Gerbet and Röbenack, pp. 3–4](https://d-nb.info/1308694458/34#page=3) explain the ascending chain of polynomial ideals used to compare two output histories. The [finite comparison in Lean](FiniteRecord.md) also handles the change of time at binary collisions and determines the maximal interval. [Binyamini, Corollary 1](https://arxiv.org/pdf/1406.1858#page=4) supplies the multiplicity estimate for a [separate upper bound](FiniteRecord.md#an-explicit-upper-bound-outside-lean).

Two related inverse problems use different information. [Moeckel’s proof of Saari’s conjecture](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.631) characterizes motions with constant moment of inertia. [Hsiang and Straume](https://arxiv.org/abs/1803.06866) study how the geometry of a changing triangle shape and the shape potential can determine the timed planar motion. [The finite count here](FiniteOrbits.md) uses only local coefficients of the moment of inertia at a binary collision in space. The three masses, energy and angular momentum can all be unknown.

[Mitra and Cao](https://arxiv.org/abs/2612.01111) study four equal masses moving in a plane without collisions. Their question is whether constant moment of inertia forces rigid rotation. For arbitrary positive masses their [separate four-body project](https://saariproject.web.illinois.edu/#derivative-cutoff) describes a bound on how many vanishing derivatives would force constancy. Here the [sharp order of 20](Twenty.md) concerns a changing size graph at a binary collision of three bodies in space, with the masses and gravity known.

## Three separate distance histories

[Albouy, pp. 3–4](https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf#page=3) and [Moeckel, Section 2](https://www-users.cse.umn.edu/~rmoeckel/research/Saari3BP7.pdf#page=4) explain the classical reduction to ten scalar quantities. [The distance comparison](SideRecord.md) uses those equations to find the first derivative that separates two launches, including a case in which the first difference occurs at order five.

[Chenciner, Section 2.2](https://arxiv.org/pdf/1111.1334#page=7) describes the reduction by the Gram matrix of relative positions and velocities. The [two-motion bound](SameMotion.md#why-two-is-the-most-we-can-get) uses the special dimension and the rank of the coefficient of the fourth, antisymmetric block in the three-body case.

## Euler’s straight-line action problem

Rick Moeckel, Richard Montgomery and Héctor Sánchez Morgado, [*Free time minimizers for the planar three-body problem*](https://arxiv.org/abs/1705.00723). See [page 2](https://arxiv.org/pdf/1705.00723#page=2) for the question about Euler parabolic homotheties and [page 3](https://arxiv.org/pdf/1705.00723#page=3) for the spiraling condition. The authors' results on the spiraling side and the relation to second variation are important context. The aim here is to check the global comparison for finite segments against arbitrary admissible competitors, as well as the converse.

## The earlier threshold in the isosceles problem

Richard Moeckel, [*Minimal Geodesics of the Isosceles Three Body Problem*](https://doi.org/10.1007/s12346-020-00381-6). The open [NSF manuscript, Theorem 3 on PDF page 21](https://par.nsf.gov/servlets/purl/10142537#page=21), covers unit outer masses and middle mass at least $`55/4`$, **including equality**, at zero energy within the isosceles subsystem. See the [discussion on PDF page 24](https://par.nsf.gov/servlets/purl/10142537#page=24) about extending the comparison to the full planar problem and higher dimensions.

The numerical threshold itself was already known. There is also a short symmetry reduction for equal outer masses. In Jacobi coordinates let $`x`$ point along half the outer separation and $`y`$ from the outer midpoint to the middle body. Replace these vectors by perpendicular vectors of lengths $`|x|`$ and $`|y|`$ in fixed directions, choosing the first direction to preserve the Euler endpoints. Taking norms cannot increase kinetic energy. Convexity of $`s\mapsto 1/\sqrt s`$ applied to the two squared lengths $`|x\pm y|^2`$ shows that their combined potential cannot increase. This observation is background and is not a dependency of the Lean proof.

The proof here uses a single weighted radial function and treats arbitrary positive mass triples, unrestricted spatial paths, arbitrary competitor durations and every $`h\ge 0`$. A statement left open in an earlier article may have been proved elsewhere since. No priority claim is intended.

## Related work on shape curves

Wu-Yi Hsiang and Eldar Straume, [*Kinematic geometry of triangles and the study of the three-body problem*](https://arxiv.org/abs/math-ph/0608060). Their [Conjecture 50 on PDF page 71](https://arxiv.org/pdf/math-ph/0608060#page=71) concerns nonconstant equal-mass, zero-energy triple-collision shape curves, their first collinear shapes and their intersections. This is a different question from Euler minimality. The [first-alignment argument](FirstAlignment.md) and [construction of the paths](Existence.md) give a formal statement of the geometry on a single labeled hemisphere. The source uses arc length. The formal proof uses normalized physical time.

The same authors' [*Global geometry of 3-body motions with vanishing angular momentum, I*, Problems 7.7 and 7.8](https://arxiv.org/pdf/math-ph/0609076#page=57) ask related questions about shortest paths and the organization of first-alignment arcs for given masses. The [topological disk theorem](FirstAlignment.md#how-the-paths-fit-together) treats equal masses at zero energy. A proof for equal masses does not automatically transfer to every mass ratio.

## Almost isosceles motion

[Question 3 on page 17](https://arxiv.org/pdf/1412.2263#page=17) of Moeckel and Montgomery’s [2015 paper](https://doi.org/10.1088/0951-7715/28/6/1919) concerns equal masses, zero angular momentum and negative energy. Closeness is measured on the shape sphere over the entire motion. The [authors’ text](https://www-users.cse.umn.edu/~rmoeckel/research/allRealized9.pdf#page=17) imposes no boundedness condition. The [counterexamples in Lean](AlmostSymmetric.md) stay near one fixed circle and escape in both time directions. The [family theorem](../ThreeBody/EscapeFamily.lean#L37) also gives a common positive lower bound on all three distances. The [formal statement](../ThreeBody/EscapeExample.lean#L45) rules out a positive tolerance even if distance is measured to the union of all three circles. A version requiring bounded motion remains open here.

## Repeating orbits at zero angular momentum

[Question 1 in Section 3 of Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=16) asks whether their first theorem extends to zero angular momentum. [Draft BA](drafts/zero_momentum_words.md) addresses that question for equal and sufficiently similar masses. The [reader’s guide](PeriodicMotion.md) distinguishes the reduced loop class from the exact list of crossings and from a loop that closes in a fixed frame.

## Exact sequences of lineups

Richard Moeckel and Richard Montgomery, [*Realizing all reduced syzygy sequences in the planar three-body problem*](https://doi.org/10.1088/0951-7715/28/6/1919) (2015). Each symbol records which body is in the middle at a lineup. Deleting adjacent pairs of identical symbols gives a [reduced sequence](https://arxiv.org/pdf/1412.2263#page=3). Many physical sequences can have the same reduction.

[Question 4 on page 17](https://arxiv.org/pdf/1412.2263#page=17) asks whether the extra repetitions can be avoided. The [lineup drafts](LineupSequences.md) propose a construction at small **nonzero** angular momentum. The [two numerical examples](drafts/exact_words_check.md) make very close approaches to triple collision, leaving the second part of Question 4 about staying far from it unresolved. The zero-angular-momentum problem is also separate. Both proposed arguments need independent review.

## Triangle shape during collapse

Richard Montgomery’s [syzygy theorem](https://people.ucsc.edu/~rmont/papers/noSyzygies.pdf) uses normalized height. Moeckel, Montgomery and Venturelli compare two height conventions on [page 16](https://arxiv.org/pdf/1109.1089#page=16) and give a monotonicity result in [Proposition 8](https://arxiv.org/pdf/1109.1089#page=21) for the negative-energy problem. The [shape comparison](ShapeRate.md) uses squared area and side lengths, gives a necessary velocity inequality, and bounds the change between two instants before direct collapse at any energy.

The [turning test](Turning.md) also uses two relative vectors, as in [the pair-coordinate argument](https://arxiv.org/pdf/2611.41774#page=15) of Link, Osburg, Scholz and Quaschner. Their [Theorem 1.2](https://arxiv.org/pdf/2611.41774#page=3) concerns the order of side lengths for equal masses released from rest. The direct-collapse test uses the future limiting shape, allows arbitrary positive masses and restricts the signs of initial transverse velocities.

## A distinct initial condition

Starting from rest at an ordinary triangle is called a brake orbit. It has negative energy. See R. Moeckel, R. Montgomery and A. Venturelli, [*From Brake to Syzygy*](https://arxiv.org/abs/1109.1089), and the 2026 preprint by M. Link, L. Osburg, M. Scholz and M. Quaschner, [*Dropping Three Bodies*](https://arxiv.org/abs/2611.41774). See also Montgomery’s [2010 questions](https://mathoverflow.net/questions/13933/dropping-three-bodies). The [early ordering result](SideOrdering.md) treats strictly ordered lengths before alignment. The [middle-body classification](FirstMiddle.md) includes regular first contact. In Newtonian gravity it recovers the equal-mass case of [Theorem 1.2](https://arxiv.org/pdf/2611.41774#page=3) and rules out extending the universal ordering prediction to unequal masses, a case discussed in [Section 5.2](https://arxiv.org/pdf/2611.41774#page=20). The authors also treat other force laws.

For the [inverse question](BrakeMap.md), compare [Theorem 1](https://arxiv.org/pdf/1109.1089#page=1) and the [remark about the range](https://arxiv.org/pdf/1109.1089#page=2) in *From Brake to Syzygy*. The authors study continuity and attainment near two-body collision. They treat the equilateral release as an extension at a missing point. [The Lean definition](../ThreeBody/BrakeMap.lean#L43) includes that point and keeps absolute lengths. Its [injectivity theorem](../ThreeBody/BrakeMap.lean#L88) rules out two distinct starting triangles producing the same record at fixed energy.

[Theorem 3(ii)](https://arxiv.org/pdf/1109.1089#page=3) supplies minimizing paths near binary collisions. In particular, existence for every binary record follows from that work. The [torque argument](BinaryLineups.md#why-every-distance-works) uses the relative angular momentum of the colliding pair. The [inverse](../ThreeBody/BrakeOpen.lean#L63) treats all releases in the domain, with no minimizing hypothesis.

Their [Remark on the Range](https://arxiv.org/pdf/1109.1089#page=2) reports numerical evidence that even the closure of the image stays inside the Hill region. [The exclusion theorem](MissingLineups.md) gives a strict quantitative inequality at every limit with three distinct bodies. It keeps absolute scale and assumes only positive masses. The binary rays and total collision have to be treated separately since the Newtonian potential is singular there.

The same remark asks about continuous extension to the collinear zero-velocity curve. See the [authors’ manuscript, page 2](https://www-users.cse.umn.edu/~rmoeckel/research/BrakeSyzygy13.2.pdf#page=2). The [boundary theorem](LineupBoundary.md) gives an extension for all positive masses, with [convergence of the time and record](../ThreeBody/ClosedRelease.lean#L60) and a [continuous inverse](../ThreeBody/ClosedLineups.lean#L36). The target plane includes the triple-collision origin. The statement concerns limits from triangles. A flat release itself is already collinear at time zero. The [single-cutoff theorem](OneCutoff.md) shows that every ordinary lineup direction meets this boundary exactly once.

Richard Montgomery, [*Brake Orbits Fill the N-body Hill Region*](https://rcd.ics.org.ru/S1560354723520027/), Regular and Chaotic Dynamics 28 (2023), 374–394, studies existence of brake orbits beyond the three-body case. Compare the [snapshot theorem](Snapshots.md) for three Newtonian bodies. It restricts the observation to the part before first alignment, includes all solutions satisfying the motion hypotheses and fixes either the duration or the energy. Both alternatives give a unique history in fixed coordinates. These distinctions matter when comparing the statements with earlier existence and minimization theorems.

For invariance of domain, see Allen Hatcher, [*Algebraic Topology*, Theorem 2B.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=181). The formalization includes a [planar proof](../ThreeBody/PlaneOpen.lean#L49) for maps defined on the whole plane. This is a classical topological result.

[Conjecture 1](https://arxiv.org/pdf/1109.1089#page=3) concerns the sign of the derivative of the moment of inertia. [Link et al., Theorem 1.1](https://arxiv.org/pdf/2611.41774#page=3) give a proof for general attractive forces through a regular first syzygy. See [the Newtonian endpoint theorem](../ThreeBody/BrakeSize.lean#L25) for the one-sided derivative when the endpoint may be a collision.

[Theorem 1 of *From Brake to Syzygy*](https://arxiv.org/pdf/1109.1089#page=1) states continuity at the equilateral point for an open set of mass parameters. The authors [discuss removing the restriction](https://arxiv.org/pdf/1109.1089#page=3) via the sign of the inertia derivative. The [Lean proof of continuity](BrakeMap.md#small-changes-in-the-release) uses the decay of the area and a bound on the remaining displacement. It covers every positive triple.

## Upper bounds on the time to a lineup

Alexei Tsygvintsev, [*On some collinear configurations in the planar three-body problem*](https://arxiv.org/abs/2211.02512), [Theorem 2.1 and equations (2.5) and (2.6)](https://arxiv.org/pdf/2211.02512#page=4), gives a time bound from masses and energy when total angular momentum is zero and the energy is negative. The [formula comparison](LineupTime.md#comparison-with-the-literature) uses this version with the same normalization. The check concerns that estimate. It leaves priority open.

Tsygvintsev’s [*Velocity Syzygies and Bounding Syzygy Moments in the Planar Three-Body Problem*](https://arxiv.org/abs/2407.09800), [Theorem 2.2](https://arxiv.org/pdf/2407.09800#page=3), gives further estimates using bounds on the pair distances throughout the motion. The [initial angle estimate](../ThreeBody/FreeTimer.lean#L51) here uses only starting data.

The [moving-start argument](MovingLineup.md) uses the Riccati equation for the velocity matrix. Compare [Tsygvintsev’s planar matrix treatment](https://arxiv.org/pdf/2211.02512#page=4) and [Link, Osburg, Scholz and Quaschner, Section 3](https://arxiv.org/pdf/2611.41774#page=8). The [earlier syzygy theorem](https://people.ucsc.edu/~rmont/papers/noSyzygies.pdf) and [first-lineup results for starts at rest](https://arxiv.org/pdf/1109.1089#page=1) use their own conventions for collisions. Here the first collinear configuration includes a binary collision or a total collapse.

## Total collision and equilateral motion

[Richard Moeckel, *Topics in Celestial Mechanics*, Chapter 7, Proposition 7.5 and its proof](https://www-users.cse.umn.edu/~rmoeckel/notes/Math8520Notes.Latest.pdf#page=80) gives the classical angular momentum obstruction to total collision. The same chapter discusses motions that preserve shape. His [*Qualitative Features of the Three-Body Problem*](https://www.cimat.mx/~connor.jackman/cm/MoeckelQual3bdy.pdf#page=6) describes how the equilateral triangle minimizes the gravitational potential at fixed size, with the convention that the potential is positive.

The [starting-data proof](StartingData.md) uses those classical ideas. It derives its estimates in physical time and states exactly what has to extend continuously across an earlier two-body contact. Its inclusion here records the scope of the formal verification. No priority claim is made for these tests.

[Barutello, Canneori and Terracini, pp. 2–4](https://arxiv.org/pdf/2001.05368#page=3) study a local uniqueness question for collision paths that minimize Jacobi length. They take starting points close to collision and directions near a nondegenerate central configuration that minimizes the potential on the sphere. The [direct collapse problem here](DirectCollapse.md) asks which launches reach total collision before the bodies first line up.

## Continuing through two-body collisions

The [spatial theorem](Spatial.md) combines a system of equations for all three pairs with a comparison against every physical curve satisfying the stated contact rules. Several parts of this question have a long history.

* [Sundman’s memoir](https://projecteuclid.org/journals/acta-mathematica/volume-36/issue-none/M%C3%A9moire-sur-le-probl%C3%A8me-des-trois-corps/10.1007/BF02422379.pdf) treats collisions and the series solution for nonzero angular momentum.
* [The Kustaanheimo–Stiefel transformation](https://doi.org/10.1515/crll.1965.218.204) describes a spatial separation using four coordinates. The [quadratic map in Lean](../ThreeBody/SpaceData.lean#L17) fixes the sign and coordinate conventions used here.
* Douglas C. Heggie, [*A global regularisation of the gravitational N-body problem*](https://link.springer.com/article/10.1007/BF01227621), 1974. Heggie treated any binary pair in a single system, expressly excluding simultaneous collisions of multiple pairs. The ability to use a common system for the three pairs is classical.
* Rick Moeckel and Richard Montgomery [discuss Heggie’s approach](https://arxiv.org/pdf/1202.0972#page=31) in their planar treatment. They use all three relative vectors and also study the behavior at triple collision.

The [series proof](Series.md) uses a bounded polynomial system and an explicit width in a new time variable. The [finite error test](../ThreeBody/SpaceCertificate.lean#L50) brackets the requested physical time even at impact. To compare convergence bounds, account for both the width of the analytic domain and how much physical time corresponds to one unit of the new clock. See also [Majorant series for the N-body problem](https://arxiv.org/abs/2103.12839).

For comparison, [`Physical`](../ThreeBody/SpatialFlight.lean#L26) gives the exact conditions at a collision. [`Start.longest`](../ThreeBody/SpatialExtension.lean#L66) quantifies over other physical curves. The principal questions for review are which continuations this definition admits and how it relates to analytic regularization. No priority claim rests on the Lean check.

## Repeated collisions during escape

[The discussion of binary collisions in Féjoz’s survey, PDF p. 25](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz_2014_nbp.pdf#page=25) describes the classical change of time that makes a pair collision regular. [Moeckel, Theorem 1](https://www-users.cse.umn.edu/~rmoeckel/research/Saari3BP7.pdf#page=2) characterizes three-body motions with constant moment of inertia. [The inverse question here](OneGraph.md) compares two varying size records, with no masses supplied for the second solution. A useful comparison would be a reconstruction theorem for this same class of escaping systems.

[Chazy, 1922, pp. 85–86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=58) discusses small relative angular momentum and a fourth-power estimate for the instantaneous orbit. [Lévy, *Les approches dans le problème des trois corps*, 1943, §18, p. 44, footnote 1](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=49) asks in passing whether the listed symmetries exhaust the motions with infinitely many collisions in that setting. [Compare the hypotheses](LongRange.md#what-lévy-suggested) and [the theorem at launch](Recurrence.md#what-to-look-for).

## The cost of prediction

* Ilan Doron-Arad and Elchanan Mossel, [*The Three-Body Problem is Computationally Hard*](https://arxiv.org/abs/2612.22767), preprint. [Theorem 1](https://arxiv.org/pdf/2612.22767#page=4) concerns the complexity of approximating a pair distance from rational data. The [discussion](https://arxiv.org/pdf/2612.22767#page=7) describes the role of variable mass ratios.
* [Vasiliev and Pavlov](https://arxiv.org/abs/1704.08762) study prediction with access to digits of the starting data in the restricted Sitnikov problem. Compare the [different input models](Prediction.md#two-limits-on-prediction) and the [fixed-orbit draft](drafts/fixed_orbit.md).

## Background for the other investigations

* Mikel Antoñana, Philippe Chartier and Ander Murua, [*Majorant series for the N-body problem*](https://arxiv.org/abs/2103.12839). Bounds on convergence and numerical errors for equations with a changed clock.
* Alain Chenciner and Richard Montgomery, [*A remarkable periodic solution of the three-body problem in the case of equal masses*](https://arxiv.org/abs/math/0011268). The figure-eight orbit used in the [early numerical test](Timeline.md).

## What a useful correction looks like

An earlier theorem with the same class of competitors, a discrepancy between the physical formulation and the Lean definitions, or a concern about an endpoint hypothesis would be especially helpful. Please include a page or a Lean declaration name where possible. The source documents above are linked at their original locations.
