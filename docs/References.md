# Literature and scope

[Project](../README.md) · [Euler argument](Euler.md) · [Verification](Verification.md)

## The question that motivated this proof

Rick Moeckel, Richard Montgomery and Héctor Sánchez Morgado, [*Free time minimizers for the planar three-body problem*](https://arxiv.org/abs/1705.00723). See [page 2](https://arxiv.org/pdf/1705.00723#page=2) for the question about Euler parabolic homotheties and [page 3](https://arxiv.org/pdf/1705.00723#page=3) for the spiraling condition. The authors' results on the spiraling side and the relation to second variation are important context. The aim here is to check the global comparison for finite segments against arbitrary admissible competitors, as well as the converse.

## The earlier threshold in the isosceles problem

Richard Moeckel, [*Minimal Geodesics of the Isosceles Three Body Problem*](https://doi.org/10.1007/s12346-020-00381-6). The open [NSF manuscript, Theorem 3 on PDF page 21](https://par.nsf.gov/servlets/purl/10142537#page=21), covers unit outer masses and middle mass at least $55/4$, **including equality**, at zero energy within the isosceles subsystem. See the [discussion on PDF page 24](https://par.nsf.gov/servlets/purl/10142537#page=24) about extending the comparison to the full planar problem and higher dimensions.

The numerical threshold itself was already known. There is also a short symmetry reduction for equal outer masses. In Jacobi coordinates let $x$ point along half the outer separation and $y$ from the outer midpoint to the middle body. Replace these vectors by perpendicular vectors of lengths $|x|$ and $|y|$ in fixed directions, choosing the first direction to preserve the Euler endpoints. Taking norms cannot increase kinetic energy. Convexity of $s\mapsto 1/\sqrt s$ applied to the two squared lengths $|x\pm y|^2$ shows that their combined potential cannot increase. This observation is background and is not a dependency of the Lean proof.

The proof here uses a single weighted radial function and treats arbitrary positive mass triples, unrestricted spatial paths, arbitrary competitor durations and every $h\ge 0$. A statement left open in an earlier article may have been proved elsewhere since. No priority claim is intended.

## Related work on shape curves

Wu-Yi Hsiang and Eldar Straume, [*Kinematic geometry of triangles and the study of the three-body problem*](https://arxiv.org/abs/math-ph/0608060). Their [Conjecture 50 on PDF page 71](https://arxiv.org/pdf/math-ph/0608060#page=71) concerns nonconstant equal-mass, zero-energy triple-collision shape curves, their first collinear shapes and their intersections. This is a different question from Euler minimality. The [first-alignment argument](FirstAlignment.md) addresses finiteness, uniqueness and nonintersection directly. The additional existence assertion for every equator point is separate.

## What a useful correction looks like

An earlier theorem with the same class of competitors, a discrepancy between the physical formulation and the Lean definitions, or a concern about an endpoint hypothesis would be especially helpful. Please include a page or a Lean declaration name where possible. The source documents above are linked at their original locations.
