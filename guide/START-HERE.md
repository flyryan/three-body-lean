<a name="what-can-we-predict-about-three-bodies"></a>

# Newtonian motion, collision and reconstruction

The results concern Newtonian point masses with positive masses and gravitational constant. Energies and angular momenta are internal unless otherwise specified. At a binary collision, the continuation law forms part of the problem.

The 26 papers in this guide end with `FourMasses.pdf` (`3bc0efb7`). They exclude *Profiles*, *Finite Motions*, *Velocity Sites* and later extensions.

## Results and proofs

* [Two releases from rest](readers/ESCAPE.md). In the 3–4–5 and 36–77–85 right triangles, each mass is opposite the side of its own length and the gravitational constant is one. The lightest mass escapes. The other two stay bound. All future pair distances have positive lower bounds. [The late forecasts](readers/ESCAPE.md#stefan-ernsts-estimate) combine the finite trajectory proofs with an estimate based on Stefan Ernst’s work.
* [Moving planes](readers/PLANES.md) and [algebraic identities on ordinary arcs](readers/IDENTITIES.md) treat questions of Wintner and of Albouy, Cabral and Santos. The assumptions differ. In particular the polynomial results on an open interval require no escape hypothesis.
* [Verification](CHECKING.md) gives the Lean modules, separate builds and numerical inputs for each group of results.

<a name="how-much-can-one-observation-tell-us"></a>

## What the observations determine

**Inclination.** Suppose a noncollinear configuration occurs and the angular momentum is nonzero. Constant inclination to the invariable plane is possible only at 0° and 90°. The [right-angle case](readers/PLANES.md) forces a fixed symmetry of both positions and velocities exchanging two equal masses.

**Moment of inertia.** At a binary collision, expand the barycentric inertia in the signed cube root of elapsed time. With masses and gravity known, the [sharp uniform order for orbit reconstruction](readers/SIZE.md) is 20. With the energy known as well it is 16.

**Polynomial relations.** On the real, centred joint level of fixed energy and angular momentum, a Zariski-dense ordinary arc exists exactly when angular momentum is nonzero. At zero angular momentum there is instead a [fixed-plane statement](readers/IDENTITIES.md).

<a name="can-a-plane-turn-without-a-symmetry"></a>

## Four or more bodies

For [Wintner’s question](readers/PLANES.md#four-or-more-bodies), eventual coplanarity and distinct noncentral limiting velocities force a symmetry if no fixed plane contains all relative positions. [Four collinear limiting velocities](readers/SPACING.md) admit sharper tests on masses and spacings. The unrestricted question remains open here.

<a name="where-else-to-look"></a>

## Other results

[First syzygies and total collision](readers/FALLS.md) · [Encounters and recurrence](readers/PASSES.md) · [Prediction and computability](readers/LIMITS.md) · [Complete index](readers/INDEX.md)

Finite-time prediction inside the lifetime uses the [specified binary continuation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md#what-counts-as-continuing-the-motion). A general decision procedure for future total collision remains open here.

Most source links use [revision 2d497629](https://github.com/flyryan/three-body-lean/commit/2d497629f975f00c8a0c965fe636f298ef39c1bf). The [four-mass exclusion](readers/SPACING.md#exclusion-for-masses-1-2-3-and-4) and verification commands use [revision 3bc0efb7](https://github.com/flyryan/three-body-lean/commit/3bc0efb79d2d7df23feeadedf292c95b773aa80f). Ryan Duff directed the research. Codex developed proofs and drafts with AI-assisted checks. The formal statements were checked in Lean under their stated assumptions. [Some larger numerical ranges rely on external calculations](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#where-the-proofs-stop). The papers are research drafts awaiting human review.
