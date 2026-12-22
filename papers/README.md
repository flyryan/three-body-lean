# Papers and proofs

[Project](../README.md) · [Guide for mathematicians](../guide/START-HERE.md) · [Main proof index](../docs/ProofIndex.md) · [Experimental catalogue](../experiments/README.md)

The 32 papers below are research drafts awaiting human review. The guide covers the 26 earlier papers through *Four Masses*. The later six are the three papers here and the last three in the turning-plane list.

## Reproduce the results

Each new paper has a separate Lean 4.36.0 proof package. Work in its own directory with its pinned dependencies. The main library build does not include these files. Independent builds, axiom scans and fresh kernel replays cover the stated formal results. See the individual records for hypotheses, counts and verification boundaries.

### When can the plane turn in a four-body escape?

[Paper](turning/Turning.pdf) · [TeX](turning/Turning.tex) · [Proofs and commands](turning/README.md) · [Verification](turning/checks/Verification.md) · [Download ZIP](downloads/Turning.zip)

The threshold is sharp for excluding central velocity diagrams. The count of 672 is an upper bound. The [longer arguments](../albouy/Wintner/README.md) are available separately.

### Polynomial identities and velocity choices on a three-body escape

[Paper](escape/Escape.pdf) · [TeX](escape/Escape.tex) · [Style](escape/style.tex) · [Statements](escape/Statements.md) · [Browse 4,446 modules](escape-modules/README.md) · [Commands](escape/README.md) · [Verification](escape/Verification.md) · [Download tar.gz](downloads/escape-715.tar.gz)

The conclusions concern polynomial identities on a centered escape. They do not imply ordinary topological density. The paper ends at checkpoint 715. The proof package preserves the full checked input through 720.

### Three distances at prescribed rates

[Paper](prescribed/Prescribed.pdf) · [TeX](prescribed/Prescribed.tex) · [Argument](prescribed/README.md) · [Lean source](prescribed/Separated.lean) · [Verification and commands](prescribed/Verification.md) · [Download ZIP](downloads/Prescribed.zip)

The examples work at every feasible choice of positions and rates. Seven conditional statements elsewhere in the source assume a final-motion classification. The paper does not use them.

The ZIP preserves the checked package. The web copy uses GitHub-compatible notation for one inequality in the README, with its checksum updated. The PDF, TeX and Lean files are identical in both copies.

The three [archive checksums](downloads/SHA256SUMS) can be checked in `papers/downloads` with `shasum -a 256 -c SHA256SUMS`. Each unpacked package includes its own inventory. On a GitHub file page use **Download raw file** to save a copy.

## Three-body polynomial identities

* [Which conditions stay true as three bodies move?](../albouy/problem3/papers/Fifth.pdf)
* [A gap in the possible dimensions of invariant three-body families](../albouy/problem3/papers/Gap.pdf)
* [One condition before fixing the conserved quantities](../albouy/problem3/papers/Centered.pdf)
* [Which polynomial identities can one three-body orbit detect?](../albouy/problem3/ordinary/paper/Ordinary.pdf)
* [Does the observation time add a polynomial identity?](../albouy/problem3/time/ObservationTime.pdf)
* [Which polynomial equations can several observations of one orbit detect?](../albouy/problem3/dates/SeveralDates.pdf)
* [Which equations hold when three bodies stay on a line?](../albouy/problem3/line/paper/Collinear.pdf)

## Turning planes

* [Must a turning plane have a symmetry?](../papers/reading/Wintner.pdf)
* [Can four prescribed velocities give a turning plane?](../albouy/Wintner/diagram/VelocityDiagram.pdf)
* [What if two of four bodies have the same limiting velocity?](../albouy/Wintner/paired/TurningPair.pdf)
* [Which velocity triangles allow a turning plane?](../albouy/Wintner/paired/triangles/LimitingTriangle.pdf)
* [How fast can the plane turn?](../albouy/Wintner/paired/rotor/TurningRate.pdf)
* [When the escape velocities lie on a line](../albouy/Wintner/shear/LineAtInfinity.pdf)
* [Four equally spaced escape velocities](../albouy/Wintner/steps/EqualSteps.pdf)
* [Four escape velocities on a line](../albouy/Wintner/uneven/VelocityLine.pdf)
* [One equation for four masses](../albouy/Wintner/uneven/masses/MassGrid.pdf)
* [Four masses and three gaps](../albouy/Wintner/uneven/masses/spacing/Spacings.pdf)
* [Can masses 1, 2, 3 and 4 keep turning?](../albouy/Wintner/uneven/masses/spacing/box/FourMasses.pdf)
* [How many motions can turn?](../albouy/Wintner/uneven/masses/spacing/profiles/Profiles.pdf)
* [Which masses allow infinitely many turning motions?](../albouy/Wintner/uneven/masses/spacing/profiles/finite/FiniteMotions.pdf)
* [Which spacings force a fixed plane?](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/VelocitySites.pdf)

## Motion, collision and reconstruction

* [Can a Newtonian triangle keep a fixed tilt?](../papers/reading/Inclination.pdf)
* [Escape without a later binary collision](../papers/reading/Escape.pdf)
* [Which body is in the middle at the first alignment?](../papers/reading/FirstMiddle.pdf)
* [Reconstructing a fall from its first syzygy](../papers/reading/FirstSyzygy.pdf)
* [The first alignment after triple ejection](../papers/reading/FirstAlignment.pdf)
* [Almost isosceles for all time](../papers/reading/NearIsosceles.pdf)
* [A sharp free-time criterion for Euler ejections](../papers/reading/EulerEjections-reading.pdf)
* [Sharp reconstruction thresholds for three-body motion at a binary collision](../papers/reading/Inertia.pdf)

## Access to references

* The [1967 paper by Szebehely and Peters](https://articles.adsabs.harvard.edu/pdf/1967AJ.....72..876S) is available from the Astrophysics Data System if the DOI link in the earlier escape paper fails.
* The publisher of Schwartz’s *Fast Probabilistic Algorithms for Verification of Polynomial Identities*, cited in *One equation for four masses*, can restrict automated requests. [Crossref’s bibliographic record](https://api.crossref.org/works/10.1145/322217.322225) gives the full citation and the publisher link.
* For Euler ejections see the [first edition](https://github.com/flyryan/three-body-lean/blob/00abdc9e562e88338ad99d4ce6254f8f7d09ad11/papers/EulerEjections/v1/EulerEjections-v1.pdf) and the [standalone Lean formalization](https://github.com/google-deepmind/formal-papers-2026/tree/main/other/euler-ejections). The reading edition remains in the list above.
