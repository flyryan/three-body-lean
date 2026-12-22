<a name="what-can-you-tell-from-the-first-lineup"></a>

# The first syzygy after release from rest

[Index](../INDEX.md) · [Results](../FALLS.md) · [Verification](../../CHECKING.md)

A syzygy is a collinear configuration. Except where a collision is explicitly allowed, the three points of a recorded syzygy are distinct. The label of the middle body, the two gaps and the time to the first syzygy give different inverse problems.

<a name="which-body-ends-up-in-the-middle"></a>

## [Which body lies in the middle?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstMiddle.md)

For a scalene triangle released from rest, the body opposite the longest side always occupies the middle at the first syzygy if and only if the masses are equal. For every other mass triple an open set of scalene releases violates the rule with all bodies distinct.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [`keeps_longest_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LongestSide.lean#L61) · [`ThreeBody.LongestSide`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-the-sides-of-a-falling-triangle-trade-places"></a>

## [Preservation of side order](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideOrdering.md)

For equal masses, strict order of the three side lengths persists until the first syzygy. Every other mass triple admits a reversal before that time.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstMiddle.pdf) · [`keeps_order_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OrderingIff.lean#L79) · [`ThreeBody.OrderingIff`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-you-reconstruct-a-fall-from-one-photograph"></a>

## [Injectivity of the first-syzygy map](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BrakeMap.md)

Fix the masses, gravity and negative energy. A labelled first syzygy with scale determines at most one release from rest up to isometry. Comparison of contraction rates fixes the elapsed time, including at a binary collision.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [`Contact.rigid_inverse`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReleaseCongruence.lean#L70) · [`ThreeBody.ReleaseCongruence`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-we-aim-for-any-first-lineup"></a>

## [The image at zero energy for an ejection from total collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Existence.md)

Three equal masses emerging from total collision at zero internal energy can have any prescribed first syzygy of positive span. A binary endpoint is allowed. The existence proof controls the first syzygy in the limit of a sequence of triangles.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [`conjecture50`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Conjecture50.lean#L79) · [`ThreeBody.Conjecture50`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-far-apart-can-the-bodies-be-at-their-first-lineup"></a>

## [The span cutoff at negative energy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/OneCutoff.md)

Fix the middle label and its fractional position strictly between the endpoints. A unique release from rest, up to isometry, realizes each positive span below a single cutoff. The cutoff itself is excluded.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [`Cutoff.unique_launch`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/OneCutoff.lean#L74) · [`ThreeBody.OneCutoff`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-lineups-lie-just-beyond-reach"></a>

## [Boundary of the image](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupBoundary.md)

For distinct final positions, the unattained limits of first syzygies form three curves indexed by the middle label. They arise by flattening the initial triangle.

[`outline_eq`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ClosedLineups.lean#L53) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#starting-almost-on-a-line) · [`ThreeBody.ClosedLineups`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-first-lineups-are-impossible"></a>

## [An excluded configuration](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MissingLineups.md)

With unit masses and gravity and energy −5/2, consecutive gaps of 0.9999 satisfy the energy inequality but are too large. No sequence of first syzygies from rest converges to this configuration.

[`uniform_closure`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/UniformExclusion.lean#L24) · [`ThreeBody.UniformExclusion`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-triangle-makes-two-chosen-bodies-collide-first"></a>

## [The binary endpoint](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/BinaryLineups.md)

For a specified colliding pair at fixed negative energy, every positive distance to the third body is realized by a unique triangle up to isometry. The interior span cutoff no longer applies.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstSyzygy.pdf) · [`all_binary`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/AllBinary.lean#L62) · [`ThreeBody.AllBinary`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-close-do-two-bodies-get-at-the-first-lineup"></a>

## [Seventh-order contact at the boundary](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ClosePair.md)

Near the end of the boundary curve the final close-pair fraction has a leading term of degree seven in its initial fraction. Halving the latter divides the former asymptotically by 128.

[`ninth`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PairSeries.lean#L46) · [`ThreeBody.PairSeries`](../../CHECKING.md#checking-one-main-theorem)

<a name="two-nearly-identical-triangles-and-a-factor-of-49"></a>

## [The limiting factor 49](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Angles.md)

Hold the initial close gap fixed. Release the third body at the same Jacobi distance above the pair’s mass centre or above its geometric midpoint. For unequal partners, as that distance tends to infinity, the close gap at first alignment in the mass-centre case divided by its counterpart in the midpoint case tends to 49. The two angular offsets from the collision direction have asymptotic magnitude ratio 7.

[`forty_nine`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/TiltComparison.lean#L76) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#changing-the-starting-angle) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditAngles.md) · [`ThreeBody.TiltComparison`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-long-can-three-bodies-go-without-lining-up"></a>

## [An upper bound on time to alignment](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupTime.md)

For negative energy and zero angular momentum a bound on the duration of noncollinearity gives a deadline for a syzygy, possibly a collision. It does not determine the middle label.

[`span_lt`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/FreeTimer.lean#L62) · [`ThreeBody.FreeTimer`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-one-snapshot-tell-you-how-the-bodies-got-there"></a>

## [Reconstruction before the first syzygy](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Snapshots.md)

A labelled triangle at a known scale, together with either the energy or the elapsed time, determines the preceding fall from rest and the current velocities at fixed masses and gravity.

[`snapshot`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/InteriorUnique.lean#L67) · [`ThreeBody.InteriorUnique`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-can-a-photograph-be-taken"></a>

## [Admissible observation times](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ArrivalTimes.md)

A prescribed noncollinear configuration occurs at every positive elapsed time for a suitable release. A first syzygy of three distinct bodies requires a time strictly above a threshold. Energy increases with elapsed time in both cases.

[`all_schedules`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/LineSchedule.lean#L85) · [`ThreeBody.LineSchedule`](../../CHECKING.md#checking-one-main-theorem)
