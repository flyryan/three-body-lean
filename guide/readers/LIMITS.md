<a name="how-far-does-a-prediction-reach"></a>

# Continuation, prediction and decidability

[Overview](../START-HERE.md) · [Verification](../CHECKING.md#falls-and-close-passes) · [Index of results](INDEX.md)

The initial value problem, finite-date prediction and inference from an infinite record require different data. In particular, a unique continuation need not admit a uniform decision procedure for whether a collision occurs.

<a name="what-does-the-model-do-when-two-bodies-meet"></a>

## Continuation through a binary collision

At each isolated binary collision require continuity of the positions, equal one-sided limiting directions of the ordered separation vector, conservation of energy on the ordinary arcs and no impulse on the centre of mass or the third body.

For distinct initial positions, positive masses and $`G>0`$ these conditions give a unique maximal motion in space. At a finite endpoint in either time direction all three bodies coalesce. The model stops there.

For a binary collision of bodies $`i,j`$ at time $`T`$, $`r_{ij}(t)^3/(t-T)^2\to 9G(m_i+m_j)/2`$. A change of coordinates and a clock cubic to leading order regularise the contact. Conversely, the physical conditions recover the regularised arc, which gives uniqueness in physical coordinates.

[Physical rules](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFlight.lean#L26) · [Existence and uniqueness](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Spatial.lean#L35) · [Guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md)

<a name="can-we-know-when-to-stop-calculating"></a>

## Bounds for finite-date prediction

Nonzero angular momentum precludes triple collision. The initial data then bound the regularised time needed to reach any finite date. In the [seven-encounter example](PASSES.md) the general estimate for time 12 exceeds 10⁴⁶⁷⁴. It permits the worst simultaneous bounds on the size of the system and the closest pair to persist throughout.

The successful seven-encounter computation uses local trajectory enclosures. The separate 864-step proposal, allowing independent errors up to 2⁻¹⁶ in all 22 inputs, still requires physical trajectory bounds.

[Clock theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialHours.lean#L59) · [Worked estimate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Horizon.md) · [Conditional budget](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EncounterBudget.md#what-remains-outside-lean) · [Budget theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenPlan.lean#L66)

<a name="can-you-reconstruct-a-launch-if-a-pass-was-missed"></a>

## Recovery from an incomplete list of minima

The seven minimum times and distances give fourteen numbers. Deleting any two, for example both entries of the fifth encounter, leaves one of 91 possible selections.

For the **stored quadratic model** on the specified input box, each selection gives an injective map with a quantitative inverse bound. This implies at most one solution for a given record. Transferring that conclusion to the physical measurement map requires derivative estimates on the entire box.

[All 91 tests](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingProducts.lean#L47) · [Transfer theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ReadingTransfer.lean#L52) · [Missing estimate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/ReadingTable.md#what-the-physical-problem-still-needs)

<a name="can-the-size-graph-tell-us-how-the-system-ends-up"></a>

## Final motion from inertia

For a motion defined at every future time, with given positive masses and gravity, the [barycentric inertia](SIZE.md) distinguishes all seven final motions. Even the infinite sequence $`\lfloor I(n)\rfloor`$, with any finite number of errors, suffices.

Bounded and oscillatory motion are distinguished by the supremum and returns of the diameter. In the five escape cases, pair distances are bounded, grow on the parabolic scale or grow at least linearly. Lower-order terms in the inertia distinguish a fast escaper with a bounded pair, a fast escaper with a slowly separating pair and three fast separations. In each mixed case the record gives the outer body’s mass, which can leave its label undetermined.

This is a statement about an infinite record. It gives no stopping rule for a finite prefix.

[Seven outcomes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FinalMotion.md#the-seven-outcomes) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [What discrete samples suffice](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SizeSamples.md)

<a name="what-can-a-computer-decide-about-collision"></a>

## Deciding collision from velocity data

In a unit-mass example with $`G=1`$, put a pair at $`(0,\pm1/2,0)`$ with velocities $`(0,0,\pm u/2)`$, and the third body at $`(24,0,0)`$ with velocity $`(1,0,0)`$. For $`|u|\le1/2`$, collision before time 4 is equivalent to $`u=0`$. Any nonzero $`u`$ precludes all future collisions.

For an explicit rational $`u`$ this is a numerator test. If a program supplies approximations to arbitrary precision, the rational can remain indistinguishable from zero up to any prescribed finite precision. Encoding a halting time in the first nonzero answer proves undecidability for such programs. The general question for explicit rational inputs remains separate.

A different example has all three mutual distances between four and five millionths at time 0.666666666 and no future triple collision.

[Input model](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Names.md) · [Obstruction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNamesHalting.lean#L23) · [Near-collapse example](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTripleLimitExample.lean#L55) · [Proof guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearCollapse.md)

<a name="does-a-pattern-of-lineups-come-from-a-repeating-orbit"></a>

## Syzygy words and periodic motion

Record the middle label at each ordinary syzygy. Reduce a finite word by cancelling adjacent equal letters.

```text
1 2 2 1 3 2  →  1 1 3 2  →  3 2
```

The reduced word is independent of the order of cancellations. Scanning the word from the left and comparing each new label with the last surviving one also handles cancellations across a block boundary.

Realisation by a Newtonian periodic orbit requires suitable passages between states. The formal matching argument assumes these passages. The proposed constructions and numerical tests leave additional conditions to verify.

[Cancellation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Cancellation.lean#L163) · [Blocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PassageWords.lean#L67) · [Scope of the orbit argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PeriodicMotion.md#what-lean-proves) · [Checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#orbits-and-lineups)
