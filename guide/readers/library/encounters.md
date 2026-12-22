<a name="did-a-short-calculation-miss-a-close-pass"></a>

# Counting close encounters

[Index](../INDEX.md) · [Results](../PASSES.md) · [Verification](../../CHECKING.md)

One visit is a connected component of the times at which some distance is below 0.6. Two local minima need not give two visits. The benchmark proofs certify separation above threshold between consecutive visits. The larger examples also require a numerical acceptance check.

<a name="seven-close-passes"></a>

## [Seven visits by time 12](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Seven.md)

One 480-step interval calculation covers every common initial velocity multiplier in [−2,2], including release from rest.

[`uniform`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonUniform.lean#L41) · [`ThreeBody.SpatialRibbonUniform`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-do-we-know-there-were-exactly-seven-close-passes"></a>

## [Certification of the count](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md)

Upper bounds on the minima establish entries and lower bounds on all three distances separate successive entries. The count follows on acceptance of the supplied file.

[`seven_from_start`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonEventResult.lean#L64) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#counting-all-seven-encounters) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditEncounters.md) · [`ThreeBody.SpaceNewtonEventResult`](../../CHECKING.md#checking-one-main-theorem)

<a name="following-three-bodies-all-the-way-to-time-12"></a>

## [Enclosures through the fifth encounter](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Twelve.md)

In the reference trajectory the minimum distance in the fifth encounter is about 0.00853. The adaptive integration through time 12 uses a separate data check.

[`from_start`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNominalResult.lean#L49) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#following-the-orbit-to-time-12) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTwelve.md) · [`ThreeBody.SpatialNominalResult`](../../CHECKING.md#checking-one-main-theorem)

<a name="seven-close-passes-at-every-launch-speed-in-the-experiment"></a>

## [Stability under a common velocity multiplier](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ribbon.md)

For all multipliers in [−2,2] the same pairs make the seven visits and the fifth is closest. Lean formalizes the implication from the interval bounds.

[`all_speeds`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialRibbonResult.lean#L41) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditRibbon.md) · [`ThreeBody.SpatialRibbonResult`](../../CHECKING.md#checking-one-main-theorem)

<a name="two-numerical-examples-checked-entirely-by-leans-kernel"></a>

## [Two kernel-evaluated examples](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/KernelRuns.md)

For a short forecast and a two-visit example the Lean kernel evaluates the data directly. These examples require no external numerical acceptance test.

[`from_input`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFlybyTurns.lean#L48) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditKernelRuns.md) · [`ThreeBody.SpatialFlybyTurns`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-happens-after-the-seventh-close-encounter"></a>

## [The extension to time 49](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRun.md)

There are 27 visits in the longer calculation. The pairs alternate through the first 20 visits and the pattern then breaks. Acceptance uses a program run.

[`run49`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialLongConfirm.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-longer-trajectories) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditLongRun.md) · [`ThreeBody.SpatialLongConfirm`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-long-are-the-bodies-close-together"></a>

## [Occupation time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Crossings.md)

Bounds on the entry and exit times give a total of approximately 5.236 time units below threshold through time 49.

[`schedule49`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTimingResult.lean#L49) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-entry-and-exit-times) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCrossings.md) · [`ThreeBody.SpatialTimingResult`](../../CHECKING.md#checking-one-main-theorem)

<a name="which-predictions-survive-changes-to-the-starting-data"></a>

## [Simultaneous perturbations](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Families.md)

One accepted calculation controls a box in all 22 inputs, including gravity and the masses. The certified box for time 49 is much smaller.

[`through12`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialFamilySeven.lean#L57) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#changing-all-the-inputs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditFamilies.md) · [`ThreeBody.SpatialFamilySeven`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-much-can-the-starting-data-change"></a>

## [A wider box through time 12](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Transport.md)

An alternative error estimate allows independent perturbations of at most 2⁻⁴¹ in each input. Seven visits persist and the fifth stays closest. This uses an external numerical check.

[`rankWide`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTransportRankWide.lean#L30) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#tracking-signed-errors) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditTransport.md) · [`ThreeBody.SpatialTransportRankWide`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-if-the-starting-measurements-are-uncertain"></a>

## [Set inclusions for uncertain data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Uncertainty.md)

Position enclosures give inner and outer bounds on the set of visiting times. Counting components requires separation. A set of possible inputs specifies no probability measure.

[`Reliable.sandwich`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/ProbeEvents.lean#L56) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#the-observation-clock) · [`ThreeBody.ProbeEvents`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-much-work-would-seven-close-passes-take"></a>

## [The proposed 864-step budget](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/EncounterBudget.md)

Lean verifies the search and arithmetic under bounds on the motion. The physical bounds needed over the entire 22-dimensional box remain unproved.

[`Scan.forty_bits`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenOutput.lean#L64) · [`ThreeBody.SevenOutput`](../../CHECKING.md#checking-one-main-theorem)
