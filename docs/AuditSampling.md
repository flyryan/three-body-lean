# Bias in the launch distribution

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The theorem and proof guide](Sampling.md) give the exact test for the cube-root coefficient and the waiting-time curve, an atomless counterexample and a ratio that survives both.

## Comparing velocity radius and physical distance

* [`Space.Tidal.Shooting.Slow.Weight.total`](../ThreeBody/SpatialWeightSampling.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.Event.complement`](../ThreeBody/SpatialWeightSampling.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.constant_pos`](../ThreeBody/SpatialWeightSampling.lean#L49)
* [`Space.Tidal.Shooting.Slow.Weight.power`](../ThreeBody/SpatialWeightScale.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.square`](../ThreeBody/SpatialWeightScale.lean#L21)
* [`Space.Tidal.Shooting.Slow.Weight.radius`](../ThreeBody/SpatialWeightScale.lean#L25)
* [`Space.Tidal.Shooting.Slow.Weight.root_ratio`](../ThreeBody/SpatialWeightScale.lean#L32)
* [`Space.Tidal.Shooting.Slow.Weight.isolated_scale`](../ThreeBody/SpatialWeightScale.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.measurable_head`](../ThreeBody/SpatialWeightHead.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.thin_length`](../ThreeBody/SpatialWeightHead.lean#L23)
* [`Space.Tidal.Shooting.Slow.Weight.Sparse.thin_mass`](../ThreeBody/SpatialWeightHead.lean#L39)
* [`Space.Tidal.Shooting.Slow.Weight.coarse`](../ThreeBody/SpatialWeightNeighborhood.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.gather`](../ThreeBody/SpatialWeightNeighborhood.lean#L27)
* [`Space.Tidal.Shooting.Slow.Weight.around_contact`](../ThreeBody/SpatialWeightNeighborhood.lean#L42)
* [`Space.Tidal.Shooting.Slow.Weight.split_error`](../ThreeBody/SpatialWeightEstimate.lean#L19)
* [`Space.Tidal.Shooting.Slow.Weight.bounds`](../ThreeBody/SpatialWeightEstimate.lean#L48)

## The necessary and sufficient sampling criterion

* [`Space.Tidal.Shooting.Slow.Weight.minor`](../ThreeBody/SpatialWeightErrors.lean#L21)
* [`Space.Tidal.Shooting.Slow.Weight.deficit`](../ThreeBody/SpatialWeightErrors.lean#L41)
* [`Space.Tidal.Shooting.Slow.Weight.surplus`](../ThreeBody/SpatialWeightErrors.lean#L50)
* [`Space.Tidal.Shooting.Slow.Weight.pointwise`](../ThreeBody/SpatialWeightEvents.lean#L23)
* [`Space.Tidal.Shooting.Slow.Weight.Sparse.agree`](../ThreeBody/SpatialWeightEvents.lean#L33)
* [`Space.Tidal.Shooting.Slow.Weight.Agreement.rate`](../ThreeBody/SpatialWeightEvents.lean#L38)
* [`Space.Tidal.Shooting.Slow.Weight.Rate.agree`](../ThreeBody/SpatialWeightEvents.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.point_event`](../ThreeBody/SpatialWeightCriterion.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.Agreement.sparse`](../ThreeBody/SpatialWeightCriterion.lean#L26)
* [`Space.Tidal.Shooting.Slow.Weight.criterion`](../ThreeBody/SpatialWeightCriterion.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.every_event`](../ThreeBody/SpatialWeightCriterion.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.Rate.positive`](../ThreeBody/SpatialWeightConditional.lean#L25)
* [`Space.Tidal.Shooting.Slow.Weight.Agreement.relative`](../ThreeBody/SpatialWeightConditional.lean#L33)
* [`Space.Tidal.Shooting.Slow.Weight.damp`](../ThreeBody/SpatialWeightConditional.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.Agreement.conditional`](../ThreeBody/SpatialWeightConditional.lean#L54)

## Continuous probability densities

* [`Space.Tidal.Shooting.Slow.Weight.LocalDensity.flat`](../ThreeBody/SpatialWeightRegular.lean#L24)
* [`Space.Tidal.Shooting.Slow.Weight.Flat.light`](../ThreeBody/SpatialWeightRegular.lean#L46)
* [`Space.Tidal.Shooting.Slow.Weight.Density.positive`](../ThreeBody/SpatialWeightDensity.lean#L27)
* [`Space.Tidal.Shooting.Slow.Weight.Density.probability`](../ThreeBody/SpatialWeightDensity.lean#L32)
* [`Space.Tidal.Shooting.Slow.Weight.Density.local_density`](../ThreeBody/SpatialWeightDensity.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.Density.sparse`](../ThreeBody/SpatialWeightDensity.lean#L50)
* [`Space.Tidal.Shooting.Slow.Weight.Density.agree`](../ThreeBody/SpatialWeightDensity.lean#L55)

## First visits, conditional probabilities and doubling the wait

* [`Space.Tidal.Shooting.Slow.Weight.Waits.focus`](../ThreeBody/SpatialWeightFocus.lean#L30)
* [`Space.Tidal.Shooting.Slow.Weight.wait_counts`](../ThreeBody/SpatialWeightFocus.lean#L58)
* [`Space.Tidal.Shooting.Slow.Weight.wait_clock`](../ThreeBody/SpatialWeightFocus.lean#L68)
* [`Space.Tidal.Shooting.Slow.Weight.less_one`](../ThreeBody/SpatialWeightObservation.lean#L27)
* [`Space.Tidal.Shooting.Slow.Weight.grow`](../ThreeBody/SpatialWeightObservation.lean#L33)
* [`Space.Tidal.Shooting.Slow.Weight.at_time`](../ThreeBody/SpatialWeightObservation.lean#L46)
* [`Space.Tidal.Shooting.Slow.Weight.at_count`](../ThreeBody/SpatialWeightObservation.lean#L52)
* [`Space.Tidal.Shooting.Slow.Weight.Focus.agree`](../ThreeBody/SpatialWeightLate.lean#L21)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.length`](../ThreeBody/SpatialWeightLate.lean#L41)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.tail`](../ThreeBody/SpatialWeightLate.lean#L54)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.ratio`](../ThreeBody/SpatialWeightSurvival.lean#L20)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.positive`](../ThreeBody/SpatialWeightSurvival.lean#L34)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.identify`](../ThreeBody/SpatialWeightSurvival.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.weighted`](../ThreeBody/SpatialWeightTest.lean#L19)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.test`](../ThreeBody/SpatialWeightTest.lean#L28)
* [`Space.Tidal.Shooting.Slow.Weight.Observation.predict`](../ThreeBody/SpatialWeightTest.lean#L35)
* [`Space.Tidal.Shooting.Slow.Weight.median_test`](../ThreeBody/SpatialWeightTest.lean#L52)
* [`Space.Tidal.Shooting.Slow.Weight.tail_fraction`](../ThreeBody/SpatialWeightDoubling.lean#L19)
* [`Space.Tidal.Shooting.Slow.Weight.dilation`](../ThreeBody/SpatialWeightDoubling.lean#L25)
* [`Space.Tidal.Shooting.Slow.Weight.late_ratio`](../ThreeBody/SpatialWeightDoubling.lean#L35)
* [`Space.Tidal.Shooting.Slow.Weight.quarter`](../ThreeBody/SpatialWeightDoubling.lean#L45)

## An atomless example with a fourth-root law

* [`Space.Tidal.Shooting.Slow.Weight.measurable_adjust`](../ThreeBody/SpatialWeightExample.lean#L24)
* [`Space.Tidal.Shooting.Slow.Weight.legal`](../ThreeBody/SpatialWeightExample.lean#L27)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_value`](../ThreeBody/SpatialWeightExample.lean#L33)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_real`](../ThreeBody/SpatialWeightExample.lean#L41)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_prob`](../ThreeBody/SpatialWeightExample.lean#L52)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_support`](../ThreeBody/SpatialWeightAtomless.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_singleton`](../ThreeBody/SpatialWeightAtomless.lean#L24)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_clear`](../ThreeBody/SpatialWeightAtomless.lean#L36)
* [`Space.Tidal.Shooting.Slow.Weight.mixture_flat`](../ThreeBody/SpatialWeightAtomless.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.positive_side`](../ThreeBody/SpatialWeightFirst.lean#L20)
* [`Space.Tidal.Shooting.Slow.Weight.fourth_power`](../ThreeBody/SpatialWeightFirst.lean#L30)
* [`Space.Tidal.Shooting.Slow.Weight.sampled_lower`](../ThreeBody/SpatialWeightFirst.lean#L34)
* [`Space.Tidal.Shooting.Slow.Weight.sampled_upper`](../ThreeBody/SpatialWeightFirst.lean#L49)
* [`Space.Tidal.Shooting.Slow.Weight.shrink`](../ThreeBody/SpatialWeightFourth.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.mixed_bounds`](../ThreeBody/SpatialWeightFourth.lean#L28)
* [`Space.Tidal.Shooting.Slow.Weight.fourth`](../ThreeBody/SpatialWeightFourth.lean#L46)
* [`Space.Tidal.Shooting.Slow.Weight.delayed`](../ThreeBody/SpatialWeightInstant.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.delayed_limit`](../ThreeBody/SpatialWeightInstant.lean#L29)
* [`Space.Tidal.Shooting.Slow.Weight.first_pass`](../ThreeBody/SpatialWeightInstant.lean#L40)
* [`Space.Tidal.Shooting.Slow.Weight.above_cube_root`](../ThreeBody/SpatialWeightFailure.lean#L17)
* [`Space.Tidal.Shooting.Slow.Weight.concentration`](../ThreeBody/SpatialWeightFailure.lean#L29)
* [`Space.Tidal.Shooting.Slow.Weight.fails`](../ThreeBody/SpatialWeightFailure.lean#L42)

## All measurable events and the main physical statements

* [`Space.Tidal.Shooting.Slow.Weight.Agreement.uniform`](../ThreeBody/SpatialWeightUniform.lean#L25)
* [`Space.Tidal.Shooting.Slow.Weight.uniform_iff`](../ThreeBody/SpatialWeightUniform.lean#L50)
* [`Space.Tidal.Shooting.Slow.Weight.general`](../ThreeBody/SpatialWeightResults.lean#L44)
* [`Space.Tidal.Shooting.Slow.Weight.fixed_speed`](../ThreeBody/SpatialWeightResults.lean#L57)
* [`Space.Tidal.Shooting.Slow.Weight.fixed_energy`](../ThreeBody/SpatialWeightResults.lean#L60)
