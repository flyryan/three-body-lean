# How the closest approach changes with the launch velocity

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The sensitivity law](Sensitivity.md) covers fixed speed and fixed total energy. [The physical statement](../ThreeBody/SpatialSmoothPhysical.lean#L28) gives uniform distance estimates with ordinary time and allows exact collisions.

## Local estimates for differences between two trajectories

* [`Space.Tidal.Shooting.Slow.Variation.of_fixed`](../ThreeBody/SpatialSmoothSlope.lean#L24)
* [`Space.Tidal.Shooting.Slow.Variation.both`](../ThreeBody/SpatialSmoothSlope.lean#L31)
* [`Space.Tidal.Shooting.Slow.Variation.scaled`](../ThreeBody/SpatialSmoothSlope.lean#L39)
* [`Space.Tidal.Shooting.Slow.Variation.norm_quot`](../ThreeBody/SpatialSmoothSlope.lean#L42)
* [`Space.Tidal.Shooting.Slow.Variation.strict`](../ThreeBody/SpatialSmoothSlope.lean#L47)
* [`Space.Tidal.Shooting.Slow.Variation.strict_of_small`](../ThreeBody/SpatialSmoothCauchy.lean#L20)
* [`Space.Tidal.Shooting.Slow.Variation.strict_approx`](../ThreeBody/SpatialSmoothCauchy.lean#L34)
* [`Space.Tidal.Shooting.Slow.Variation.centered`](../ThreeBody/SpatialSmoothModel.lean#L24)
* [`Space.Tidal.Shooting.Slow.Variation.uniform_model`](../ThreeBody/SpatialSmoothModel.lean#L36)
* [`Space.Tidal.Shooting.Slow.Variation.Solves.continuous`](../ThreeBody/SpatialSmoothDistance.lean#L25)
* [`Space.Tidal.Shooting.Slow.Variation.Models.lipschitz`](../ThreeBody/SpatialSmoothDistance.lean#L28)
* [`Space.Tidal.Shooting.Slow.Variation.distance`](../ThreeBody/SpatialSmoothDistance.lean#L37)
* [`Space.Tidal.Shooting.Slow.Variation.stays`](../ThreeBody/SpatialSmoothLocal.lean#L20)
* [`Space.Tidal.Shooting.Slow.Variation.Family.baseline`](../ThreeBody/SpatialSmoothLocal.lean#L51)
* [`Space.Tidal.Shooting.Slow.Variation.Family.model`](../ThreeBody/SpatialSmoothLocal.lean#L53)
* [`Space.Tidal.Shooting.Slow.Variation.Family.together`](../ThreeBody/SpatialSmoothLocal.lean#L61)

## Differentiating solutions on a finite time interval

* [`Space.Tidal.Shooting.Slow.Variation.Family.quotients`](../ThreeBody/SpatialSmoothQuotients.lean#L23)
* [`Space.Tidal.Shooting.Slow.Variation.flow_rate`](../ThreeBody/SpatialSmoothRate.lean#L25)
* [`Space.Tidal.Shooting.Slow.Variation.rate_error`](../ThreeBody/SpatialSmoothRate.lean#L30)
* [`Space.Tidal.Shooting.Slow.Variation.compare_rates`](../ThreeBody/SpatialSmoothRate.lean#L37)
* [`Space.Tidal.Shooting.Slow.Variation.compare_end`](../ThreeBody/SpatialSmoothBudget.lean#L20)
* [`Space.Tidal.Shooting.Slow.Variation.budget`](../ThreeBody/SpatialSmoothBudget.lean#L35)
* [`Space.Tidal.Shooting.Slow.Variation.Family.terminal`](../ThreeBody/SpatialSmoothTerminal.lean#L22)

## Newtonian motion with regular coordinates at contact

* [`Space.Tidal.Shooting.Slow.Variation.starts`](../ThreeBody/SpatialSmoothData.lean#L52)
* [`Space.Tidal.Shooting.Slow.Variation.equation`](../ThreeBody/SpatialSmoothData.lean#L60)
* [`Space.Tidal.Shooting.Slow.Variation.smooth_with`](../ThreeBody/SpatialSmoothField.lean#L32)
* [`Space.Tidal.Shooting.Slow.Variation.node_nonzero`](../ThreeBody/SpatialSmoothField.lean#L39)
* [`Space.Tidal.Shooting.Slow.Variation.smooth_node`](../ThreeBody/SpatialSmoothField.lean#L47)
* [`Space.Tidal.Shooting.Slow.Variation.smooth`](../ThreeBody/SpatialSmoothField.lean#L54)
* [`Space.Tidal.Shooting.Slow.Variation.interior`](../ThreeBody/SpatialSmoothFamily.lean#L28)
* [`Space.Tidal.Shooting.Slow.Variation.sample_eq`](../ThreeBody/SpatialSmoothFamily.lean#L34)
* [`Space.Tidal.Shooting.Slow.Variation.smooth_start`](../ThreeBody/SpatialSmoothFamily.lean#L39)
* [`Space.Tidal.Shooting.Slow.Variation.physical_family`](../ThreeBody/SpatialSmoothFamily.lean#L49)
* [`Space.Tidal.Shooting.Slow.Variation.finite_spin`](../ThreeBody/SpatialSmoothFamily.lean#L62)

## The limiting spin and the exact accumulation coefficient

* [`Space.Tidal.Shooting.Slow.Variation.from_pair`](../ThreeBody/SpatialSmoothTail.lean#L23)
* [`Space.Tidal.Shooting.Slow.Variation.small_tail`](../ThreeBody/SpatialSmoothTail.lean#L39)
* [`Space.Tidal.Shooting.Slow.Variation.quot_diff`](../ThreeBody/SpatialSmoothTail.lean#L51)
* [`Space.Tidal.Shooting.Slow.Variation.derivative`](../ThreeBody/SpatialSmoothDerivative.lean#L27)
* [`Space.Tidal.Shooting.Slow.Variation.slope_error`](../ThreeBody/SpatialSmoothDerivative.lean#L44)
* [`Space.Tidal.Shooting.Slow.Variation.positive_response`](../ThreeBody/SpatialSmoothDerivative.lean#L55)
* [`Space.Tidal.Shooting.Slow.Variation.launch_secants`](../ThreeBody/SpatialSmoothAccumulation.lean#L26)
* [`Space.Tidal.Shooting.Slow.Variation.exact_constant`](../ThreeBody/SpatialSmoothAccumulation.lean#L37)
* [`Space.Tidal.Shooting.Slow.Variation.calibrated`](../ThreeBody/SpatialSmoothAccumulation.lean#L54)
* [`Space.Tidal.Shooting.Slow.Variation.continuous_response`](../ThreeBody/SpatialSmoothContinuity.lean#L23)
* [`Space.Tidal.Shooting.Slow.Variation.continuous_slope`](../ThreeBody/SpatialSmoothContinuity.lean#L42)
* [`Space.Tidal.Shooting.Slow.Variation.energy_rule`](../ThreeBody/SpatialSmoothContinuity.lean#L49)

## Varying both the launch and passage number

* [`Space.Tidal.Shooting.Slow.Variation.factor_apply`](../ThreeBody/SpatialSmoothFactor.lean#L27)
* [`Space.Tidal.Shooting.Slow.Variation.factor_limit`](../ThreeBody/SpatialSmoothFactor.lean#L33)
* [`Space.Tidal.Shooting.Slow.Variation.factor_error`](../ThreeBody/SpatialSmoothFactor.lean#L47)
* [`Space.Tidal.Shooting.Slow.Variation.width_grows`](../ThreeBody/SpatialSmoothFactor.lean#L57)
* [`Space.Tidal.Shooting.Slow.Variation.two_launches`](../ThreeBody/SpatialSmoothFactor.lean#L62)
* [`Space.Tidal.Shooting.Slow.Variation.weighted`](../ThreeBody/SpatialSmoothRescale.lean#L25)
* [`Space.Tidal.Shooting.Slow.Variation.scaled_pass`](../ThreeBody/SpatialSmoothRescale.lean#L42)
* [`Space.Tidal.Shooting.Slow.Variation.pass_vanishes`](../ThreeBody/SpatialSmoothRescale.lean#L53)
* [`Space.Tidal.Shooting.Slow.Variation.scaled_distance`](../ThreeBody/SpatialSmoothRescale.lean#L61)
* [`Space.Tidal.Shooting.Slow.Variation.ratio`](../ThreeBody/SpatialSmoothParabola.lean#L29)
* [`Space.Tidal.Shooting.Slow.Variation.parabola`](../ThreeBody/SpatialSmoothParabola.lean#L43)
* [`Space.Tidal.Shooting.Slow.Variation.scaling`](../ThreeBody/SpatialSmoothParabola.lean#L65)
* [`Space.Tidal.Shooting.Slow.Variation.late_ratio`](../ThreeBody/SpatialSmoothLate.lean#L29)

## The smallest gap over all future times

* [`Space.Tidal.Shooting.Slow.Variation.bounded_distance`](../ThreeBody/SpatialSmoothUniform.lean#L25)
* [`Space.Tidal.Shooting.Slow.Variation.gain_tends`](../ThreeBody/SpatialSmoothUniform.lean#L40)
* [`Space.Tidal.Shooting.Slow.Variation.gain_eq`](../ThreeBody/SpatialSmoothUniform.lean#L55)
* [`Space.Tidal.Shooting.Slow.Variation.uniform_tail`](../ThreeBody/SpatialSmoothUniform.lean#L60)
* [`Space.Tidal.Shooting.Slow.Variation.closes`](../ThreeBody/SpatialSmoothClosest.lean#L28)
* [`Space.Tidal.Shooting.Slow.Variation.quadratic_bounds`](../ThreeBody/SpatialSmoothClosest.lean#L35)
* [`Space.Tidal.Shooting.Slow.Variation.early`](../ThreeBody/SpatialSmoothClosest.lean#L44)
* [`Space.Tidal.Shooting.Slow.Variation.floor_early`](../ThreeBody/SpatialSmoothClosest.lean#L54)
* [`Space.Tidal.Shooting.Slow.Variation.upper_late`](../ThreeBody/SpatialSmoothClosest.lean#L77)
* [`Space.Tidal.Shooting.Slow.Variation.all_time`](../ThreeBody/SpatialSmoothPrice.lean#L27)
* [`Space.Tidal.Shooting.Slow.Variation.closest_ratio`](../ThreeBody/SpatialSmoothPrice.lean#L39)

## The physical theorems for speed and energy

* [`Space.Tidal.Shooting.Slow.Variation.physical`](../ThreeBody/SpatialSmoothPhysical.lean#L37)
* [`Space.Tidal.Shooting.Slow.Variation.constants`](../ThreeBody/SpatialSmoothPhysical.lean#L52)
* [`Space.Tidal.Shooting.Slow.Variation.sensitivity`](../ThreeBody/SpatialSmoothResults.lean#L42)
* [`Space.Tidal.Shooting.Slow.Variation.fixed_speed`](../ThreeBody/SpatialSmoothResults.lean#L47)
* [`Space.Tidal.Shooting.Slow.Variation.fixed_energy`](../ThreeBody/SpatialSmoothResults.lean#L50)
