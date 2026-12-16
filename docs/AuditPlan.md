# A position search with a budget fixed by the starting data

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Position budget](Plan.md) · [The physical time estimate](Horizon.md) · [Error after short steps](Steps.md)

## Forecast guarantee for nonzero angular momentum

* [`Space.Horizon.physical_rounding`](../ThreeBody/SpatialFiniteAnswer.lean#L28)
* [`Space.Horizon.guaranteed`](../ThreeBody/SpatialFiniteAnswer.lean#L51)
* [`Space.Horizon.finite_answer`](../ThreeBody/SpatialFiniteAnswer.lean#L61)
* [`Space.Horizon.starting_spin`](../ThreeBody/SpatialInitialBudget.lean#L31)
* [`Space.Horizon.controlled_start`](../ThreeBody/SpatialInitialBudget.lean#L40)
* [`Space.Horizon.suitable`](../ThreeBody/SpatialInitialBudget.lean#L49)
* [`Space.Horizon.prescribed`](../ThreeBody/SpatialInitialBudget.lean#L54)
* [`Space.Horizon.before_flight`](../ThreeBody/SpatialInitialBudget.lean#L64)
* [`Space.Horizon.trial_count`](../ThreeBody/SpatialTotalTerms.lean#L31)
* [`Space.Horizon.complete`](../ThreeBody/SpatialTotalTerms.lean#L34)
* [`Space.Horizon.all_terms`](../ThreeBody/SpatialTotalTerms.lean#L39)
* [`Space.Horizon.count_before_run`](../ThreeBody/SpatialTotalTerms.lean#L49)
* [`Space.Horizon.prepared_radial`](../ThreeBody/SpatialSevenForecast.lean#L26)
* [`Space.Horizon.interval_floor`](../ThreeBody/SpatialSevenForecast.lean#L30)
* [`Space.Horizon.seven_positions`](../ThreeBody/SpatialSevenForecast.lean#L44)
* [`Space.Horizon.twelve`](../ThreeBody/SpatialSevenForecast.lean#L53)
* [`Space.Horizon.initial_sides`](../ThreeBody/SpatialSevenData.lean#L24)
* [`Space.Horizon.ordinary_seven`](../ThreeBody/SpatialSevenData.lean#L35)
* [`Space.Horizon.initial_inertia`](../ThreeBody/SpatialSevenData.lean#L41)
* [`Space.Horizon.initial_radial`](../ThreeBody/SpatialSevenData.lean#L46)
* [`Space.Horizon.initial_energy`](../ThreeBody/SpatialSevenData.lean#L50)
* [`Space.Horizon.initial_spin`](../ThreeBody/SpatialSevenData.lean#L57)
* [`Space.Horizon.initial_reserve`](../ThreeBody/SpatialSevenData.lean#L62)

## Number of centers, grid intervals and precision bits

* [`Space.Horizon.below_above`](../ThreeBody/SpatialAllowance.lean#L23)
* [`Space.Horizon.accuracy_ok`](../ThreeBody/SpatialAllowance.lean#L29)
* [`Space.Horizon.errorLimit_pos`](../ThreeBody/SpatialAllowance.lean#L42)
* [`Space.Horizon.sufficient`](../ThreeBody/SpatialAllowance.lean#L48)
* [`Space.Horizon.budget_fits`](../ThreeBody/SpatialAllowance.lean#L66)
* [`Space.Horizon.plan`](../ThreeBody/SpatialPlan.lean#L38)
* [`Space.Horizon.cost_le`](../ThreeBody/SpatialPlan.lean#L57)

## A successful test for every allowed rounding error

* [`Space.Horizon.uniform_bracket`](../ThreeBody/SpatialDecisive.lean#L21)
* [`Space.Horizon.Certain.accept`](../ThreeBody/SpatialDecisive.lean#L51)
* [`Space.Horizon.radius_mono`](../ThreeBody/SpatialMargins.lean#L31)
* [`Space.Horizon.close_height`](../ThreeBody/SpatialMargins.lean#L36)
* [`Space.Horizon.signs`](../ThreeBody/SpatialMargins.lean#L44)
* [`Space.Horizon.stepSpan_pos`](../ThreeBody/SpatialSeparation.lean#L27)
* [`Space.Horizon.gap_pos`](../ThreeBody/SpatialSeparation.lean#L31)
* [`Space.Horizon.clock_separation`](../ThreeBody/SpatialSeparation.lean#L34)
* [`Space.Horizon.residual_eq`](../ThreeBody/SpatialSeparation.lean#L56)

## Geometry of the time grid

* [`Space.Horizon.spacing_pos`](../ThreeBody/SpatialMesh.lean#L26)
* [`Space.Horizon.neighbours`](../ThreeBody/SpatialMesh.lean#L30)
* [`Space.Horizon.closest`](../ThreeBody/SpatialNearest.lean#L23)
* [`Space.Horizon.locate`](../ThreeBody/SpatialNearest.lean#L51)
* [`Space.Horizon.pitch_lower`](../ThreeBody/SpatialDistances.lean#L23)
* [`Space.Horizon.third`](../ThreeBody/SpatialDistances.lean#L28)
* [`Space.Horizon.log_growth`](../ThreeBody/SpatialDistances.lean#L34)
* [`Space.Horizon.expanded_growth`](../ThreeBody/SpatialDistances.lean#L44)
* [`Space.Horizon.residual_third`](../ThreeBody/SpatialDistances.lean#L52)
