# First and last visits below a fraction of the late gap

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The timing laws and proof guide](Windows.md) explain the uniform estimate on short time windows, the date of every exceptionally close visit and the limiting ratio of the last visit time to the first.

## Clocks for neighboring pericenters

* [`Space.Tidal.Shooting.Slow.Profile.clock_algebra`](../ThreeBody/SpatialProfileClock.lean#L22)
* [`Space.Tidal.Shooting.Slow.Profile.shifted`](../ThreeBody/SpatialProfileShift.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.indices`](../ThreeBody/SpatialProfileIndices.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.indices_real`](../ThreeBody/SpatialProfileIndices.lean#L32)
* [`Space.Tidal.Shooting.Slow.Profile.transfer`](../ThreeBody/SpatialProfileWeights.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.contact_shift`](../ThreeBody/SpatialProfileWeights.lean#L40)
* [`Space.Tidal.Shooting.Slow.Profile.neighboring`](../ThreeBody/SpatialProfilePericenter.lean#L20)
* [`Space.Tidal.Shooting.Slow.Profile.physical`](../ThreeBody/SpatialProfilePericenter.lean#L43)

## The smallest gap in ten time units

* [`Space.Tidal.Shooting.Slow.Profile.observed_le`](../ThreeBody/SpatialProfileWindow.lean#L25)
* [`Space.Tidal.Shooting.Slow.Profile.observed_min`](../ThreeBody/SpatialProfileWindow.lean#L32)
* [`Space.Tidal.Shooting.Slow.Profile.enclosing`](../ThreeBody/SpatialProfileWindow.lean#L41)
* [`Space.Tidal.Shooting.Slow.Profile.bracket`](../ThreeBody/SpatialProfileBracket.lean#L20)
* [`Space.Tidal.Shooting.Slow.Profile.bracketing`](../ThreeBody/SpatialProfileBracket.lean#L34)
* [`Space.Tidal.Shooting.Slow.Profile.window`](../ThreeBody/SpatialProfileLimit.lean#L27)
* [`Space.Tidal.Shooting.Slow.Profile.bias_range`](../ThreeBody/SpatialProfileNormalize.lean#L23)
* [`Space.Tidal.Shooting.Slow.Profile.time_part`](../ThreeBody/SpatialProfileNormalize.lean#L28)
* [`Space.Tidal.Shooting.Slow.Profile.normalize`](../ThreeBody/SpatialProfileNormalize.lean#L39)
* [`Space.Tidal.Shooting.Slow.Profile.uniform_window`](../ThreeBody/SpatialProfileUniform.lean#L26)

## All unusually deep visits and every global minimizer

* [`Space.Tidal.Shooting.Slow.Profile.tiny_late`](../ThreeBody/SpatialProfileEarly.lean#L20)
* [`Space.Tidal.Shooting.Slow.Profile.extract`](../ThreeBody/SpatialProfileExtract.lean#L22)
* [`Space.Tidal.Shooting.Slow.Profile.rescaled`](../ThreeBody/SpatialProfileExtract.lean#L41)
* [`Space.Tidal.Shooting.Slow.Profile.cancel_time`](../ThreeBody/SpatialProfileRoot.lean#L20)
* [`Space.Tidal.Shooting.Slow.Profile.vanishing`](../ThreeBody/SpatialProfileDeep.lean#L22)
* [`Space.Tidal.Shooting.Slow.Profile.low_small`](../ThreeBody/SpatialProfileDeep.lean#L32)
* [`Space.Tidal.Shooting.Slow.Profile.visit`](../ThreeBody/SpatialProfileVisit.lean#L26)
* [`Space.Tidal.Shooting.Slow.Profile.side`](../ThreeBody/SpatialProfileVisit.lean#L39)
* [`Space.Tidal.Shooting.Slow.Profile.nearest`](../ThreeBody/SpatialProfileClosest.lean#L26)
* [`Space.Tidal.Shooting.Slow.Profile.scaled_nearest`](../ThreeBody/SpatialProfileClosest.lean#L38)

## Which observation windows contain a visit

* [`Space.Tidal.Shooting.Slow.Profile.target_ratio`](../ThreeBody/SpatialProfileTarget.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.target_limit`](../ThreeBody/SpatialProfileTarget.lean#L31)
* [`Space.Tidal.Shooting.Slow.Profile.weighted_target`](../ThreeBody/SpatialProfileTarget.lean#L42)
* [`Space.Tidal.Shooting.Slow.Profile.bias_nonneg`](../ThreeBody/SpatialProfileBand.lean#L20)
* [`Space.Tidal.Shooting.Slow.Profile.compact_error`](../ThreeBody/SpatialProfileBand.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.compact_bound`](../ThreeBody/SpatialProfileBand.lean#L30)
* [`Space.Tidal.Shooting.Slow.Profile.band_iff`](../ThreeBody/SpatialProfileBand.lean#L35)
* [`Space.Tidal.Shooting.Slow.Profile.band_reverse`](../ThreeBody/SpatialProfileBand.lean#L40)
* [`Space.Tidal.Shooting.Slow.Profile.separated`](../ThreeBody/SpatialProfileContrast.lean#L21)
* [`Space.Tidal.Shooting.Slow.Profile.compare_sq`](../ThreeBody/SpatialProfileContrast.lean#L30)
* [`Space.Tidal.Shooting.Slow.Profile.reverse_sq`](../ThreeBody/SpatialProfileContrast.lean#L34)
* [`Space.Tidal.Shooting.Slow.Profile.bias_positive`](../ThreeBody/SpatialProfileContrast.lean#L38)
* [`Space.Tidal.Shooting.Slow.Profile.bias_error`](../ThreeBody/SpatialProfileContrast.lean#L44)
* [`Space.Tidal.Shooting.Slow.Profile.bad_sequence`](../ThreeBody/SpatialProfileSubsequence.lean#L22)
* [`Space.Tidal.Shooting.Slow.Profile.band_late`](../ThreeBody/SpatialProfileSubsequence.lean#L36)
* [`Space.Tidal.Shooting.Slow.Profile.scaled_band`](../ThreeBody/SpatialProfileHigh.lean#L25)
* [`Space.Tidal.Shooting.Slow.Profile.no_outside`](../ThreeBody/SpatialProfileHigh.lean#L35)
* [`Space.Tidal.Shooting.Slow.Profile.low_inside`](../ThreeBody/SpatialProfileLow.lean#L24)
* [`Space.Tidal.Shooting.Slow.Profile.inside`](../ThreeBody/SpatialProfileLow.lean#L44)
* [`Space.Tidal.Shooting.Slow.Profile.segment`](../ThreeBody/SpatialProfileBounds.lean#L23)
* [`Space.Tidal.Shooting.Slow.Profile.ordered`](../ThreeBody/SpatialProfileBounds.lean#L36)
* [`Space.Tidal.Shooting.Slow.Profile.closed`](../ThreeBody/SpatialProfileVisits.lean#L23)
* [`Space.Tidal.Shooting.Slow.Profile.bands`](../ThreeBody/SpatialProfileVisits.lean#L39)

## First and last times

* [`Space.Tidal.Shooting.Slow.Profile.reaches`](../ThreeBody/SpatialProfileExtrema.lean#L21)
* [`Space.Tidal.Shooting.Slow.Profile.extrema`](../ThreeBody/SpatialProfileExtrema.lean#L38)
* [`Space.Tidal.Shooting.Slow.Profile.start_limit`](../ThreeBody/SpatialProfileContinuity.lean#L21)
* [`Space.Tidal.Shooting.Slow.Profile.finish_limit`](../ThreeBody/SpatialProfileContinuity.lean#L26)
* [`Space.Tidal.Shooting.Slow.Profile.choose_pair`](../ThreeBody/SpatialProfileContinuity.lean#L32)
* [`Space.Tidal.Shooting.Slow.Profile.short`](../ThreeBody/SpatialProfileContinuity.lean#L40)
* [`Space.Tidal.Shooting.Slow.Profile.bounds`](../ThreeBody/SpatialProfileFirst.lean#L25)
* [`Space.Tidal.Shooting.Slow.Profile.exists_times`](../ThreeBody/SpatialProfileFirst.lean#L35)
* [`Space.Tidal.Shooting.Slow.Profile.first_time`](../ThreeBody/SpatialProfileFirst.lean#L43)
* [`Space.Tidal.Shooting.Slow.Profile.last_time`](../ThreeBody/SpatialProfileLast.lean#L25)
* [`Space.Tidal.Shooting.Slow.Profile.ratio_times`](../ThreeBody/SpatialProfileLast.lean#L40)
* [`Space.Tidal.Shooting.Slow.Profile.quarter`](../ThreeBody/SpatialProfileQuarter.lean#L28)
* [`Space.Tidal.Shooting.Slow.Profile.relative_nearest`](../ThreeBody/SpatialProfileQuarter.lean#L45)

## Forecasts for the physical motions

* [`Space.Tidal.Shooting.Slow.Profile.realize`](../ThreeBody/SpatialProfileStatement.lean#L27)
* [`Space.Tidal.Shooting.Slow.Profile.identify`](../ThreeBody/SpatialProfileStatement.lean#L31)
* [`Space.Tidal.Shooting.Slow.Profile.family`](../ThreeBody/SpatialProfileStatement.lean#L37)
* [`Space.Tidal.Shooting.Slow.Profile.episode`](../ThreeBody/SpatialProfilePhysical.lean#L38)
* [`Space.Tidal.Shooting.Slow.Profile.observation`](../ThreeBody/SpatialProfilePhysical.lean#L50)
* [`Space.Tidal.Shooting.Slow.Profile.general`](../ThreeBody/SpatialProfileResults.lean#L38)
* [`Space.Tidal.Shooting.Slow.Profile.fixed_speed`](../ThreeBody/SpatialProfileResults.lean#L56)
* [`Space.Tidal.Shooting.Slow.Profile.fixed_energy`](../ThreeBody/SpatialProfileResults.lean#L59)
