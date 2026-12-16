# One collision of unequal partners

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[One collision](AxialContact.md) determines the full motion and masses under explicit geometric, slope, sign and mass conditions. The [paired examples](AxialContact.md#why-the-eighth-reading-matters) have identical first seven readings and different eighth readings.

## Algebra of the signed eighth quantity

* [`Space.Tidal.LongRange.Impact.Axial.share_pos`](../ThreeBody/SpatialAxialScale.lean#L40)
* [`Space.Tidal.LongRange.Impact.Axial.weight_pos`](../ThreeBody/SpatialAxialScale.lean#L43)
* [`Space.Tidal.LongRange.Impact.Axial.imbalance_sq`](../ThreeBody/SpatialAxialScale.lean#L45)
* [`Space.Tidal.LongRange.Impact.Axial.invariant`](../ThreeBody/SpatialAxialScale.lean#L49)
* [`Space.Tidal.LongRange.Impact.Axial.size_code`](../ThreeBody/SpatialAxialScale.lean#L56)
* [`Space.Tidal.LongRange.Impact.Axial.small_pair`](../ThreeBody/SpatialAxialScale.lean#L61)
* [`Space.Tidal.LongRange.Impact.Axial.passage`](../ThreeBody/SpatialAxialScale.lean#L78)
* [`Space.Tidal.LongRange.Impact.Axial.cosine_sq`](../ThreeBody/SpatialAxialDirection.lean#L34)
* [`Space.Tidal.LongRange.Impact.Axial.odd_axis`](../ThreeBody/SpatialAxialDirection.lean#L37)
* [`Space.Tidal.LongRange.Impact.Axial.weight_eq`](../ThreeBody/SpatialAxialDirection.lean#L43)
* [`Space.Tidal.LongRange.Impact.Axial.signed_eq`](../ThreeBody/SpatialAxialDirection.lean#L57)
* [`Space.Tidal.LongRange.Impact.Site.measured_curvature`](../ThreeBody/SpatialAxialCurvature.lean#L30)
* [`Space.Tidal.LongRange.Impact.Eight.direction_data`](../ThreeBody/SpatialAxialCurvature.lean#L41)

## Two sufficient tests on the three masses

* [`Space.Tidal.LongRange.Impact.Axial.endpoint_nonneg`](../ThreeBody/SpatialAxialPolynomial.lean#L171)
* [`Space.Tidal.LongRange.Impact.Axial.expansion`](../ThreeBody/SpatialAxialGain.lean#L36)
* [`Space.Tidal.LongRange.Impact.Axial.gain_nonneg`](../ThreeBody/SpatialAxialGain.lean#L38)
* [`Space.Tidal.LongRange.Impact.Axial.safe_limit`](../ThreeBody/SpatialAxialGain.lean#L45)
* [`Space.Tidal.LongRange.Impact.Axial.safe_mono`](../ThreeBody/SpatialAxialGain.lean#L52)
* [`Space.Tidal.LongRange.Impact.Axial.safe_of_small`](../ThreeBody/SpatialAxialGain.lean#L69)
* [`Space.Tidal.LongRange.Impact.Axial.failure`](../ThreeBody/SpatialAxialGain.lean#L74)
* [`Space.Tidal.LongRange.Impact.Axial.share_transform`](../ThreeBody/SpatialAxialSwitch.lean#L35)
* [`Space.Tidal.LongRange.Impact.Axial.loss`](../ThreeBody/SpatialAxialSwitch.lean#L56)
* [`Space.Tidal.LongRange.Impact.Axial.signed_loss`](../ThreeBody/SpatialAxialSwitch.lean#L62)
* [`Space.Tidal.LongRange.Impact.Axial.gain_bound`](../ThreeBody/SpatialAxialSwitch.lean#L70)
* [`Space.Tidal.LongRange.Impact.Axial.ratio_test`](../ThreeBody/SpatialAxialTest.lean#L36)
* [`Space.Tidal.LongRange.Impact.Axial.share_test`](../ThreeBody/SpatialAxialTest.lean#L39)
* [`Space.Tidal.LongRange.Impact.Axial.comparable`](../ThreeBody/SpatialAxialTest.lean#L49)
* [`Space.Tidal.LongRange.Impact.Axial.broad`](../ThreeBody/SpatialAxialTest.lean#L56)
* [`Space.Tidal.LongRange.Impact.Axial.separates`](../ThreeBody/SpatialAxialTest.lean#L65)
* [`Space.Tidal.LongRange.Impact.Axial.gain_formula`](../ThreeBody/SpatialAxialRatio.lean#L35)
* [`Space.Tidal.LongRange.Impact.Axial.true_size`](../ThreeBody/SpatialAxialRatio.lean#L58)
* [`Space.Tidal.LongRange.Impact.Axial.ratio_unique`](../ThreeBody/SpatialAxialRatio.lean#L66)

## One axial contact fixes the full motion and the mass list

* [`Space.Tidal.LongRange.Impact.AxialEvent.mass_list`](../ThreeBody/SpatialAxialMeasure.lean#L47)
* [`Space.Tidal.LongRange.Impact.AxialEvent.off`](../ThreeBody/SpatialAxialResolve.lean#L37)
* [`Space.Tidal.LongRange.Impact.AxialEvent.aligned`](../ThreeBody/SpatialAxialResolve.lean#L44)
* [`Space.Tidal.LongRange.Impact.AxialEvent.compare_pair`](../ThreeBody/SpatialAxialResolve.lean#L59)
* [`Space.Tidal.LongRange.Impact.AxialEvent.link`](../ThreeBody/SpatialAxialResolve.lean#L81)
* [`Space.Tidal.LongRange.Impact.AxialEvent.start`](../ThreeBody/SpatialAxialEvent.lean#L41)
* [`Space.Tidal.LongRange.Impact.AxialEvent.orbit`](../ThreeBody/SpatialAxialEvent.lean#L50)
* [`Space.Tidal.LongRange.Impact.AxialEvent.alone`](../ThreeBody/SpatialAxialEvent.lean#L57)
* [`Space.Tidal.LongRange.Impact.EightAlone.identified`](../ThreeBody/SpatialAxialEvent.lean#L68)

## Three distinct masses and an observation window from time zero

* [`Space.Tidal.LongRange.Impact.inline_moment`](../ThreeBody/SpatialAxialLine.lean#L35)
* [`Space.Tidal.LongRange.Impact.inline_zero`](../ThreeBody/SpatialAxialLine.lean#L41)
* [`Space.Tidal.LongRange.Impact.line_event`](../ThreeBody/SpatialAxialLine.lean#L48)
* [`Space.Tidal.LongRange.Impact.line_eight`](../ThreeBody/SpatialAxialLine.lean#L63)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.ordinary`](../ThreeBody/SpatialAxialExample.lean#L42)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.aligned`](../ThreeBody/SpatialAxialExample.lean#L46)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.energy`](../ThreeBody/SpatialAxialExample.lean#L49)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.offset_pos`](../ThreeBody/SpatialAxialExample.lean#L53)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.offset_vel`](../ThreeBody/SpatialAxialExample.lean#L57)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.start`](../ThreeBody/SpatialAxialExample.lean#L61)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.certified`](../ThreeBody/SpatialAxialExample.lean#L73)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.eligible`](../ThreeBody/SpatialAxialExample.lean#L80)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.future`](../ThreeBody/SpatialAxialExample.lean#L82)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.distance`](../ThreeBody/SpatialAxialWindow.lean#L36)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.window`](../ThreeBody/SpatialAxialWindow.lean#L49)
* [`Space.Tidal.LongRange.Impact.Axial.Trial.eight_example`](../ThreeBody/SpatialAxialWindow.lean#L63)

## Prescribing an arbitrary first binary contact in space

* [`Space.Tidal.LongRange.Impact.Fork.shifted_puncture`](../ThreeBody/SpatialRayShift.lean#L35)
* [`Space.Tidal.LongRange.Impact.Fork.shifted_crossing`](../ThreeBody/SpatialRayShift.lean#L42)
* [`Space.Tidal.LongRange.Impact.Fork.shifted_laws`](../ThreeBody/SpatialRayShift.lean#L48)
* [`Space.Tidal.LongRange.Impact.Fork.shift`](../ThreeBody/SpatialRayShift.lean#L62)
* [`Space.Tidal.LongRange.Impact.Fork.date`](../ThreeBody/SpatialRayShift.lean#L68)
* [`Space.Tidal.LongRange.Impact.Fork.prescribe`](../ThreeBody/SpatialRayPrescribe.lean#L34)
* [`Space.Tidal.LongRange.Impact.Fork.before`](../ThreeBody/SpatialRayPrescribe.lean#L51)
* [`Space.Tidal.LongRange.Impact.Fork.transport`](../ThreeBody/SpatialRayRealization.lean#L34)
* [`Space.Tidal.LongRange.Impact.Fork.realize`](../ThreeBody/SpatialRayRealization.lean#L54)
* [`Space.Tidal.LongRange.Impact.Fork.reading`](../ThreeBody/SpatialRayRead.lean#L51)
* [`Space.Tidal.LongRange.Impact.Fork.extra_unique`](../ThreeBody/SpatialRayRead.lean#L67)
* [`Space.Tidal.LongRange.Impact.Fork.first_reading`](../ThreeBody/SpatialRayRead.lean#L71)

## First encounters that agree through seven measurements and disagree on the eighth

* [`Space.Tidal.LongRange.Impact.Fork.even_part`](../ThreeBody/SpatialRayOpposite.lean#L34)
* [`Space.Tidal.LongRange.Impact.Fork.no_eighth`](../ThreeBody/SpatialRayOpposite.lean#L40)
* [`Space.Tidal.LongRange.Impact.Fork.ambiguity`](../ThreeBody/SpatialRayOpposite.lean#L52)
* [`Space.Tidal.LongRange.Impact.Fork.invariant`](../ThreeBody/SpatialRayInline.lean#L38)
* [`Space.Tidal.LongRange.Impact.Fork.inline_contact`](../ThreeBody/SpatialRayInline.lean#L60)
* [`Space.Tidal.LongRange.Impact.Fork.inline_velocity`](../ThreeBody/SpatialRayInline.lean#L80)
* [`Space.Tidal.LongRange.Impact.Fork.on_line`](../ThreeBody/SpatialRayCollinear.lean#L38)
* [`Space.Tidal.LongRange.Impact.Fork.recurrence`](../ThreeBody/SpatialRayCollinear.lean#L57)
* [`Space.Tidal.LongRange.Impact.Fork.margin`](../ThreeBody/SpatialRayEscape.lean#L43)
* [`Space.Tidal.LongRange.Impact.Fork.radicand`](../ThreeBody/SpatialRayEscape.lean#L46)
* [`Space.Tidal.LongRange.Impact.Fork.barrier`](../ThreeBody/SpatialRayEscape.lean#L51)
* [`Space.Tidal.LongRange.Impact.Fork.event_at_border`](../ThreeBody/SpatialRayEscape.lean#L75)
* [`Space.Tidal.LongRange.Impact.Fork.provide`](../ThreeBody/SpatialRaySharp.lean#L51)
* [`Space.Tidal.LongRange.Impact.Fork.seven_short`](../ThreeBody/SpatialRaySharp.lean#L67)
