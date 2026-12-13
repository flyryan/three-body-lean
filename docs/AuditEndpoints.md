# An exact decision at the negative-energy deadline

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[What the answer means](RadialTime.md#testing-rational-inputs) · [Run it on a starting state](../checks/README.md#testing-the-collapse-time)

## The acceleration and velocity tests

* [`Exact.Parameters.bary_cast`](../ThreeBody/SpatialForceRadicals.lean#L19)
* [`Exact.Parameters.point_scale`](../ThreeBody/SpatialForceRadicals.lean#L24)
* [`Exact.Parameters.one_term`](../ThreeBody/SpatialForceRadicals.lean#L40)
* [`Exact.Parameters.norm_nonneg_rat`](../ThreeBody/SpatialForceRadicals.lean#L50)
* [`Exact.Parameters.component_iff`](../ThreeBody/SpatialForceComponent.lean#L13)
* [`Exact.Parameters.balanced_iff`](../ThreeBody/SpatialForceComponent.lean#L35)
* [`Exact.Parameters.l_point`](../ThreeBody/SpatialForceLines.lean#L20)
* [`Exact.Parameters.r_point`](../ThreeBody/SpatialForceLines.lean#L23)
* [`Exact.Parameters.f_point`](../ThreeBody/SpatialForceLines.lean#L26)
* [`Exact.Parameters.first_force`](../ThreeBody/SpatialForceLines.lean#L29)
* [`Exact.Parameters.second_force`](../ThreeBody/SpatialForceLines.lean#L38)
* [`Exact.Parameters.third_force`](../ThreeBody/SpatialForceLines.lean#L47)
* [`Exact.Parameters.central_vector`](../ThreeBody/SpatialCentralCheck.lean#L13)
* [`Exact.Parameters.force_scale`](../ThreeBody/SpatialCentralCheck.lean#L22)
* [`Exact.Parameters.central_iff`](../ThreeBody/SpatialCentralCheck.lean#L28)
* [`Exact.Parameters.radial_equation`](../ThreeBody/SpatialRadialCheck.lean#L13)
* [`Exact.Parameters.centered_velocity`](../ThreeBody/SpatialRadialCheck.lean#L21)
* [`Exact.Parameters.atBound_iff`](../ThreeBody/SpatialRadialCheck.lean#L41)

## The verdict and two flights with a shared deadline

* [`Space.Enclosures.Problem.energy_sign`](../ThreeBody/SpatialRadialVerdict.lean#L31)
* [`Space.Enclosures.Problem.alignment_sign`](../ThreeBody/SpatialRadialVerdict.lean#L36)
* [`Space.Enclosures.Problem.boundTest_spec`](../ThreeBody/SpatialRadialVerdict.lean#L42)
* [`Space.Enclosures.Problem.boundTest_domain`](../ThreeBody/SpatialRadialVerdict.lean#L55)
* [`Space.Enclosures.Twins.validA`](../ThreeBody/SpatialEndpointInputs.lean#L21)
* [`Space.Enclosures.Twins.validB`](../ThreeBody/SpatialEndpointInputs.lean#L22)
* [`Space.Enclosures.Twins.sameA`](../ThreeBody/SpatialEndpointInputs.lean#L30)
* [`Space.Enclosures.Twins.sameB`](../ThreeBody/SpatialEndpointInputs.lean#L35)
* [`Space.Enclosures.Twins.shared_values`](../ThreeBody/SpatialEndpointTwins.lean#L17)
* [`Space.Enclosures.Twins.zero_spin`](../ThreeBody/SpatialEndpointTwins.lean#L36)
* [`Space.Enclosures.Twins.different_futures`](../ThreeBody/SpatialEndpointTwins.lean#L39)

## An exact interval and a small change to one coordinate

* [`Space.Enclosures.TestWindow.data`](../ThreeBody/SpatialEndpointLine.lean#L17)
* [`Space.Enclosures.TestWindow.values`](../ThreeBody/SpatialEndpointLine.lean#L27)
* [`Space.Enclosures.TestWindow.times`](../ThreeBody/SpatialEndpointLine.lean#L52)
* [`Space.Enclosures.TestWindow.longer`](../ThreeBody/SpatialEndpointLine.lean#L63)
* [`Space.Enclosures.Tilt.leftValid`](../ThreeBody/SpatialEndpointTilt.lean#L20)
* [`Space.Enclosures.Tilt.rightValid`](../ThreeBody/SpatialEndpointTilt.lean#L21)
* [`Space.Enclosures.Tilt.left`](../ThreeBody/SpatialEndpointTilt.lean#L24)
* [`Space.Enclosures.Tilt.right`](../ThreeBody/SpatialEndpointTilt.lean#L29)
* [`Space.Enclosures.Tilt.continues`](../ThreeBody/SpatialEndpointTilt.lean#L35)
