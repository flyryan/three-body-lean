# How much does the size at launch determine?

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The statement and proof](FiniteRecord.md) give one finite derivative order for every ordinary launch, including motions that pass through binary collisions. The proof leaves the order unspecified.

## Analytic power coordinates at a stationary clock

* [`Space.Signal.inverse_at`](../ThreeBody/SpatialSignalRoot.lean#L17)
* [`Space.Signal.root_at`](../ThreeBody/SpatialSignalRoot.lean#L24)
* [`Space.Signal.vanishing_order`](../ThreeBody/SpatialSignalFactor.lean#L15)
* [`Space.Signal.normalized`](../ThreeBody/SpatialSignalFactor.lean#L39)
* [`Space.Signal.clock_map`](../ThreeBody/SpatialSignalBranch.lean#L15)
* [`Space.Signal.branched_of_clock`](../ThreeBody/SpatialSignalChart.lean#L14)
* [`Space.Signal.Branched.common`](../ThreeBody/SpatialSignalCommon.lean#L14)
* [`Space.Signal.translated`](../ThreeBody/SpatialSignalCommon.lean#L33)
* [`Space.Signal.Branched.identity`](../ThreeBody/SpatialSignalIdentity.lean#L14)
* [`Space.Signal.Branched.propagate`](../ThreeBody/SpatialSignalIdentity.lean#L28)

## Analytic records and equality of the maximal lifetimes

* [`Space.Signal.in_disk`](../ThreeBody/SpatialSignalSeries.lean#L19)
* [`Space.Signal.series_on_disk`](../ThreeBody/SpatialSignalSeries.lean#L22)
* [`Space.Signal.analytic_series`](../ThreeBody/SpatialSignalSeries.lean#L35)
* [`Space.Signal.stamp_analytic`](../ThreeBody/SpatialSignalProjection.lean#L15)
* [`Space.Signal.analytic_size`](../ThreeBody/SpatialSignalProjection.lean#L19)
* [`Space.Signal.analytic_position`](../ThreeBody/SpatialSignalProjection.lean#L24)
* [`Space.Signal.projected_analytic`](../ThreeBody/SpatialSignalProjection.lean#L29)
* [`Space.Signal.recording`](../ThreeBody/SpatialSignalMotion.lean#L18)
* [`Space.Signal.local_record`](../ThreeBody/SpatialSignalMotion.lean#L37)
* [`Space.Signal.inside_limit`](../ThreeBody/SpatialSignalLifetime.lean#L18)
* [`Space.Signal.boundary_limit`](../ThreeBody/SpatialSignalLifetime.lean#L22)
* [`Space.Signal.inclusion`](../ThreeBody/SpatialSignalLifetime.lean#L30)
* [`Space.Signal.same_interval`](../ThreeBody/SpatialSignalLifetime.lean#L45)
* [`Space.Signal.agree_overlap`](../ThreeBody/SpatialSignalOverlap.lean#L17)
* [`Space.Signal.complete_record`](../ThreeBody/SpatialSignalOverlap.lean#L27)

## Binary contacts and the seven kinds of final motion

* [`Space.Signal.change_rate`](../ThreeBody/SpatialSignalVirial.lean#L21)
* [`Space.Signal.curvature_equal`](../ThreeBody/SpatialSignalVirial.lean#L40)
* [`Space.Signal.singular_term`](../ThreeBody/SpatialSignalSpike.lean#L20)
* [`Space.Signal.spike`](../ThreeBody/SpatialSignalSpike.lean#L28)
* [`Space.Signal.bend_near`](../ThreeBody/SpatialSignalContact.lean#L23)
* [`Space.Signal.smooth_binding`](../ThreeBody/SpatialSignalContact.lean#L29)
* [`Space.Signal.contact_iff`](../ThreeBody/SpatialSignalContact.lean#L40)
* [`Space.Signal.same_contacts`](../ThreeBody/SpatialSignalContact.lean#L47)
* [`Space.Signal.same_outcome`](../ThreeBody/SpatialSignalOutcomes.lean#L31)
* [`Space.Signal.from_samples`](../ThreeBody/SpatialSignalOutcomes.lean#L45)

## How all ordinary derivatives determine a local record

* [`Space.Signal.SmoothAt.shift`](../ThreeBody/SpatialSignalFlat.lean#L18)
* [`Space.Signal.SmoothAt.first`](../ThreeBody/SpatialSignalFlat.lean#L22)
* [`Space.Signal.flat`](../ThreeBody/SpatialSignalFlat.lean#L25)
* [`Space.Signal.analytic_flat`](../ThreeBody/SpatialSignalJets.lean#L14)
* [`Space.Signal.from_jet`](../ThreeBody/SpatialSignalJets.lean#L31)

## A finite comparison by the ascending chain condition

* [`Space.Signal.finite_ideal`](../ThreeBody/SpatialSignalFinite.lean#L16)
* [`Space.Signal.finite_zero`](../ThreeBody/SpatialSignalFinite.lean#L33)
* [`Space.Signal.pullback`](../ThreeBody/SpatialSignalCompare.lean#L14)
* [`Space.Signal.compare_finitely`](../ThreeBody/SpatialSignalCompare.lean#L22)

## Polynomial observables under the Newtonian equations

* [`Space.Signal.generators_finite`](../ThreeBody/SpatialSignalFrame.lean#L42)
* [`Space.Signal.base`](../ThreeBody/SpatialSignalFrame.lean#L53)
* [`Space.Signal.coords`](../ThreeBody/SpatialSignalFrame.lean#L56)
* [`Space.Signal.Poly.const`](../ThreeBody/SpatialSignalClosure.lean#L16)
* [`Space.Signal.Poly.add`](../ThreeBody/SpatialSignalClosure.lean#L18)
* [`Space.Signal.Poly.sub`](../ThreeBody/SpatialSignalClosure.lean#L21)
* [`Space.Signal.Poly.neg`](../ThreeBody/SpatialSignalClosure.lean#L24)
* [`Space.Signal.Poly.mul`](../ThreeBody/SpatialSignalClosure.lean#L27)
* [`Space.Signal.Poly.pow`](../ThreeBody/SpatialSignalClosure.lean#L30)
* [`Space.Signal.Vec.add`](../ThreeBody/SpatialSignalClosure.lean#L33)
* [`Space.Signal.Vec.sub`](../ThreeBody/SpatialSignalClosure.lean#L36)
* [`Space.Signal.Vec.neg`](../ThreeBody/SpatialSignalClosure.lean#L39)
* [`Space.Signal.Vec.scale`](../ThreeBody/SpatialSignalClosure.lean#L42)
* [`Space.Signal.Vec.dot`](../ThreeBody/SpatialSignalClosure.lean#L45)
* [`Space.Signal.Vec.force`](../ThreeBody/SpatialSignalClosure.lean#L49)
* [`Space.Signal.Poly.m₁`](../ThreeBody/SpatialSignalInputs.lean#L15)
* [`Space.Signal.Poly.m₂`](../ThreeBody/SpatialSignalInputs.lean#L20)
* [`Space.Signal.Poly.m₃`](../ThreeBody/SpatialSignalInputs.lean#L25)
* [`Space.Signal.Poly.grav`](../ThreeBody/SpatialSignalInputs.lean#L30)
* [`Space.Signal.Poly.scale`](../ThreeBody/SpatialSignalInputs.lean#L35)
* [`Space.Signal.Poly.invAB`](../ThreeBody/SpatialSignalInputs.lean#L40)
* [`Space.Signal.Poly.invBC`](../ThreeBody/SpatialSignalInputs.lean#L45)
* [`Space.Signal.Poly.invAC`](../ThreeBody/SpatialSignalInputs.lean#L50)
* [`Space.Signal.Vec.qA`](../ThreeBody/SpatialSignalInputs.lean#L55)
* [`Space.Signal.Vec.qB`](../ThreeBody/SpatialSignalInputs.lean#L61)
* [`Space.Signal.Vec.qC`](../ThreeBody/SpatialSignalInputs.lean#L67)
* [`Space.Signal.Vec.vA`](../ThreeBody/SpatialSignalInputs.lean#L73)
* [`Space.Signal.Vec.vB`](../ThreeBody/SpatialSignalInputs.lean#L79)
* [`Space.Signal.Vec.vC`](../ThreeBody/SpatialSignalInputs.lean#L85)
* [`Space.Signal.positions_ab`](../ThreeBody/SpatialSignalForces.lean#L15)
* [`Space.Signal.positions_bc`](../ThreeBody/SpatialSignalForces.lean#L16)
* [`Space.Signal.positions_ac`](../ThreeBody/SpatialSignalForces.lean#L17)
* [`Space.Signal.signal`](../ThreeBody/SpatialSignalForces.lean#L19)
* [`Space.Signal.forceA`](../ThreeBody/SpatialSignalForces.lean#L26)
* [`Space.Signal.forceB`](../ThreeBody/SpatialSignalForces.lean#L30)
* [`Space.Signal.forceC`](../ThreeBody/SpatialSignalForces.lean#L34)
* [`Space.Signal.inverse_rate`](../ThreeBody/SpatialSignalRates.lean#L19)
* [`Space.Signal.projected`](../ThreeBody/SpatialSignalRates.lean#L28)
* [`Space.Signal.by_body`](../ThreeBody/SpatialSignalRates.lean#L32)
* [`Space.Signal.Closed.parameter`](../ThreeBody/SpatialSignalDifferentiate.lean#L25)
* [`Space.Signal.Closed.add`](../ThreeBody/SpatialSignalDifferentiate.lean#L28)
* [`Space.Signal.Closed.mul`](../ThreeBody/SpatialSignalDifferentiate.lean#L34)
* [`Space.Signal.closure`](../ThreeBody/SpatialSignalDifferentiate.lean#L41)
* [`Space.Signal.inverseAB`](../ThreeBody/SpatialSignalEquations.lean#L17)
* [`Space.Signal.inverseBC`](../ThreeBody/SpatialSignalEquations.lean#L23)
* [`Space.Signal.inverseAC`](../ThreeBody/SpatialSignalEquations.lean#L29)
* [`Space.Signal.generator_rate`](../ThreeBody/SpatialSignalEquations.lean#L36)
* [`Space.Signal.Poly.closed`](../ThreeBody/SpatialSignalEquations.lean#L59)

## One order for all ordinary launches in space

* [`Space.Signal.next_exists`](../ThreeBody/SpatialSignalSequence.lean#L22)
* [`Space.Signal.jet_step`](../ThreeBody/SpatialSignalSequence.lean#L30)
* [`Space.Signal.regular_near`](../ThreeBody/SpatialSignalSequence.lean#L33)
* [`Space.Signal.derivative_near`](../ThreeBody/SpatialSignalSequence.lean#L41)
* [`Space.Signal.smooth_record`](../ThreeBody/SpatialSignalSequence.lean#L54)
* [`Space.Signal.all_jets`](../ThreeBody/SpatialSignalRecord.lean#L19)
* [`Space.Signal.SameRecord.derivatives`](../ThreeBody/SpatialSignalRecord.lean#L25)
* [`Space.Signal.finite_record`](../ThreeBody/SpatialSignalRecord.lean#L36)
* [`Space.Signal.at_launch`](../ThreeBody/SpatialSignalLaunch.lean#L20)
* [`Space.Signal.finite_launch`](../ThreeBody/SpatialSignalLaunch.lean#L28)
* [`Space.Signal.finite_inputs`](../ThreeBody/SpatialSignalLaunch.lean#L43)
