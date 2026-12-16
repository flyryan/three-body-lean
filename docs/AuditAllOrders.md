# One finite comparison at any time

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Equality of complete size graphs and which measurement lists gravity can produce](AllOrders.md). The same finite order works at ordinary times and at binary collisions. It need not distinguish the underlying orbits.

## An exact arithmetic recurrence for arbitrary collision orders

* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.rat_ok`](../ThreeBody/SpaceFlyoutCoulombImpactProgEngine.lean#L140)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.quotient_real`](../ThreeBody/SpaceFlyoutCoulombImpactProgTable.lean#L62)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.total_real`](../ThreeBody/SpaceFlyoutCoulombImpactProgTable.lean#L74)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.lag_real`](../ThreeBody/SpaceFlyoutCoulombImpactProgTable.lean#L82)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.middle_real`](../ThreeBody/SpaceFlyoutCoulombImpactProgTable.lean#L86)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.adjust_real`](../ThreeBody/SpaceFlyoutCoulombImpactProgTable.lean#L91)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.divide`](../ThreeBody/SpaceFlyoutCoulombImpactProgSim.lean#L54)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.sum`](../ThreeBody/SpaceFlyoutCoulombImpactProgSim.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.back`](../ThreeBody/SpaceFlyoutCoulombImpactProgSim.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.mix`](../ThreeBody/SpaceFlyoutCoulombImpactProgSim.lean#L78)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.correction`](../ThreeBody/SpaceFlyoutCoulombImpactProgSim.lean#L84)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.seed_sim`](../ThreeBody/SpaceFlyoutCoulombImpactProgStep.lean#L163)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.choose`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_source`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L57)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_primary`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L90)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_mixed`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L115)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_completeSides`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L144)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgAgree.lean#L166)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.size`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L64)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.start`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L69)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.past`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.present`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L77)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.prefix_book`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L88)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_batch`](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean#L104)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.origin`](../ThreeBody/SpaceFlyoutCoulombImpactProgSource.lean#L57)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.initial_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgSource.lean#L62)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.primary_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgMatch.lean#L40)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.cross_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgMatch.lean#L56)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.final_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgMatch.lean#L80)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.actual_step`](../ThreeBody/SpaceFlyoutCoulombImpactProgMatch.lean#L87)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.equality`](../ThreeBody/SpaceFlyoutCoulombImpactProgReconstruct.lean#L43)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.separate`](../ThreeBody/SpaceFlyoutCoulombImpactProgReconstruct.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.book_eq`](../ThreeBody/SpaceFlyoutCoulombImpactProgReconstruct.lean#L58)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.value_eq`](../ThreeBody/SpaceFlyoutCoulombImpactProgReconstruct.lean#L77)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.center`](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L37)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.physical`](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.ledger`](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L54)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.reads_rat`](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L65)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.rational`](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L71)

## Time reflection at contact from a stationary outer projection

* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Flat.delayed`](../ThreeBody/SpaceFlyoutCoulombImpactProgParity.lean#L44)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Flat.convolution_zero`](../ThreeBody/SpaceFlyoutCoulombImpactProgParity.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.Flat.adjust_zero`](../ThreeBody/SpaceFlyoutCoulombImpactProgParity.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.step_zero`](../ThreeBody/SpaceFlyoutCoulombImpactProgStationary.lean#L38)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.zero_layers`](../ThreeBody/SpaceFlyoutCoulombImpactProgStationary.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Program.stationary`](../ThreeBody/SpaceFlyoutCoulombImpactProgStationary.lean#L82)

## Every prescribed set of coefficients

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Launch.whole`](../ThreeBody/SpatialAllRowsEncoding.lean#L58)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.describe_all`](../ThreeBody/SpatialAllRowsEncoding.lean#L64)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.encode`](../ThreeBody/SpatialAllRowsEncoding.lean#L77)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Possible.low`](../ThreeBody/SpatialAllRowsEncoding.lean#L84)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Possible.batch`](../ThreeBody/SpatialAllRowsEncoding.lean#L90)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.of_measurements`](../ThreeBody/SpatialAllRowsFits.lean#L59)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Fits.launch`](../ThreeBody/SpatialAllRowsFits.lean#L65)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Fits.produces`](../ThreeBody/SpatialAllRowsFits.lean#L79)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Produces.fits`](../ThreeBody/SpatialAllRowsFits.lean#L86)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.all_orders`](../ThreeBody/SpatialAllRowsFits.lean#L90)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.check_iff`](../ThreeBody/SpatialAllRowsFits.lean#L102)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.batch_criterion`](../ThreeBody/SpatialAllRowsFits.lean#L109)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.previous`](../ThreeBody/SpatialAllRowsFits.lean#L113)

## Polynomial comparison and consistent infinite lists

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Formula.simulate`](../ThreeBody/SpatialAllRowsFormula.lean#L69)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Formula.left`](../ThreeBody/SpatialAllRowsFormula.lean#L87)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Formula.right`](../ThreeBody/SpatialAllRowsFormula.lean#L91)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Formula.evaluate`](../ThreeBody/SpatialAllRowsFormula.lean#L97)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.finite_test`](../ThreeBody/SpatialAllRowsFinite.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.finite_prefix`](../ThreeBody/SpatialAllRowsFinite.lean#L69)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.smooth_zero`](../ThreeBody/SpatialAllRowsGlobal.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.branched_zero`](../ThreeBody/SpatialAllRowsGlobal.lean#L56)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.near_zero`](../ThreeBody/SpatialAllRowsGlobal.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.complete`](../ThreeBody/SpatialAllRowsGlobal.lean#L65)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.bound`](../ThreeBody/SpatialAllRowsGlobal.lean#L83)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.consistency`](../ThreeBody/SpatialAllRowsConsistent.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.every_prefix`](../ThreeBody/SpatialAllRowsConsistent.lean#L65)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.common_motion`](../ThreeBody/SpatialAllRowsConsistent.lean#L69)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.obstruction`](../ThreeBody/SpatialAllRowsConsistent.lean#L85)

## One clock order for every time

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Ordinary.quotient`](../ThreeBody/SpatialAllRowsOrdinary.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.ordinary_order`](../ThreeBody/SpatialAllRowsUniform.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Universal.contact`](../ThreeBody/SpatialAllRowsUniform.lean#L70)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.universal`](../ThreeBody/SpatialAllRowsUniform.lean#L72)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Controls.lower`](../ThreeBody/SpatialAllRowsLeast.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Controls.twenty`](../ThreeBody/SpatialAllRowsLeast.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Controls.increase`](../ThreeBody/SpatialAllRowsLeast.lean#L56)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Universal.increase`](../ThreeBody/SpatialAllRowsLeast.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.least`](../ThreeBody/SpatialAllRowsLeast.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Controls.orbit`](../ThreeBody/SpatialAllRowsLeast.lean#L76)

## Extending a prefix and computing a complete example

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.false_extension`](../ThreeBody/SpatialAllRowsExtension.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.odd_zero`](../ThreeBody/SpatialAllRowsExtension.lean#L75)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.tilted_odd`](../ThreeBody/SpatialAllRowsExtension.lean#L79)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Example.possible`](../ThreeBody/SpatialAllRowsExample.lean#L58)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Example.scale`](../ThreeBody/SpatialAllRowsExample.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Example.certified`](../ThreeBody/SpatialAllRowsExample.lean#L65)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Example.exact_record`](../ThreeBody/SpatialAllRowsExample.lean#L90)
