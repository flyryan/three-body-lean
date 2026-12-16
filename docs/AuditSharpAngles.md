# How many derivatives are necessary?

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Sharp orders at one binary collision](SharpAngles.md). With energy and angular momentum magnitude known, a changing squared cosine requires order 17 in general. Order 15 suffices if the squared cosine is at least one third. At fixed masses with equal colliding partners, energy needs 12 or 14 depending on the third mass, and the orbit needs 16.

## Measuring total energy when the two colliding masses are equal

* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.near`](../ThreeBody/SpaceFlyoutCoulombImpactEnergySigns.lean#L39)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.impossible`](../ThreeBody/SpaceFlyoutCoulombImpactEnergySigns.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.resolve`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyRows.lean#L39)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.energy`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyPhysical.lean#L38)
* [`Space.Tidal.LongRange.Impact.Jet.pair_base`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyOrbit.lean#L37)
* [`Space.Tidal.LongRange.Impact.Jet.equal_pair_energy`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyOrbit.lean#L55)
* [`Space.Tidal.LongRange.Impact.Jet.equal_pair_twelve`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyOrbit.lean#L63)
* [`Space.Tidal.LongRange.Impact.equal_pair_orbit`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyOrbit.lean#L73)

## Twelve or fourteen derivatives depending on the third mass

* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.pole_length`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.ray_unit`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.speed_sq`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L53)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.dot`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L56)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.side`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L57)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.normal`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L58)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.nonzero`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyDirections.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.produce`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyProduce.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.at_stage`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyProduce.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.lower`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyTie.lean#L39)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.last`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyTie.lean#L62)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.shifted`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyTie.lean#L77)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.difference`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyTie.lean#L81)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.build`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyBuild.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.insufficient`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.eleven`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.thirteen`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L59)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.sharp`](../ThreeBody/SpaceFlyoutCoulombImpactEnergyThreshold.lean#L81)

## A tie through 16 for any prescribed energy and size slope

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Z_sq`](../ThreeBody/SpatialSplitNumbers.lean#L59)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.W_sq`](../ThreeBody/SpatialSplitNumbers.lean#L63)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.K_sq`](../ThreeBody/SpatialSplitNumbers.lean#L67)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.H_pos`](../ThreeBody/SpatialSplitNumbers.lean#L71)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.L_pos`](../ThreeBody/SpatialSplitNumbers.lean#L76)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.band`](../ThreeBody/SpatialSplitNumbers.lean#L81)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.H_small`](../ThreeBody/SpatialSplitExist.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.H_zero`](../ThreeBody/SpatialSplitExist.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.first_possible`](../ThreeBody/SpatialSplitExist.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.next_possible`](../ThreeBody/SpatialSplitExist.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Z_cube`](../ThreeBody/SpatialSplitLow.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Z_four`](../ThreeBody/SpatialSplitLow.lean#L46)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Z_six`](../ThreeBody/SpatialSplitLow.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Z_eight`](../ThreeBody/SpatialSplitLow.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.W_cube`](../ThreeBody/SpatialSplitLow.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read10`](../ThreeBody/SpatialSplitLow.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read12`](../ThreeBody/SpatialSplitLow.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read13`](../ThreeBody/SpatialSplitLow.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read14`](../ThreeBody/SpatialSplitLow.lean#L67)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read15`](../ThreeBody/SpatialSplitLow.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.read16`](../ThreeBody/SpatialSplitHigh.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.delta`](../ThreeBody/SpatialSplitHigh.lean#L54)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.agree`](../ThreeBody/SpatialSplitHigh.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.split`](../ThreeBody/SpatialSplitHigh.lean#L67)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.slope`](../ThreeBody/SpatialSplitFlight.lean#L61)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.decisive`](../ThreeBody/SpatialSplitFlight.lean#L68)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.compare_ratios`](../ThreeBody/SpatialSplitFlight.lean#L76)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.together`](../ThreeBody/SpatialSplitRecord.lean#L45)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.realize`](../ThreeBody/SpatialSplitRecord.lean#L85)

## The least order for a changing squared cosine

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Witness.angle`](../ThreeBody/SpatialSplitFree.lean#L47)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.any_energy`](../ThreeBody/SpatialSplitFree.lean#L55)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.Witness.free`](../ThreeBody/SpatialSplitFree.lean#L72)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.graph_only`](../ThreeBody/SpatialSplitFree.lean#L80)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.sharp`](../ThreeBody/SpatialSplitSharp.lean#L51)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.TurningRay.sharp_free`](../ThreeBody/SpatialSplitSharp.lean#L69)

## The least order for squared cosine above one third

* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.ScaleFor.launch`](../ThreeBody/SpatialSplitTests.lean#L43)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Describes.rows`](../ThreeBody/SpatialSplitTests.lean#L54)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Describes.tests`](../ThreeBody/SpatialSplitTests.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.unit_scale`](../ThreeBody/SpatialSplitUnit.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.unit_possible`](../ThreeBody/SpatialSplitUnit.lean#L52)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.unequal_shift`](../ThreeBody/SpatialSplitUnit.lean#L63)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.sq`](../ThreeBody/SpatialSplitCross.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.positive`](../ThreeBody/SpatialSplitCross.lean#L49)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.cube`](../ThreeBody/SpatialSplitCross.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.possible`](../ThreeBody/SpatialSplitCross.lean#L57)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.read12`](../ThreeBody/SpatialSplitCross.lean#L66)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.read14`](../ThreeBody/SpatialSplitCross.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.agree`](../ThreeBody/SpatialSplitCross.lean#L80)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.delta`](../ThreeBody/SpatialSplitCross.lean#L87)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.change`](../ThreeBody/SpatialSplitCross.lean#L95)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.active_plus`](../ThreeBody/SpatialSplitOpposed.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.active_minus`](../ThreeBody/SpatialSplitOpposed.lean#L58)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.compare`](../ThreeBody/SpatialSplitOpposed.lean#L83)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.two`](../ThreeBody/SpatialSplitFifteen.lean#L48)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.any_energy`](../ThreeBody/SpatialSplitFifteen.lean#L60)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.Active.unique`](../ThreeBody/SpatialSplitFifteen.lean#L73)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.sharp`](../ThreeBody/SpatialSplitFifteen.lean#L80)
* [`Space.Tidal.LongRange.Impact.ContactSeries.Lift.Crossing.sharp_free`](../ThreeBody/SpatialSplitFifteen.lean#L95)

## Sharp determination of the whole orbit without supplying energy

* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.orbit_sharp`](../ThreeBody/SpatialSplitEqual.lean#L50)
* [`Space.Tidal.LongRange.Impact.ContactSeries.PairEnergy.both`](../ThreeBody/SpatialSplitEqual.lean#L67)
