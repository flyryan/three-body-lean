# Twenty-seven encounters through time 49

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Results and scope](LongRun.md) · [Reproduce both longer runs](../checks/README.md#checking-the-longer-trajectories)

## Bounding the remaining acceleration error by an integer calculation

* [`Space.Newton.Swift.up_le`](../ThreeBody/SpaceNewtonSwiftFee.lean#L24)
* [`Space.Newton.Swift.low_up`](../ThreeBody/SpaceNewtonSwiftFee.lean#L28)
* [`Space.Newton.Swift.up_zero`](../ThreeBody/SpaceNewtonSwiftFee.lean#L30)
* [`Space.Newton.Swift.fee_head`](../ThreeBody/SpaceNewtonSwiftFee.lean#L38)
* [`Space.Newton.Swift.fee_shift`](../ThreeBody/SpaceNewtonSwiftFee.lean#L42)
* [`Space.Newton.Swift.fee_times`](../ThreeBody/SpaceNewtonSwiftFee.lean#L50)
* [`Space.Newton.Swift.fee_plus`](../ThreeBody/SpaceNewtonSwiftFee.lean#L61)
* [`Space.Newton.Swift.fee_product`](../ThreeBody/SpaceNewtonSwiftFee.lean#L73)
* [`Space.Newton.Swift.eval_head`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L21)
* [`Space.Newton.Swift.same_head`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L25)
* [`Space.Newton.Swift.fee_congr`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L37)
* [`Space.Newton.Swift.theta_eval`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L63)
* [`Space.Newton.Swift.fee_theta`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L72)
* [`Space.Newton.Swift.reconstruct`](../ThreeBody/SpaceNewtonSwiftTerms.lean#L86)
* [`Space.Newton.Swift.residual_value`](../ThreeBody/SpaceNewtonSwiftCap.lean#L34)
* [`Space.Newton.Swift.residual_head`](../ThreeBody/SpaceNewtonSwiftCap.lean#L40)
* [`Space.Newton.Swift.derivative_identity`](../ThreeBody/SpaceNewtonSwiftCap.lean#L47)
* [`Space.Newton.Swift.cost_le_cap`](../ThreeBody/SpaceNewtonSwiftCap.lean#L58)
* [`Space.Newton.Swift.total_le`](../ThreeBody/SpaceNewtonSwiftCheck.lean#L29)
* [`Space.Newton.Swift.charge_le`](../ThreeBody/SpaceNewtonSwiftCheck.lean#L41)
* [`Space.Newton.Swift.check_ok`](../ThreeBody/SpaceNewtonSwiftCheck.lean#L54)
* [`Space.Newton.Swift.walk_ok`](../ThreeBody/SpaceNewtonSwiftCheck.lean#L63)
* [`Space.Newton.Swift.verify_ok`](../ThreeBody/SpaceNewtonSwiftVerify.lean#L33)
* [`Space.Newton.Swift.physical`](../ThreeBody/SpaceNewtonSwiftVerify.lean#L44)

## Testing one polynomial step at a time

* [`Space.Newton.Scan.consume_ok`](../ThreeBody/SpaceNewtonScanStep.lean#L64)
* [`Space.Newton.Scan.gate_step`](../ThreeBody/SpaceNewtonScanFold.lean#L33)
* [`Space.Newton.Scan.step_ok`](../ThreeBody/SpaceNewtonScanFold.lean#L43)
* [`Space.Newton.Scan.fold_ok`](../ThreeBody/SpaceNewtonScanFold.lean#L60)
* [`Space.Newton.Scan.Done.verified`](../ThreeBody/SpaceNewtonScanProof.lean#L26)
* [`Space.Newton.Scan.accept_ok`](../ThreeBody/SpaceNewtonScanProof.lean#L44)
* [`Space.Newton.Scan.physical`](../ThreeBody/SpaceNewtonScanProof.lean#L59)

## Fixed proposals and two ways to check the longer flights

* [`Space.Newton.Extended.passes`](../ThreeBody/SpatialLongAccept.lean#L28)
* [`Space.Newton.Extended.time24_size`](../ThreeBody/SpatialThirteen.lean#L32)
* [`Space.Newton.Extended.order`](../ThreeBody/SpatialThirteen.lean#L34)
* [`Space.Newton.Extended.time49_size`](../ThreeBody/SpatialTwentySeven.lean#L45)
* [`Space.Newton.Extended.labels49`](../ThreeBody/SpatialTwentySeven.lean#L47)
* [`Space.Newton.Extended.repeated`](../ThreeBody/SpatialTwentySeven.lean#L52)
* [`Space.Newton.Extended.full`](../ThreeBody/SpatialLongScan.lean#L25)
* [`Space.Newton.Extended.fine`](../ThreeBody/SpatialLongScan.lean#L36)
* [`Space.Newton.Extended.streamed_ok`](../ThreeBody/SpatialLongScan.lean#L45)

## Distinct minima, visits and the closest approach on a closed interval

* [`Space.Newton.Extended.turns_eq`](../ThreeBody/SpatialTurnCounts.lean#L22)
* [`Space.Newton.Extended.turns_card`](../ThreeBody/SpatialTurnCounts.lean#L28)
* [`Space.Newton.Extended.turns_times`](../ThreeBody/SpatialTurnCounts.lean#L34)
* [`Space.Newton.Extended.closestOn`](../ThreeBody/SpatialGlobalClosest.lean#L28)
* [`Space.Newton.Extended.Passed.result`](../ThreeBody/SpatialLongResult.lean#L35)
* [`Space.Newton.Extended.Passed.unique`](../ThreeBody/SpatialLongResult.lean#L53)
* [`Space.Newton.Extended.before`](../ThreeBody/SpatialLongPrefix.lean#L27)

## Extracting the earlier forecasts, per-pair counts and the closest visit

* [`Space.Newton.Extended.prefix12`](../ThreeBody/SpatialLongNumbers.lean#L20)
* [`Space.Newton.Extended.prefix24`](../ThreeBody/SpatialLongNumbers.lean#L22)
* [`Space.Newton.Extended.ninth24`](../ThreeBody/SpatialLongNumbers.lean#L24)
* [`Space.Newton.Extended.ninth49`](../ThreeBody/SpatialLongNumbers.lean#L26)
* [`Space.Newton.Extended.ninth_pair`](../ThreeBody/SpatialLongNumbers.lean#L28)
* [`Space.Newton.Extended.ninth_bounds`](../ThreeBody/SpatialLongNumbers.lean#L31)
* [`Space.Newton.Extended.history`](../ThreeBody/SpatialLongHistory.lean#L30)
* [`Space.Newton.Extended.history24`](../ThreeBody/SpatialLongHistory.lean#L38)
* [`Space.Newton.Extended.history49`](../ThreeBody/SpatialLongHistory.lean#L45)
* [`Space.Newton.Extended.by_pair`](../ThreeBody/SpatialPerPair.lean#L23)
* [`Space.Newton.Extended.pair_count`](../ThreeBody/SpatialPerPair.lean#L29)
* [`Space.Newton.Extended.excluded`](../ThreeBody/SpatialPerPair.lean#L35)
* [`Space.Newton.Extended.split24`](../ThreeBody/SpatialLongTotals.lean#L29)
* [`Space.Newton.Extended.split49`](../ThreeBody/SpatialLongTotals.lean#L32)
* [`Space.Newton.Extended.Passed.totals`](../ThreeBody/SpatialLongTotals.lean#L34)
* [`Space.Newton.Extended.alternating`](../ThreeBody/SpatialLongConfirm.lean#L19)
* [`Space.Newton.Extended.run24`](../ThreeBody/SpatialLongConfirm.lean#L41)
* [`Space.Newton.Extended.run49`](../ThreeBody/SpatialLongConfirm.lean#L51)
* [`Space.Newton.Extended.stream49`](../ThreeBody/SpatialLongConfirm.lean#L67)
