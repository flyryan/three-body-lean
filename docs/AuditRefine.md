# Improving a launch estimate after missing and corrupted measurements

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[What the calculation establishes](Refine.md) · [How many readings suffice](Secants.md) · [Reproduction](../checks/README.md#improving-the-launch-estimate)

`Calibrate.whole_test` checks the link from a physical data sample to a sequence of recalibrations. `Calibrate.arbitrary_precision` allows both missing and corrupted readings. Each finite application assumes that the indicated numerical tests accept.

## Recovering a launch with a reference calculation

* [`Space.Newton.Ribbon.Sec.Refine.obs_err`](../ThreeBody/SpaceNewtonSecRefineTable.lean#L51)
* [`Space.Newton.Ribbon.Sec.Refine.estimate`](../ThreeBody/SpaceNewtonSecRefineTable.lean#L60)
* [`Space.Newton.Ribbon.Sec.Refine.selected_ok`](../ThreeBody/SpaceNewtonSecRefineMode.lean#L58)
* [`Space.Newton.Ribbon.Sec.Refine.initial`](../ThreeBody/SpaceNewtonSecRefineMode.lean#L92)
* [`Space.Newton.Ribbon.Sec.Refine.result_bound`](../ThreeBody/SpaceNewtonSecRefineMode.lean#L98)
* [`Space.Newton.Ribbon.Sec.Refine.half_ok`](../ThreeBody/SpaceNewtonSecRefineBias.lean#L48)
* [`Space.Newton.Ribbon.Sec.Refine.half_dist`](../ThreeBody/SpaceNewtonSecRefineBias.lean#L56)
* [`Space.Newton.Ribbon.Sec.Refine.adjust_cast`](../ThreeBody/SpaceNewtonSecRefineBias.lean#L77)
* [`Space.Newton.Ribbon.Sec.Refine.adjust_ok`](../ThreeBody/SpaceNewtonSecRefineBias.lean#L83)
* [`Space.Newton.Ribbon.Sec.Refine.bit_pos`](../ThreeBody/SpaceNewtonSecRefineStep.lean#L53)
* [`Space.Newton.Ribbon.Sec.Refine.step_price`](../ThreeBody/SpaceNewtonSecRefineStep.lean#L55)
* [`Space.Newton.Ribbon.Sec.Refine.next_eq`](../ThreeBody/SpaceNewtonSecRefineStep.lean#L68)
* [`Space.Newton.Ribbon.Sec.Refine.next_ok`](../ThreeBody/SpaceNewtonSecRefineStep.lean#L78)
* [`Space.Newton.Ribbon.Sec.Refine.bits_succ`](../ThreeBody/SpaceNewtonSecRefineLoop.lean#L60)
* [`Space.Newton.Ribbon.Sec.Refine.run_ok`](../ThreeBody/SpaceNewtonSecRefineLoop.lean#L62)
* [`Space.Newton.Ribbon.Sec.Refine.refine_ok`](../ThreeBody/SpaceNewtonSecRefineLoop.lean#L80)

## Turning a checked close pass into a reference reading

* [`Space.Newton.Ribbon.Sec.Refine.middle_ok`](../ThreeBody/SpaceNewtonSecRefineWindow.lean#L55)
* [`Space.Newton.Ribbon.Sec.Refine.observed_ok`](../ThreeBody/SpaceNewtonSecRefineWindow.lean#L64)
* [`Space.Newton.Ribbon.Sec.Refine.match_rows`](../ThreeBody/SpaceNewtonSecRefineReference.lean#L46)
* [`Space.Newton.Ribbon.Sec.Refine.report_ok`](../ThreeBody/SpaceNewtonSecRefineReference.lean#L59)
* [`Space.Newton.Ribbon.Sec.Refine.reference_ok`](../ThreeBody/SpaceNewtonSecRefineReference.lean#L78)

## Checking each requested trajectory in sequence

* [`Space.Newton.Ribbon.SevenRun.Calibrate.true_settings`](../ThreeBody/SpatialRibbonReference.lean#L40)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.actual_values`](../ThreeBody/SpatialRibbonReference.lean#L43)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.signaled`](../ThreeBody/SpatialRibbonReference.lean#L46)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.Sample.close`](../ThreeBody/SpatialRibbonReference.lean#L53)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.clip_range`](../ThreeBody/SpatialRibbonSequence.lean#L22)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.cast_half`](../ThreeBody/SpatialRibbonSequence.lean#L27)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.begin_ok`](../ThreeBody/SpatialRibbonSequence.lean#L30)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.advance`](../ThreeBody/SpatialRibbonSequence.lean#L40)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.sequence_ok`](../ThreeBody/SpatialRibbonSequence.lean#L62)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.reconstruct_ok`](../ThreeBody/SpatialRibbonReconstruct.lean#L26)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.whole_test`](../ThreeBody/SpatialRibbonReconstruct.lean#L34)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.split_intervals`](../ThreeBody/SpatialRibbonReconstruct.lean#L50)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.benchmark`](../ThreeBody/SpatialRibbonReconstruct.lean#L57)

## Using every permitted combination of errors and missing readings

* [`Space.Newton.Ribbon.SevenRun.Calibrate.selectAt_ok`](../ThreeBody/SpatialRibbonPartial.lean#L30)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.start_partial`](../ThreeBody/SpatialRibbonPartial.lean#L55)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.correct_ok`](../ThreeBody/SpatialRibbonCorrections.lean#L28)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.partial_ok`](../ThreeBody/SpatialRibbonCorrections.lean#L57)
* [`Space.Newton.Ribbon.SevenRun.Calibrate.arbitrary_precision`](../ThreeBody/SpatialRibbonCorrections.lean#L78)
