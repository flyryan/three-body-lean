# Computing many positions with common coefficients

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The program](Reuse.md#running-a-smaller-table) · [Reproduction instructions](../checks/README.md#many-times-in-one-run)

## Reading the clock and sharing the initial coefficients

* [`Space.Horizon.Shared.residualPoly_eq`](../ThreeBody/SpaceSharedClock.lean#L28)
* [`Space.Horizon.Shared.clockCompare_eq`](../ThreeBody/SpaceSharedClock.lean#L42)
* [`Space.Horizon.Shared.program_reads`](../ThreeBody/SpaceSharedClock.lean#L50)
* [`Space.Horizon.Shared.program_only_reads`](../ThreeBody/SpaceSharedClock.lean#L53)
* [`Space.Horizon.Shared.shortlistClock_eq`](../ThreeBody/SpaceSharedClock.lean#L61)
* [`Space.Horizon.Shared.fastQuery_eq`](../ThreeBody/SpaceSharedClock.lean#L68)
* [`Space.Horizon.Shared.cutBits_eq`](../ThreeBody/SpaceSharedBinary.lean#L28)
* [`Space.Horizon.Shared.binaryOps_eq`](../ThreeBody/SpaceSharedBinary.lean#L35)
* [`Space.Horizon.Shared.fastTable_eq`](../ThreeBody/SpaceSharedBinary.lean#L48)
* [`Space.Horizon.Shared.extend_eq`](../ThreeBody/SpaceSharedJoint.lean#L56)
* [`Space.Horizon.Shared.joint_cache`](../ThreeBody/SpaceSharedJoint.lean#L66)
* [`Space.Horizon.Shared.extend_counts`](../ThreeBody/SpaceSharedJoint.lean#L71)
* [`Space.Horizon.Shared.joint_counts`](../ThreeBody/SpaceSharedJoint.lean#L87)
* [`Space.Horizon.Shared.uniqueCost_save`](../ThreeBody/SpaceSharedJoint.lean#L96)
* [`Space.Horizon.Shared.roundUp_spec`](../ThreeBody/SpaceSharedAligned.lean#L27)
* [`Space.Horizon.Shared.noise_down`](../ThreeBody/SpaceSharedAligned.lean#L31)
* [`Space.Horizon.Shared.aligned_ok`](../ThreeBody/SpaceSharedAligned.lean#L39)

## Measuring the arithmetic used in precision retries

* [`Space.Horizon.Shared.bitDepth_mod`](../ThreeBody/SpaceSharedSample.lean#L30)
* [`Space.Horizon.Shared.ready`](../ThreeBody/SpaceSharedSample.lean#L43)
* [`Space.Horizon.Shared.sampleTable_runs`](../ThreeBody/SpaceSharedSample.lean#L59)
* [`Space.Horizon.Shared.sampleTable_ok`](../ThreeBody/SpaceSharedSample.lean#L63)
* [`Space.Horizon.Shared.readyPages`](../ThreeBody/SpaceSharedBatch.lean#L28)
* [`Space.Horizon.Shared.batch_runs`](../ThreeBody/SpaceSharedBatch.lean#L35)
* [`Space.Horizon.Shared.batch_supplies`](../ThreeBody/SpaceSharedBatch.lean#L39)
* [`Space.Horizon.Shared.batch_joint`](../ThreeBody/SpaceSharedBatch.lean#L52)
* [`Space.Horizon.Shared.built`](../ThreeBody/SpaceSharedBatch.lean#L67)
* [`Space.Horizon.Shared.readStore_ok`](../ThreeBody/SpaceSharedBatch.lean#L79)
* [`Space.Horizon.Shared.Store.scalarOps_eq`](../ThreeBody/SpaceSharedBatch.lean#L99)
* [`Space.Horizon.Shared.pricedAttempt_eq`](../ThreeBody/SpaceSharedFull.lean#L36)
* [`Space.Horizon.Shared.sampleTable_cost`](../ThreeBody/SpaceSharedFull.lean#L43)
* [`Space.Horizon.Shared.store_success`](../ThreeBody/SpaceSharedFull.lean#L51)
* [`Space.Horizon.Shared.store_window`](../ThreeBody/SpaceSharedFull.lean#L71)

## Printing shorter fractions within the requested error

* [`Space.Horizon.Shared.vector_bound`](../ThreeBody/SpatialWindowOutput.lean#L21)
* [`Space.Horizon.Shared.compact_bound`](../ThreeBody/SpatialWindowOutput.lean#L31)
* [`Space.Horizon.Shared.compact_error`](../ThreeBody/SpatialWindowOutput.lean#L40)
* [`Space.Horizon.Shared.short_eq`](../ThreeBody/SpatialWindowShort.lean#L26)
* [`Space.Horizon.Shared.short_ok`](../ThreeBody/SpatialWindowShort.lean#L32)
* [`Space.Horizon.Shared.short_window`](../ThreeBody/SpatialWindowShort.lean#L54)
