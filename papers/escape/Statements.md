# The mathematical statements in Lean

[Paper](Escape.pdf) · [Verification](Verification.md) · [Main guide](README.md)

Page numbers here refer to the 19-page paper. The links give declaration names in full. Several theorems take variables and hypotheses from the preceding `variable` and `include` lines. The diagnostic files [CycleOutcomeAudit](proof/CycleOutcomeAudit.lean), [RateFamiliesAudit](proof/RateFamiliesAudit.lean) and [RateBoundAudit](proof/RateBoundAudit.lean) request the elaborated types and axiom sets.

## What the inputs mean

| Notion | Declaration | How it enters |
| --- | --- | --- |
| Centered Newtonian solution | [`Three.RealPhase.Data.CartesianMotion`](proof/OrbitCoordinates.lean#L41) | Positive data, ordinary interval and time equations. |
| Valid state and preservation | [`Three.RealPhase.Data.Valid`](proof/PhysicalResult.lean#L15), [`Three.RealPhase.Data.Persists`](proof/PhysicalResult.lean#L16) | A collision-free centered state and quantification over all ordinary motions. |
| Velocity triangle | [`Three.CycleTips.ordinary`](proof/CycleTipsLimit.lean#L27) | The two successive differences have nonzero cross product and the three squared lengths are not all equal. The separate limit hypothesis is on position divided by time. |
| Polynomial ideals | [`Three.RealPhase.cartEquations`](proof/CartesianGap.lean#L12), [`Three.RealPhase.Data.positionEquations`](proof/TiltPlanar.lean#L10) | The Lean sum type lists velocity coordinates first. The order has no effect on the ideal heights. |
| Algebraic on energy | [`Three.RealPhase.Data.algebraicOnEnergy`](proof/FiniteCartesian.lean#L21) | Finitely many Cartesian equations tested on valid states at one energy. |
| Generic finiteness | [`Three.RealPhase.Data.finiteRates`](proof/FreedomFinite.lean#L11) | A polynomial in the six positions must be nonzero somewhere on the family. All placements passing its nonvanishing test must have finite velocity fibers. |
| Physical hull | [`Three.RealPhase.Data.Trace.hull`](proof/TraceLocus.lean#L12), [`Three.RealPhase.Data.Trace.same_equations`](proof/TraceLocus.lean#L62) | Evaluation at the positive lengths and their inverses. Taking the hull leaves the equations of the arc unchanged. |

## Theorem 1 on page 3

| Conclusion | Lean proof |
| --- | --- |
| The one-date test for a specified pair | [`Three.IsoCartesian.fixed_iff`](proof/IsoCartesianLaunch.lean#L30). The equilateral alternative in [`Three.IsoCartesian.test`](proof/IsoCartesianLaunch.lean#L13) is excluded here by the limit. |
| Three different lengths occur somewhere exactly when all three pair tests fail at the initial date | [`Three.CycleOutcome.launch`](proof/CycleOutcomeCriterion.lean#L29) |
| The full level or the full planar slice is forced exactly in this case | [`Three.CycleOutcome.criterion`](proof/CycleOutcomeCriterion.lean#L37), with [`Three.OpenLaw.exactOn`](proof/OpenLawSlice.lean#L10) |
| The two possibilities for the hull, its ideals and its height | [`Three.CycleOutcome.classify`](proof/CycleOutcomeCriterion.lean#L40) and [`Three.ExitLaw.detects`](proof/ExitLawCount.lean#L17) |
| Difference of heights four or five, and at least one velocity component transcendental over positions | [`Three.CycleHeight.heights`](proof/CycleHeightFinal.lean#L15), [`Three.CycleHeight.free`](proof/CycleHeightFinal.lean#L28). Combine with the preceding heights six and four to get position heights two and zero. |
| Why a speed tie still allows this decision | [`Three.Locked.equal`](proof/LockFinal.lean#L17) gives the two planar identities (6). [`Three.NormalLimit.obstruction`](proof/NormalLimitFinal.lean#L10) gives equal normal magnitudes. [`Three.FlightPair.necessary`](proof/FlightPairFinal.lean#L18) proves the physical implication before cyclic relabeling. |

## Theorem 2 on page 4

The interval assertion allows an arbitrary containing family on energy. The family can be reducible. For the next four rows there is no extra hypothesis fixing the angular vector of the larger family.

| Conclusion | Lean proof |
| --- | --- |
| From a free velocity component to a neighborhood of its value in a physical fiber | [`Three.RateWidth.interval`](proof/RateWidthFinal.lean#L10) |
| One exceptional equation for the hull, hence a common finite set of dates after a given start | [`Three.RateHull.includes`](proof/RateHullArc.lean#L14), [`Three.RateHull.cut`](proof/RateHullFinal.lean#L15), [`Three.ExitEventually.finite`](proof/ExitEventuallyArc.lean#L26), [`Three.RateDates.ordinary`](proof/RateDatesFinal.lean#L21) |
| One component and exceptional set chosen before the family, with a full interval at every remaining date | [`Three.RateFamilies.simultaneous`](proof/RateFamiliesFinal.lean#L15) |
| Every polynomial certifying finite velocity lists where nonzero vanishes along the arc | [`Three.RateFamilies.trapped`](proof/RateFamiliesFinal.lean#L33) |

For the sharper conclusions assume in addition a family on the **same energy and angular-momentum level** meeting the motion. The first two rows concern case 1 of Theorem 1.

| Conclusion | Lean proof |
| --- | --- |
| A singleton at rigid rotation, otherwise a continuum. All finite dates form a subsingleton. | [`Three.CycleOutcome.observed`](proof/CycleOutcomeFinal.lean#L27), [`Three.RateRigid.instant`](proof/RateRigidLine.lean#L10), [`Three.Oval.Full`](proof/OvalMany.lean#L30) and [`Three.RateVirial.unique`](proof/RateVirialFinal.lean#L41) |
| For a prime Cartesian ideal the height difference is four, so generic finiteness is impossible. The span statement permits equality of spans. | [`Three.CycleOutcome.families`](proof/CycleOutcomeFinal.lean#L17), [`Three.SpanSpace.saturated`](proof/SpanSpaceNormal.lean#L15), [`Three.RateFinite.iff_height`](proof/RateFiniteFinal.lean#L26) |
| Two different dates with finite fibers, or generic finiteness and primality, force a unique persistent pair | [`Three.CycleOutcome.obstruction`](proof/CycleOutcomeFinal.lean#L34) |

Finally, [`Three.RateBound.bound`](proof/RateBoundFinal.lean#L10) and [`Three.RateBound.generic`](proof/RateBoundFinal.lean#L27) give the uniform bound discussed on page 18. They require a fixed family of valid states algebraic on energy. Neither preservation nor a specified escape is needed for that bound. It need not be known numerically.
