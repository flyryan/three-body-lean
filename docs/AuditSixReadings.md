# Can six measurements at release identify three masses?

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[Six measurements at rest](SixReadings.md) recover the labelled masses at fixed gravity for a noncollinear triangle with at least two different side lengths. The [rational solver](SixReadings.md#run-the-solver-in-lean) detects impossible inputs in this range and reports when the geometry is outside its scope.

## Factoring the response matrix and proving strict positivity

* [`Space.Weighing.factorization`](../ThreeBody/SpatialWeighMatrix.lean#L26)
* [`Space.Weighing.kernel_first`](../ThreeBody/SpatialWeighMatrix.lean#L34)
* [`Space.Weighing.kernel_unique`](../ThreeBody/SpatialWeighMatrix.lean#L39)
* [`Space.Weighing.cube_pos`](../ThreeBody/SpatialWeighOrdered.lean#L16)
* [`Space.Weighing.cube_strict`](../ThreeBody/SpatialWeighOrdered.lean#L18)
* [`Space.Weighing.cube_anti`](../ThreeBody/SpatialWeighOrdered.lean#L25)
* [`Space.Weighing.arranged`](../ThreeBody/SpatialWeighOrdered.lean#L34)
* [`Space.Weighing.ordered`](../ThreeBody/SpatialWeighOrdered.lean#L40)
* [`Space.Weighing.rotate`](../ThreeBody/SpatialWeighRank.lean#L14)
* [`Space.Weighing.flip`](../ThreeBody/SpatialWeighRank.lean#L18)
* [`Space.Weighing.weight_pos`](../ThreeBody/SpatialWeighRank.lean#L22)
* [`Space.Weighing.nonsingular`](../ThreeBody/SpatialWeighRank.lean#L44)

## Masses from a moving triangle or a release from rest

* [`Space.Weighing.force_formula`](../ThreeBody/SpatialWeighForces.lean#L20)
* [`Space.Weighing.curvature_eq`](../ThreeBody/SpatialWeighForces.lean#L29)
* [`Space.Weighing.measured`](../ThreeBody/SpatialWeighForces.lean#L39)
* [`Space.Weighing.equations`](../ThreeBody/SpatialWeighForces.lean#L56)
* [`Space.Weighing.recover`](../ThreeBody/SpatialWeighForces.lean#L64)
* [`Space.Weighing.Strict.ordinary`](../ThreeBody/SpatialWeighData.lean#L27)
* [`Space.Weighing.Strict.area_pos`](../ThreeBody/SpatialWeighData.lean#L33)
* [`Space.Weighing.scaled_sum`](../ThreeBody/SpatialWeighData.lean#L42)
* [`Space.Weighing.slide`](../ThreeBody/SpatialWeighData.lean#L47)
* [`Space.Weighing.same_lengths`](../ThreeBody/SpatialWeighData.lean#L52)
* [`Space.Weighing.same_speeds`](../ThreeBody/SpatialWeighData.lean#L61)
* [`Space.Weighing.Strict.transfer`](../ThreeBody/SpatialWeighLaunch.lean#L17)
* [`Space.Weighing.parameters`](../ThreeBody/SpatialWeighLaunch.lean#L24)
* [`Space.Weighing.mass_eq`](../ThreeBody/SpatialWeighLaunch.lean#L41)
* [`Space.Weighing.weigh`](../ThreeBody/SpatialWeighLaunch.lean#L48)
* [`Space.Weighing.rest`](../ThreeBody/SpatialWeighLaunch.lean#L54)
* [`Space.Weighing.length_formula`](../ThreeBody/SpatialWeighSix.lean#L22)
* [`Space.Weighing.at_rest`](../ThreeBody/SpatialWeighSix.lean#L52)
* [`Space.Weighing.six`](../ThreeBody/SpatialWeighSix.lean#L68)

## An explicit formula and its rational implementation

* [`Space.Weighing.forward`](../ThreeBody/SpatialWeighInverse.lean#L25)
* [`Space.Weighing.denominator`](../ThreeBody/SpatialWeighInverse.lean#L48)
* [`Space.Weighing.inverse`](../ThreeBody/SpatialWeighInverse.lean#L56)
* [`Space.Weighing.area_cycle`](../ThreeBody/SpatialWeighDecode.lean#L29)
* [`Space.Weighing.formula`](../ThreeBody/SpatialWeighDecode.lean#L31)
* [`Space.Weighing.six_formula`](../ThreeBody/SpatialWeighDecode.lean#L54)
* [`Space.Weighing.Rational.radius_cancel`](../ThreeBody/SpatialWeighRational.lean#L46)
* [`Space.Weighing.Rational.entry_eq`](../ThreeBody/SpatialWeighRational.lean#L52)
* [`Space.Weighing.Rational.one_eq`](../ThreeBody/SpatialWeighRational.lean#L61)
* [`Space.Weighing.Rational.lift_read`](../ThreeBody/SpatialWeighRationalProof.lean#L20)
* [`Space.Weighing.Rational.exact_formula`](../ThreeBody/SpatialWeighRationalProof.lean#L27)
* [`Space.Weighing.Rational.geometry`](../ThreeBody/SpatialWeighRationalProof.lean#L32)
* [`Space.Weighing.Rational.correct`](../ThreeBody/SpatialWeighRationalProof.lean#L43)

## Existence of a matching launch and rejection of impossible readings

* [`Space.Weighing.det_cycle`](../ThreeBody/SpatialWeighBack.lean#L14)
* [`Space.Weighing.right_inverse`](../ThreeBody/SpatialWeighBack.lean#L22)
* [`Space.Weighing.solve_back`](../ThreeBody/SpatialWeighBack.lean#L31)
* [`Space.Weighing.solve_injective`](../ThreeBody/SpatialWeighBack.lean#L40)
* [`Space.Weighing.Admissible.squared`](../ThreeBody/SpatialWeighTriangle.lean#L27)
* [`Space.Weighing.Admissible.area`](../ThreeBody/SpatialWeighTriangle.lean#L32)
* [`Space.Weighing.Admissible.weight`](../ThreeBody/SpatialWeighTriangle.lean#L41)
* [`Space.Weighing.Admissible.geometry`](../ThreeBody/SpatialWeighTriangle.lean#L46)
* [`Space.Weighing.Admissible.triangle`](../ThreeBody/SpatialWeighTriangle.lean#L55)
* [`Space.Weighing.decode_injective`](../ThreeBody/SpatialWeighPhysical.lean#L19)
* [`Space.Weighing.release_injective`](../ThreeBody/SpatialWeighPhysical.lean#L33)
* [`Space.Weighing.compatible`](../ThreeBody/SpatialWeighPhysical.lean#L42)
* [`Space.Weighing.Parameters.positive`](../ThreeBody/SpatialWeighPhysical.lean#L57)
* [`Space.Weighing.calibrated`](../ThreeBody/SpatialWeighPhysical.lean#L63)
* [`Space.Weighing.possible`](../ThreeBody/SpatialWeighPhysical.lean#L68)
* [`Space.Weighing.Rational.valid_iff`](../ThreeBody/SpatialWeighSolve.lean#L20)
* [`Space.Weighing.Rational.good_iff`](../ThreeBody/SpatialWeighSolve.lean#L28)
* [`Space.Weighing.Rational.sound`](../ThreeBody/SpatialWeighSolve.lean#L52)

## Exact results on the two right triangles

* [`Space.Weighing.Rational.first_result`](../ThreeBody/SpatialWeighExamples.lean#L24)
* [`Space.Weighing.Rational.second_result`](../ThreeBody/SpatialWeighExamples.lean#L27)
* [`Space.Weighing.Rational.zero_result`](../ThreeBody/SpatialWeighExamples.lean#L30)
* [`Space.Weighing.Rational.zero_impossible`](../ThreeBody/SpatialWeighExamples.lean#L33)
* [`Space.Weighing.Rational.all_first`](../ThreeBody/SpatialWeighExamples.lean#L39)
* [`Space.Weighing.Rational.all_second`](../ThreeBody/SpatialWeighExamples.lean#L45)
* [`Space.Weighing.Rational.applies`](../ThreeBody/SpatialWeighRelease.lean#L21)
* [`Space.Weighing.Rational.first_lengths`](../ThreeBody/SpatialWeighRelease.lean#L34)
* [`Space.Weighing.Rational.second_lengths`](../ThreeBody/SpatialWeighRelease.lean#L39)
* [`Space.Weighing.Rational.burrau`](../ThreeBody/SpatialWeighRelease.lean#L46)
* [`Space.Weighing.Rational.pythagoras`](../ThreeBody/SpatialWeighRelease.lean#L51)
