import LineRibbon.Six
import LineRibbon.Eight
import LineRibbon.Ten

/-! Order six controls a linear combination of the axial
coefficients in orders eight and ten. This identity uses the integer lists without specializing a
single parameter. The rescaled conclusion has no condition on D. -/
namespace LineRibbon.Review
noncomputable section

theorem raw {R : Type} [CommRing R] (r : R) (f : ℕ → R) :
    weigh r f 0 f10 + 5370 * weigh r f 0 u8 + 738900 * weigh r f 0 h6 = 0 := by
  simp [f10, u8, h6, weigh]
  ring

theorem scaled {R : Type} [Field R] [CharZero R] (r : R) (f : ℕ → R) :
    weigh r f 0 f10 / 812851200 =
      -895/672 * (weigh r f 0 u8 / 201600) - 4105/9408 * (weigh r f 0 h6 / 480) := by
  linear_combination (1/812851200) * raw r f

theorem eliminate {R : Type} [CommRing R] (r : R) (f : ℕ → R)
    (j : weigh r f 0 h6 = 0) :
    weigh r f 0 f10 = -5370 * weigh r f 0 u8 := by
  linear_combination raw r f - 738900 * j

end
end LineRibbon.Review

#print axioms LineRibbon.Review.raw
#print axioms LineRibbon.Review.scaled
#print axioms LineRibbon.Review.eliminate
