module

public import ThreeBody.SpatialTurningShape

/-! # Why the two equations have no common root at zero total strength -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Shape
variable {A : Type} [CommRing A] [IsDomain A] [CharZero A] {u v L : A}

/-- The angular cubic and quartic factors have disjoint zeros away
from the special angle. The calculation also works over extensions. -/
lemma separate (hc : u ≠ 0) (ha : oct u v=0) (hb : quad u v=0) : False := by
  unfold oct at ha
  unfold quad at hb
  rcases mul_eq_zero.mp ha with h|h
  · have he : 27*u^2=0 := by
      linear_combination hb+(28*v-8*u)*h
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc) he
  have he := sq_eq_zero_iff.mp h
  have ht : 135*u^2=0 := by
    linear_combination -4*hb+(28*v+55*u)*he
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc) ht

lemma no_zero (hc : u≠0) (hl : L≠0)
    (hp : L*oct u v*quad u v=0)
    (hq : 4*v^3*(7*(4*L*oct u v)+4*v*(3*L*quad u v))^3=0) : False := by
  have hv : v≠0 := by
    intro hv
    subst v
    simp [oct,quad,hl,hc] at hp
  have hz := (mul_eq_zero.mp hq).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hv))
  have he := eq_zero_of_pow_eq_zero hz
  rcases mul_eq_zero.mp hp with ha|hb
  · have ha := (mul_eq_zero.mp ha).resolve_left hl
    have hb : quad u v=0 := by simpa [ha,hv,hl] using he
    exact separate hc ha hb
  have ha : oct u v=0 := by simpa [hb,hl] using he
  exact separate hc ha hb

end Shape

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
