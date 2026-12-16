module

public import ThreeBody.SpatialRadialLimitSystem

/-! # Radial dynamics and conservation at the decoupled limit -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

open PowerSeries

def reciprocalRadius := area*invCube
def radius := area*reciprocalRadius

lemma at_area : coeff 0 area=1 := by rw [area,coeff_mk,zero.1]

lemma at_cube : coeff 0 invCube=1 := by rw [invCube,coeff_mk,zero.2.2.2.1]

lemma at_reciprocal : coeff 0 reciprocalRadius=1 := by
  rw [reciprocalRadius,at_zero,at_area,at_cube,one_mul]

lemma at_radius : coeff 0 radius=1 := by
  rw [radius,at_zero,at_area,at_reciprocal,one_mul]

lemma inverse_deriv : δ reciprocalRadius= -(rate*invCube) := by
  apply mul_left_cancel₀ (show (2:Series)≠0 by
    intro he
    have hv := congrArg (coeff 0 (R:=ℝ)) he
    rw [←one_add_one_eq_two,map_add,coeff_one,map_zero] at hv
    norm_num at hv)
  rw [reciprocalRadius,mul,derivative]
  have ht := reciprocal
  rw [derivative] at ht
  linear_combination ht

lemma radius_deriv : δ radius=rate*reciprocalRadius := by
  rw [radius,mul,derivative,inverse_deriv,reciprocalRadius]
  ring

lemma unit_product : radius*reciprocalRadius=1 := by
  apply constant
  · rw [mul,radius_deriv,inverse_deriv,radius,reciprocalRadius]
    ring
  rw [at_zero,at_radius,at_reciprocal,one_mul]

lemma determinant : area*square=rate*rate := by
  apply sub_eq_zero.mp
  apply vanish
  rw [sub,mul,mul,derivative,rate_eq]
  linear_combination area*square_eq

lemma radial : δ (δ radius)+δ radius-2*radius= -(2*(reciprocalRadius*reciprocalRadius)) := by
  rw [radius_deriv,mul,inverse_deriv,rate_eq,force_eq,radius,reciprocalRadius]
  linear_combination invCube*determinant

def excess := 4*area+4*rate+square-4*reciprocalRadius

lemma four (u : Series) : δ (4*u)=4*δ u := by
  rw [show (4:Series)=2*2 by norm_num,mul_assoc,twice,twice,mul_assoc]

lemma conserved : δ excess=2*excess := by
  rw [excess,sub,add,add,four,four,four,inverse_deriv,derivative,rate_eq,force_eq,
    reciprocalRadius]
  have ht := square_eq
  rw [force_eq] at ht
  linear_combination ht

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
