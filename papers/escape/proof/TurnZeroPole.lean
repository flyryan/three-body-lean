import TurnZeroScaled

/-! Scaled energy and torque at a possible pole. -/
namespace Three.TurnZero
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero K] in
theorem turn :
    U z w*(spin (P.i T) (P.i S) z + z^2*(logD D z (B z b)+4*B z b)/2)=z^3-8 := by
  have k:=rate_at v
  rw [torque,U] at k
  rw [U,B,LineTame.split v.data.nz v.data.law v.data.hz]
  norm_num
  field_simp [v.data.nz]
  linear_combination k

omit [CharZero K] [CharZero E] in
theorem full_energy :
    B z b * metric (P.i γ) z (ratio (logD D z) w) =
    2*P.i γ * (P.i h/w^2 + (1+P.i e/z)/w)-cost (P.i γ) (P.i T) (P.i S) z := by
  rw [B,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 4 v.data.nz),mul_comm _ (z^4)]
  exact v.state.energy

omit [CharZero K] [CharZero E] in
theorem scaled_energy :
    z*B z b * metric (P.i γ) z (ratio (logD D z) w) =
    2*P.i γ * (z*P.i h*(w⁻¹)^2 + (z+P.i e)*w⁻¹)-z*cost (P.i γ) (P.i T) (P.i S) z := by
  rw [mul_assoc,full_energy v]
  field_simp [v.data.nz,v.state.nw]

end
end Three.TurnZero
