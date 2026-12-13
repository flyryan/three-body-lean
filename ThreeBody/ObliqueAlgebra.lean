module

public import ThreeBody.ObliqueAligned

/-! # An exact signed-square-root identity that survives both flat limits -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Stable
variable (N : Stable P s K Tmax)
include N

lemma side_sq (hp : 0 < P.a P.T) : P.C P.T ^ 2 = 1 := by
  rcases N.final_sign hp with he | he <;> norm_num [he]

lemma energy_end (hp : 0 < P.a P.T) :
    P.a P.T * P.u P.T ^ 2 =
      s + P.C P.T * X P s P.T + P.a P.T * (drift P s P.T - 2*s) := by
  have hx : P.C P.T * X P s P.T = radial P s P.T := by
    rw [X,(N.finish hp).2.2.2.2,zero_mul,sub_zero,← mul_assoc,← sq,
      N.side_sq hp,one_mul]
  rw [hx]
  unfold radial drift
  field_simp
  ring

lemma terminal_relation :
    P.a P.T * divisor P s = lastH P ^ 2 * (s + side P * endX P s) := by
  by_cases hp : 0 < P.a P.T
  · have hy : endY P s ^ 2 = lastH P ^ 2 * P.u P.T ^ 2 := by
      rw [endY,ite_eq_left hp,normal_Y,sineRatio,(N.finish hp).2.2.2.2,
        zero_div,zero_mul,zero_add,mul_pow,N.side_sq hp,one_mul,mul_pow]
      rw [lastH,endpointSpin,ite_eq_left hp,reducedH]
    rw [divisor,hy,side,endX,endD,ite_eq_left hp,ite_eq_left hp,ite_eq_left hp]
    linear_combination (lastH P)^2 * N.energy_end hp
  have hz := le_antisymm (le_of_not_gt hp) N.a_end
  rw [lastH,endpointSpin,ite_eq_right hp,hz]
  simp

lemma signed_sq : signed P ^ 2 = P.a P.T / P.ε^6 := by
  unfold signed side
  rw [div_pow,mul_pow,Real.sq_sqrt N.a_end]
  split
  next hp => rw [N.side_sq hp,one_mul,← pow_mul]
  next hp =>
    have hz := le_antisymm (le_of_not_gt hp) N.a_end
    simp [hz]

lemma signed_times_torque : 0 ≤ signed P * torque P := by
  have he := N.small
  have hh : torque P = lastH P / P.ε^3 := by unfold torque lastH; ring
  rw [hh,signed]
  calc
    0 ≤ (side P * lastH P) * √(P.a P.T) / P.ε^6 :=
      div_nonneg (mul_nonneg N.side_orientation (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

lemma root_identity (hd : 0 < divisor P s) (hm : 0 < multiplier P s) :
    signed P = torque P * √(multiplier P s) := by
  have hsq : signed P ^ 2 = (torque P * √(multiplier P s))^2 := by
    have he := N.small
    have hh : torque P = lastH P / P.ε^3 := by unfold torque lastH; ring
    rw [N.signed_sq,mul_pow,Real.sq_sqrt hm.le,hh,multiplier]
    field_simp
    exact N.terminal_relation
  have hn := mul_nonneg N.signed_times_torque (Real.sqrt_nonneg (multiplier P s))
  rw [mul_assoc] at hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact he
  rw [he,neg_mul,← sq] at hn
  have hz := eq_zero_of_pow_eq_zero (le_antisymm (neg_nonneg.mp hn) (sq_nonneg _))
  rw [he,hz,neg_zero]

end Stable

end ThreeBody.Release.Oblique
