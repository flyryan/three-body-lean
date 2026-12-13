module

public import ThreeBody.PairQuadratic

/-! # Both corrections to the ratio are independent of the masses -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M}

lemma Sample.ratio_eq (D : Sample M) :
    D.ratio / D.ε ^ 7 = D.endGap / D.ε ^ 6 / (D.ε * D.endSpan) := by
  have hr := D.fall.rp _ D.fall.finish
  have he := D.fall.small
  unfold Sample.ratio Sample.ε Sample.endGap Sample.endSpan gap
  field_simp

lemma ratio_identity (hd : 0 < d) (hy : 0 < y) (a b c : ℝ) :
    ((a / d^6 - c*(1+(7/2-b)*d))/d^2 + c*(7*b/2) -
      c*(1+7/2*d)*((y-(1-b*d))/d^2)) / y =
    (a / d^6 / y - c*(1+7/2*d)) / d^2 := by
  field_simp
  ring

namespace Thin
variable (H : Thin L D)
include H

theorem span_second :
    Tendsto (fun i => ((D i).ε * (D i).endSpan - (1-share M * (D i).ε)) / (D i).ε^2)
      L (𝓝 0) := by
  have h := (((H.small.pow 5).mul H.sixth).const_mul (share M)).sub (H.small.mul H.final_loss)
  rw [zero_pow (by decide : (5:ℕ) ≠ 0),zero_mul,mul_zero,zero_mul,sub_zero] at h
  apply h.congr
  intro i
  have he := (D i).pos
  have hi : (D i).ε * (D i).endSpan = normalized (D i).P (D i).T := rfl
  have ha : (D i).motion.a (D i).T = (D i).endGap := rfl
  rw [hi,Sample.scaled_span,ha]
  field_simp
  ring

theorem gap_second :
    Tendsto (fun i => ((D i).endGap / (D i).ε^6 -
      coefficient M * (1+(7/2-share M)*(D i).ε)) / (D i).ε^2)
      L (𝓝 (coefficient M * (133/16 - 7*share M/2))) := by
  rw [← constant_eq]
  exact H.family.gap_second H.tidal H.expansion

theorem ratio_second :
    Tendsto (fun i => ((D i).ratio / (D i).ε^7 -
      coefficient M * (1+7/2*(D i).ε)) / (D i).ε^2)
      L (𝓝 (coefficient M * (133/16))) := by
  have h := ((H.gap_second.add_const (coefficient M * (7*share M/2))).sub
    ((((H.small.const_mul (7/2)).const_add 1).const_mul (coefficient M)).mul H.span_second)).div
      H.final_span one_ne_zero
  have he : coefficient M * (133/16-7*share M/2)+coefficient M*(7*share M/2) =
      coefficient M * (133/16) := by ring
  rw [he,mul_zero,sub_zero,div_one] at h
  apply h.congr
  intro i
  rw [(D i).ratio_eq]
  exact ratio_identity (D i).pos ((D i).fall.span_pos (D i).fall.finish) _ _ _

theorem ratio_first :
    Tendsto (fun i => ((D i).ratio / (D i).ε^7 - coefficient M) / (D i).ε)
      L (𝓝 (coefficient M * (7/2))) := by
  have h := (H.ratio_second.mul H.small).add_const (coefficient M * (7/2))
  rw [mul_zero,zero_add] at h
  apply h.congr
  intro i
  have := (D i).pos
  field_simp
  ring

end Thin

end ThreeBody.Release.EndGap
