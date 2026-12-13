module

public import ThreeBody.PairCoefficients

/-! # The two endpoint powers and the isolated pair clock in normalized units -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

/-- The masses in the denominator form the close pair. Gravity cancels. -/
def coefficient (M : Masses) := (15 * π * M.m₃ / (16 * (M.m₁ + M.m₂))) ^ 2

def freeTime (M : Masses) := π / (2 * √(2 * pairGM M))

lemma coefficient_pos (M : Masses) : 0 < coefficient M := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold coefficient
  positivity

lemma freeTime_pos (M : Masses) : 0 < freeTime M := by
  have := pairGM_pos M
  unfold freeTime
  positivity

lemma constant_eq (M : Masses) :
    (15 * π * thirdGM M / (16 * pairGM M)) ^ 2 = coefficient M := by
  have := M.grav
  unfold thirdGM pairGM coefficient
  field_simp

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M}
namespace Thin
variable (H : Thin L D)
include H

theorem sixth : Tendsto (fun i => (D i).endGap / (D i).ε ^ 6) L (𝓝 (coefficient M)) := by
  rw [← constant_eq]
  exact H.family.gap_limit

theorem seventh : Tendsto (fun i => (D i).ratio / (D i).ε ^ 7) L (𝓝 (coefficient M)) := by
  have h := H.sixth.div H.final_span one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro i
  have hr := (D i).fall.rp _ (D i).fall.finish
  have he := (D i).fall.small
  simp only [Pi.div_apply,Sample.endGap,Sample.endSpan,Sample.ratio,Sample.ε,gap]
  field_simp

theorem product :
    Tendsto (fun i => (D i).endGap * (D i).endSpan ^ 6) L (𝓝 (coefficient M)) := by
  have h := H.sixth.mul (H.final_span.pow 6)
  rw [one_pow,mul_one] at h
  apply h.congr
  intro i
  have := (D i).pos
  field_simp

theorem duration : Tendsto (fun i => (D i).T) L (𝓝 (freeTime M)) :=
  H.family.time_limit

end Thin

end ThreeBody.Release.EndGap
