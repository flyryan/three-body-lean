module

public import ThreeBody.TiltExtent

/-! # Initial field and falling time bounds for a distant third body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

lemma thin : Tendsto (fun i => (D i).ε) L (𝓝 0) := H

lemma scaled {f g : ι → ℝ} (hg : Tendsto g L (𝓝 b))
    (hf : ∀ i, |f i - radius M ((D i).q 0)| ≤ g i) :
    Tendsto (fun i => (D i).ε * f i) L (𝓝 1) := by
  have hh := H.thin.mul hg
  rw [zero_mul] at hh
  apply approach hh
  filter_upwards with i
  rw [← (D i).initial,← mul_sub,abs_mul,abs_of_pos (D i).small]
  exact mul_le_mul_of_nonneg_left (hf i) (D i).small.le

lemma initial_left : Tendsto (fun i => (D i).ε * left ((D i).q 0)) L (𝓝 1) := by
  apply H.scaled (tendsto_const_nhds (x := (1:ℝ)))
  intro i
  rw [abs_sub_comm]
  exact (left_diff M _).trans (D i).unit.le

lemma initial_right : Tendsto (fun i => (D i).ε * right ((D i).q 0)) L (𝓝 1) := by
  apply H.scaled (tendsto_const_nhds (x := (1:ℝ)))
  intro i
  rw [abs_sub_comm]
  exact (right_diff M _).trans (D i).unit.le

lemma energy : Tendsto (fun i => (D i).h₀) L (𝓝 (baseEnergy M)) := by
  have h₁ := (H.thin.div H.initial_left one_ne_zero).const_mul (M.G*M.m₁*M.m₂)
  have h₂ := (H.thin.div H.initial_right one_ne_zero).const_mul (M.G*M.m₁*M.m₃)
  have hh := (h₁.add_const (baseEnergy M)).add h₂
  rw [zero_div,mul_zero,zero_add,mul_zero,add_zero] at hh
  apply hh.congr
  intro i
  change _ = M.G*M.m₁*M.m₂ / left ((D i).q 0) + baseEnergy M / ‖x ((D i).q 0)‖ +
    M.G*M.m₁*M.m₃ / right ((D i).q 0)
  rw [(D i).unit,div_one]
  simp only [Pi.div_apply,div_mul_eq_div_div,div_self (D i).small.ne',mul_one_div]

lemma duration : Tendsto (fun i => timeBound M (D i).h₀) L (𝓝 (timeBound M (baseEnergy M))) :=
  (EndGap.time_cont M (baseEnergy_pos M)).tendsto.comp H.energy

lemma span_limit : Tendsto (fun i => (D i).span) L
    (𝓝 (1+2*Edge.reach M (baseEnergy M))) :=
  (((EndGap.reach_cont M (baseEnergy_pos M)).tendsto.comp H.energy).const_mul 2).const_add 1

lemma extent : Tendsto (fun i => (D i).ε * (D i).span) L (𝓝 0) := by
  simpa only [zero_mul] using H.thin.mul H.span_limit

end Remote

end Far

end ThreeBody.Release
