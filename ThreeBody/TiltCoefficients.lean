module

public import ThreeBody.TiltRemote

/-! # Limits of the gravity coefficients at any observation time -/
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

lemma kernel_limit (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => kernel ((D i).ε * left ((D i).q (τ i)))
      ((D i).ε * right ((D i).q (τ i)))) L (𝓝 (3/2)) := by
  have ha := H.scaled_left ht
  have hb := H.scaled_right ht
  have hh := (((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)).div
    (((ha.add hb).mul (ha.pow 3)).mul (hb.pow 3)) (by norm_num)
  norm_num at hh
  exact hh

lemma direct_limit (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => directPart M ((D i).ε * left ((D i).q (τ i)))
      ((D i).ε * right ((D i).q (τ i)))) L (𝓝 (distant M)) := by
  have ha := tendsto_const_nhds (x := M.m₂) |>.div
    ((H.scaled_right ht).pow 3) (by norm_num)
  have hb := tendsto_const_nhds (x := M.m₃) |>.div
    ((H.scaled_left ht).pow 3) (by norm_num)
  have hh := (ha.add hb).const_mul (distant M / combined M)
  rw [one_pow,div_one,div_one,← show combined M = M.m₂+M.m₃ from rfl,
    div_mul_cancel₀ _ (combined_pos M).ne'] at hh
  exact hh

lemma factor_limit (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => gPart M ((D i).ε * left ((D i).q (τ i)))
      ((D i).ε * right ((D i).q (τ i))) ((D i).ε * radius M ((D i).q (τ i)))) L
      (𝓝 (distant M * (3/2))) := by
  simpa only [gPart,mul_one] using ((H.scaled_radius ht).const_mul (distant M)).mul
    (H.kernel_limit ht)

lemma recoil_limit (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => recoil M ((D i).q (τ i))) L (𝓝 0) := by
  have hm := combined_pos M
  have hh := ((H.thin.pow 2).const_mul (mass M)).div
    (((H.scaled_radius ht).const_mul (combined M)).pow 2) (by positivity)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div] at hh
  apply hh.congr
  intro i
  simp only [Pi.div_apply,recoil,← mu_radius]
  rw [mul_left_comm (combined M) (D i).ε,mul_pow (D i).ε,
    mul_comm (mass M),mul_div_mul_left _ _ (sq_pos_of_pos (D i).small).ne']

end Remote

end Far

end ThreeBody.Release
