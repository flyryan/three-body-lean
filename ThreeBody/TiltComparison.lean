module

public import ThreeBody.TiltSymmetry

/-! # Two nearly identical start angles with opposite outcomes and a factor of 49 -/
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

lemma asymmetry_ne (hm : M.m₂ ≠ M.m₃) : asymmetry M ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hm.symm) (combined_pos M).ne'

lemma angle_zeros (M : Masses) (hq : triangle Q) :
    tilt M Q = 0 ↔ ⟪x Q,y M Q⟫ = 0 := by
  rw [tilt,div_eq_zero_iff,or_iff_left (ratio_pos M hq).ne',cosine,div_eq_zero_iff,
    or_iff_left (mul_pos (inner_pos hq) (outer_pos M hq)).ne']

omit [InnerProductSpace ℝ E] in
lemma InOrder.scale (h : InOrder Q c) (hk : 0 < k) :
    InOrder Q (k*c) := ⟨h.1,fun hp => h.2.1 (pos_of_mul_pos_right hp hk.le),
      fun hn => h.2.2 (lt_of_not_ge fun hp => hn.not_ge (mul_nonneg hk.le hp))⟩

variable [CompleteSpace E] {Z W : ι → Bodies E}

/-- With unequal masses, the body in the middle is the heavier pair member
for perpendicular Jacobi vectors and the lighter one for equal outer arms. -/
theorem opposite (hm : M.m₂ ≠ M.m₃) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hp : ∀ i, ⟪x (Z i), y M (Z i)⟫ = 0) (hw : ∀ i, triangle (W i))
    (hf : Tendsto (fun i => ratio M (W i)) L (𝓝 0))
    (hh : ∀ i, left (W i) = right (W i)) :
    ∀ᶠ i in L, InOrder (landing M (Z i)) (M.m₃-M.m₂) ∧
      InOrder (landing M (W i)) (M.m₂-M.m₃) := by
  have hn := asymmetry_ne hm
  have hs : 0 ≠ switch M := by
    unfold switch
    exact Ne.symm (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hn)) (by norm_num))
  have ht : -asymmetry M / 2 ≠ switch M := by unfold switch; intro h; apply hn; linarith only [h]
  have hZ := oriented M hz he (tendsto_const_nhds.congr
    (fun i => ((angle_zeros M (hz i)).mpr (hp i)).symm)) hs
  have hW := oriented M hw hf (tendsto_const_nhds.congr
    (fun i => ((isosceles M (hw i)).mp (hh i)).symm)) ht
  filter_upwards [hZ,hW] with i h₁ h₂
  have hc := combined_pos M
  constructor
  · have h := h₁.scale (show 0 < 16*combined M/7 by positivity)
    rwa [show 16*combined M/7*(0-switch M) = M.m₃-M.m₂ by
      unfold switch asymmetry; field_simp; ring] at h
  have h := h₂.scale (show 0 < 16*combined M by positivity)
  rwa [show 16*combined M*(-asymmetry M/2-switch M) = M.m₂-M.m₃ by
    unfold switch asymmetry; field_simp; ring] at h

theorem equal_arm_limit (M : Masses) (hw : ∀ i, triangle (W i))
    (hf : Tendsto (fun i => ratio M (W i)) L (𝓝 0))
    (hh : ∀ i, left (W i) = right (W i)) :
    Tendsto (fun i => remaining M (W i) / ratio M (W i)^8) L
      (𝓝 (amplitude M ^2 * asymmetry M ^2 / 512)) := by
  have ht := eighth M hw hf (tendsto_const_nhds.congr
    (fun i => ((isosceles M (hw i)).mp (hh i)).symm))
  convert! ht using 2
  unfold switch
  ring

/-- Compare the fractions of the starting gap remaining at first alignment.
Match the initial ratio of inner separation to outer Jacobi distance. -/
theorem forty_nine (hm : M.m₂ ≠ M.m₃) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hp : ∀ i, ⟪x (Z i), y M (Z i)⟫ = 0) (hw : ∀ i, triangle (W i))
    (hr : ∀ i, ratio M (Z i) = ratio M (W i))
    (hh : ∀ i, left (W i) = right (W i)) :
    Tendsto (fun i => remaining M (Z i) / remaining M (W i)) L (𝓝 49) := by
  have hf := he.congr hr
  have hn := asymmetry_ne hm
  have ha := amplitude_pos M
  have h := (perpendicular M hz he hp).div (equal_arm_limit M hw hf hh) (by positivity)
  rw [show (amplitude M ^2 * switch M ^2 / 2) / (amplitude M ^2 * asymmetry M ^2 / 512)
      = 49 by unfold switch; field_simp; ring] at h
  apply h.congr
  intro i
  simp only [Pi.div_apply,← hr]
  exact div_div_div_cancel_right₀ (pow_ne_zero 8 (ratio_pos M (hz i)).ne') _ _

end Far

end ThreeBody.Release
