module

public import ThreeBody.TiltEnergy

/-! # Separation from the distant body through the instant of alignment -/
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

lemma scaled_left (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => (D i).ε * left ((D i).q (τ i))) L (𝓝 1) :=
  H.scaled H.span_limit (fun i => ((D i).outer_bounds (ht i)).1)

lemma scaled_right (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => (D i).ε * right ((D i).q (τ i))) L (𝓝 1) :=
  H.scaled H.span_limit (fun i => ((D i).outer_bounds (ht i)).2)

lemma scaled_gap (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => (D i).ε * ‖x ((D i).q (τ i))‖) L (𝓝 0) := by
  apply tendsto_const_nhds.squeeze' H.extent
  · exact Eventually.of_forall (fun i => mul_nonneg (D i).small.le (norm_nonneg _))
  exact Eventually.of_forall (fun i =>
    mul_le_mul_of_nonneg_left ((D i).inner_bound (ht i)) (D i).small.le)

lemma scaled_radius (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => (D i).ε * radius M ((D i).q (τ i))) L (𝓝 1) := by
  apply H.scaled (H.span_limit.add H.span_limit)
  intro i
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((left_diff M _).trans ((D i).inner_bound (ht i)))
      ((D i).outer_bounds (ht i)).1)

lemma separation : ∀ᶠ i in L, ∀ t ∈ Icc 0 (D i).T,
    ‖x ((D i).q t)‖ < left ((D i).q t) ∧ ‖x ((D i).q t)‖ < right ((D i).q t) ∧
    0 < radius M ((D i).q t) := by
  apply every_site (fun i => ⟨0,left_mem_Icc.mpr (D i).first.time.le⟩)
  intro τ hτ
  filter_upwards [(H.scaled_gap hτ).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (H.scaled_left hτ).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    (H.scaled_right hτ).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    (H.scaled_radius hτ).eventually (lt_mem_nhds one_pos)] with i ha hl hr hy
  have he := (D i).small
  exact ⟨(mul_lt_mul_iff_right₀ he).mp (lt_trans ha hl),
    (mul_lt_mul_iff_right₀ he).mp (lt_trans ha hr),pos_of_mul_pos_right hy he.le⟩

lemma clear : ∀ᶠ i in L, (D i).Clear := by
  filter_upwards [H.separation] with i hi t ht
  exact ⟨(norm_nonneg _).trans_lt (hi _ ht).1,(norm_nonneg _).trans_lt (hi _ ht).2.1,
    (hi _ ht).2.2⟩

end Remote

end Far

end ThreeBody.Release
