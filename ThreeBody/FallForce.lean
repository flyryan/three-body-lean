module

public import ThreeBody.DirectedFall
public import ThreeBody.LoadMetric

/-! # Physical forces on both scalar coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

namespace Flat
open Submodule
variable {z w : ℝ → State E} {R B : ℝ → Form} {e f : E}

lemma pull_axis (he : ‖e‖ = 1) (hx : 0 < a) (h : f = a • e) :
    ⟪e,pull f⟫ = 1 / a^2 := by
  rw [pull,h,norm_smul,Real.norm_of_nonneg hx.le,he,mul_one,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  field_simp

namespace Directed
variable (D : Directed M h T F z R e)
include D

theorem force (ht : t ∈ Icc 0 T) :
    width e (M.accel (z t).1) = -Cut.g M (ratio e (z t).1) / (width e (z t).1)^2 ∧
    nearGap e (M.accel (z t).1) =
      (Cut.W M (ratio e (z t).1) - ratio e (z t).1 * Cut.g M (ratio e (z t).1)) /
        (width e (z t).1)^2 := by
  have h := (D.axis ht).1
  have hr := D.span_pos ht
  have hx := (D.ratio_mem ht).1
  have hb := sub_pos.mpr (D.ratio_mem ht).2
  have h₁ := pull_axis D.unit (D.left_pos ht) h.1
  have h₂ := pull_axis D.unit (D.right_pos ht) h.2
  have h₃ := pull_axis D.unit hr h.outer
  rw [(D.side_eq ht).1] at h₁
  rw [(D.side_eq ht).2] at h₂
  change ⟪e,(M.accel (z t).1).2.2 - (M.accel (z t).1).1⟫ = _ ∧
    ⟪e,(M.accel (z t).1).2.1 - (M.accel (z t).1).1⟫ = _
  unfold leftGap at h₁
  unfold rightGap at h₂
  simp only [Masses.accel,inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    h₁,h₂,h₃,Cut.g,Cut.W]
  constructor <;> field_simp <;> ring

lemma trace_load (ht : t ∈ Icc 0 T) :
    (loadAt F (z t).1).tr * scale (width e (z t).1)^2 = Cut.load M (ratio e (z t).1) := by
  have hr := D.span_pos ht
  have hx := (D.ratio_mem ht).1
  have hb := sub_pos.mpr (D.ratio_mem ht).2
  rw [load_trace D.frame D.unit,D.lengths ht]
  simp only [track,scale,mul_pow,sq_sqrt hr.le,Cut.load]
  field_simp
  ring

lemma binding (ht : t ∈ Icc 0 T) :
    M.binding (z t).1 = Cut.V M (ratio e (z t).1) / width e (z t).1 := by
  have hr := D.span_pos ht
  have hx := (D.ratio_mem ht).1
  have hb := sub_pos.mpr (D.ratio_mem ht).2
  change M.G*M.m₁*M.m₂/(distances (z t).1).1 + M.G*M.m₂*M.m₃/(distances (z t).1).2.1 +
    M.G*M.m₁*M.m₃/(distances (z t).1).2.2 = _
  rw [D.lengths ht]
  simp only [track,Cut.V]
  field_simp

end Directed

end Flat

end Edge

end ThreeBody.Release
