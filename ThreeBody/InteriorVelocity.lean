module

public import ThreeBody.InteriorArrival

/-! # A rigid motion fixing an ordinary triangle also fixes the velocities of a fall from rest -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Axis

lemma vector_cancel {u w : E} (ha : 0 < a) (hw : a • u = a • w) : u = w := by
  rw [← inv_smul_smul₀ ha.ne' u,hw,inv_smul_smul₀ ha.ne']

lemma center_equation (M : Masses) (V : Bodies E) (he : M.center V = 0) :
    M.m₁ • V.1 + M.m₂ • V.2.1 + M.m₃ • V.2.2 = 0 :=
  vector_cancel (inv_pos.mpr M.total_pos) (by rw [smul_zero];exact he)

lemma fixed_velocity (R : E ≃ₗᵢ[ℝ] E) (h₁ : R (x V) = x V)
    (h₂ : R (y M V) = y M V) (hv : M.center V = 0) :
    placeAt R 0 V = V := by
  have ha : y M V = M.total • V.1 := by
    have hw : y M V = M.total • V.1 -
        (M.m₁ • V.1 + M.m₂ • V.2.1 + M.m₃ • V.2.2) := by
      unfold y x rightGap Masses.total
      module
    rw [hw,center_equation M V hv,sub_zero]
  have hf : R V.1 = V.1 := vector_cancel M.total_pos (by
    rw [← map_smul,← ha,h₂])
  have hs : R V.2.1 = V.2.1 := by
    have hh : (M.m₂+M.m₃) • R (V.1-V.2.1) = (M.m₂+M.m₃) • (V.1-V.2.1) := by
      rw [y,map_sub,map_smul,map_smul,h₁] at h₂
      exact sub_left_injective h₂
    have hg := vector_cancel (add_pos M.h₂ M.h₃) hh
    rw [map_sub,hf] at hg
    exact sub_right_injective hg
  have hw : R V.2.2 = V.2.2 := by
    rw [x,rightGap,map_sub,hs] at h₁
    exact sub_left_injective h₁
  simp [placeAt,hf,hs,hw]

lemma fixed_at (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    {R : E ≃ₗᵢ[ℝ] E} {p : E} (he : placeAt R p (q t) = q t) :
    placeAt R 0 (v t) = v t := by
  have h₁ : R (x (q t)) = x (q t) := by rw [x,← place_right R p,he]
  have h₂ : R (y M (q t)) = y M (q t) := by
    have hh := place_left R p (q t)
    rw [he,leftGap] at hh
    have hk : R ((q t).1 - (q t).2.1) = (q t).1 - (q t).2.1 := by
      rw [← neg_sub (q t).2.1 (q t).1,map_neg,← hh]
    rw [y,map_sub,map_smul,hk,map_smul,h₁]
  obtain ⟨hx,hy⟩ := H.resolve ht
  apply fixed_velocity R _ _ (H.stationary ht)
  · rw [hx,map_add,map_smul,h₁,map_smul,h₂]
  rw [hy,map_add,map_smul,h₁,map_smul,h₂]

end Slice

end ThreeBody.Release
