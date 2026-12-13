module

public import ThreeBody.SpaceRayNorm
public import ThreeBody.SpatialContact

/-! # The same oriented direction at approach and departure -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

theorem Run.ray₁_limit (H : Run M e z) (hz : r₁ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).2.1 - (pos M (z s)).1))
      (𝓝[≠] t) (𝓝 (ray (z t).2.1)) := by
  have hp := (H.full t).1
  have hd := (H.full t).2
  have hv := H.valid t
  obtain ⟨hu,ha,hb,hx⟩ := hv.binary₁ hp hz
  have hu' : HasDerivAt (fun s => (z s).1.1) (β M e (z t) • X₁ M (z t)) t :=
    hd.fst.fst
  have hX : X₁ M (z t) ≠ 0 := hx
  have h := ray_slope hu' hu (smul_ne_zero (β_pos M e _).ne' hX)
  rw [ray_smul (β_pos M e _).ne',X₁,impact_ray _ (mul_pos (mul_pos (α₁_pos _) ha) hb) hu] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change unitEdge (Q (z s).1.1) = _
  rw [← (H.valid s).edges.1]
  rfl

theorem Run.ray₂_limit (H : Run M e z) (hz : r₂ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).2.2 - (pos M (z s)).2.1))
      (𝓝[≠] t) (𝓝 (ray (z t).2.2.1)) := by
  have hp := (H.full t).1
  have hd := (H.full t).2
  have hv := H.valid t
  obtain ⟨hu,ha,hb,hx⟩ := hv.binary₂ hp hz
  have hu' : HasDerivAt (fun s => (z s).1.2.1) (β M e (z t) • X₂ M (z t)) t :=
    hd.fst.snd.fst
  have hX : X₂ M (z t) ≠ 0 := hx
  have h := ray_slope hu' hu (smul_ne_zero (β_pos M e _).ne' hX)
  rw [ray_smul (β_pos M e _).ne',X₂,impact_ray _ (mul_pos (mul_pos (α₂_pos _) ha) hb) hu] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change unitEdge (Q (z s).1.2.1) = _
  rw [← (H.valid s).edges.2.1]
  rfl

theorem Run.ray₃_limit (H : Run M e z) (hz : r₃ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).1 - (pos M (z s)).2.2))
      (𝓝[≠] t) (𝓝 (ray (z t).2.2.2)) := by
  have hp := (H.full t).1
  have hd := (H.full t).2
  have hv := H.valid t
  obtain ⟨hu,ha,hb,hx⟩ := hv.binary₃ hp hz
  have hu' : HasDerivAt (fun s => (z s).1.2.2) (β M e (z t) • X₃ M (z t)) t :=
    hd.fst.snd.snd
  have hX : X₃ M (z t) ≠ 0 := hx
  have h := ray_slope hu' hu (smul_ne_zero (β_pos M e _).ne' hX)
  rw [ray_smul (β_pos M e _).ne',X₃,impact_ray _ (mul_pos (mul_pos (α₃_pos _) ha) hb) hu] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change unitEdge (Q (z s).1.2.2) = _
  rw [← (H.valid s).edges.2.2]


end ThreeBody.Space
