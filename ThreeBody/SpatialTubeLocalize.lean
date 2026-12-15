module

public import ThreeBody.SpatialTubeMeasurable

/-! # Only the launches near the limiting velocity contribute to leading order -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable (H : Curve φ) {h : ℝ}

lemma thin (c : ℝ) {P : ℝ → Prop} (hp : ∀ᶠ k in 𝓝 H.tuned, P k) :
    ∃ N : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k ∈ tube H (3*c*h^3),
      k ∉ head H (3*c*h^3) N → P k := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨N,hN⟩ := (H.accumulates.eventually
    (gt_mem_nhds (show H.tuned < H.tuned+δ/2 by linarith))).exists
  have ht : Tendsto (fun h : ℝ => 3*c*h^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hsmall.pow 3).const_mul (3*c)
  refine ⟨N,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))] with h hh
  intro k hk hn
  obtain ⟨hl,hu⟩ := (cover H _ N hk).resolve_left hn
  apply hs
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- The physical threshold used for the rescaling. -/
def level (c h : ℝ) := (quadratic H*c^2)*h^6

variable {H}
lemma broad (g : Laws H c) (hh : 0 < h) :
    close φ (level H c h) ⊆ tube H (3*c*h^3) := by
  intro k hk
  obtain ⟨F,hF⟩ := to_min H hk
  have hl : 246/1000*(H.margin k)^2 ≤ closest F := (H.all_time F).1
  have hu := (quadratic_bounds H g.smooth).2
  have hc := g.positive
  change H.margin k ≤ _
  by_contra! hf
  have hq := pow_le_pow_left₀ (by positivity) hf.le 2
  unfold level at hF
  nlinarith only [hq,hl,hF,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ c^2*h^6 by positivity),show 0 ≤ c^2*h^6 by positivity]

lemma tube_scale (g : Laws H c) (ha : 0 < a) :
    Tendsto (fun h : ℝ => volume.real (tube H (c*(a*h)^3))/h^2)
      (𝓝[>] 0) (𝓝 (3*c*a^2)) := by
  have ht : Tendsto (fun h : ℝ => a*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hsmall.const_mul a,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos ha hh
  refine ((scaled g).comp ht |>.mul_const (a^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [Function.comp_apply]
  field_simp

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
