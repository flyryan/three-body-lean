module

public import ThreeBody.SpatialWaitScale

/-! # Probability before the transition and the residual event -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
theorem early (g : Laws H c) (hz : 0 < z) (hz' : z ≤ 1) :
    Tendsto (fun h : ℝ => volume.real (first φ z h (level H c h))/h^2)
      (𝓝[>] 0) (𝓝 (2*c*z)) := by
  have ha : ∀ x y : ℝ, x < 2*c*z → 2*c*z < y →
      ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (first φ z h (level H c h))/h^2 ∈ Ioo x y := by
    intro x y hx hy
    obtain ⟨a,b,ha,ha',hb,hl,hu⟩ := nearby c z hx hy
    obtain ⟨K,hK⟩ := sandwich_head g ha ha' hb
    have ht := (count_scaled hz c a).sub (prefix_limit c K)
    have hs := (count_scaled hz c b).add (prefix_limit c K)
    rw [sub_zero] at ht
    rw [add_zero] at hs
    filter_upwards [ht.eventually (lt_mem_nhds hl),hs.eventually (gt_mem_nhds hu),
      hK,separate_small g ha ha' hz hz'] with h hlo hhi hn he
    rw [←sub_div,←he] at hlo
    rw [←add_div] at hhi
    exact ⟨hlo.trans_le (div_le_div_of_nonneg_right (hn (Tube.cut z h)).1 (sq_nonneg _)),
      lt_of_le_of_lt (div_le_div_of_nonneg_right (hn (Tube.cut z h)).2 (sq_nonneg _)) hhi⟩
  rw [tendsto_order]
  exact ⟨fun x hx => (ha x (2*c*z+1) hx (by linarith)).mono fun _ h => h.1,
    fun y hy => (ha (2*c*z-1) y (by linarith) hy).mono fun _ h => h.2⟩

def late (φ : ℝ → ℝ) (N : ℕ) (R : ℝ) := close φ R \ within φ N R

lemma sum (H : Curve φ) (N : ℕ) (hR : R ≤ 1) :
    volume.real (within φ N R)+volume.real (late φ N R) = volume.real (close φ R) := by
  have ha := within_close H N R
  have hb : volume (late φ N R) ≠ ⊤ :=
    ne_top_of_le_ne_top (close_finite φ R) (measure_mono sdiff_subset)
  have he : within φ N R ∪ late φ N R = close φ R := by
    ext k
    change (k ∈ within φ N R ∨ k ∈ close φ R ∧ k ∉ within φ N R) ↔ _
    specialize ha (a:=k)
    tauto
  have hd : Disjoint (within φ N R) (late φ N R) := disjoint_left.mpr fun _ hw hl => hl.2 hw
  rw [←measureReal_union hd
    ((measurable_close H hR).diff (measurable_within H N R)) (finite_within H _ _) hb,he]

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
