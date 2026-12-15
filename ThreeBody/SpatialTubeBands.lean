module

public import ThreeBody.SpatialTubeCut

/-! # Intervals separate before the cutoff and overlap afterwards -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ}

lemma hsmall : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma initial (H : Curve φ) (c : ℝ) (N : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i < N, 2*(c*h^3) < Spacing.width H i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hh : Tendsto (fun h : ℝ => 2*(c*h^3)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hsmall.pow 3).const_mul c).const_mul 2
    filter_upwards [ih,hh.eventually (gt_mem_nhds (positive_width H N))] with h hi hf
    intro i hN
    rcases Nat.lt_succ_iff_lt_or_eq.mp hN with ha|rfl
    · exact hi i ha
    exact hf

lemma eventual_left (g : Laws H c) (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i < cut a h, 2*(c*h^3) < Spacing.width H i := by
  have hc := g.positive
  have hl : 2*c*a^3 < 2*c := mul_lt_of_lt_one_right (by positivity)
    (pow_lt_one₀ ha.le ha' (by decide))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (g.spacing.eventually (lt_mem_nhds hl))
  filter_upwards [initial H c N,self_mem_nhdsWithin] with h hs hp
  intro i hi
  rcases lt_or_ge i N with hlt|hge
  · exact hs i hlt
  have hh : 0 < h := hp
  have hk := left_scale ha hh hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((i:ℝ)+1)^3 by positivity)
  calc
    _ = 2*c*(h*((i:ℝ)+1))^3 := by ring
    _ ≤ 2*c*a^3 := by gcongr
    _ < _ := hN i hge

lemma eventual_right (g : Laws H c) (hb : 1 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i ≥ cut b h, Spacing.width H i ≤ 2*(c*h^3) := by
  have hc := g.positive
  have hb' : 0 < b := zero_lt_one.trans hb
  have hl : 2*c < 2*c*b^3 := lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hb (by decide))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (g.spacing.eventually (gt_mem_nhds hl))
  filter_upwards [(cut_top hb').eventually (eventually_ge_atTop N),
    self_mem_nhdsWithin] with h hs hp
  intro i hi
  have hh : 0 < h := hp
  have hk := right_scale hh hi
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+1)^3 by positivity)
  calc
    _ ≤ 2*c*b^3 := (hN i (hs.trans hi)).le
    _ ≤ 2*c*(h*((i:ℝ)+1))^3 := by gcongr
    _ = _ := by ring

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
