module

public import ThreeBody.SpatialTubeSandwich

/-! # The leading length of the set of near encounters -/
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

lemma prefix_limit (c : ℝ) (N : ℕ) :
    Tendsto (fun h : ℝ => 2*(3*c*h^3)*N/h^2) (𝓝[>] 0) (𝓝 0) := by
  have ht := hsmall.const_mul (6*c*N)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  have hh : 0 < h := hp
  field_simp
  ring

lemma around (c : ℝ) {x y : ℝ} (hx : x < 3*c) (hy : 3*c < y) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ x < 3*c*a^2 ∧ 3*c*b^2 < y := by
  have ht := ((hsmall.const_sub 1).pow 2).const_mul (3*c)
  have hs := ((hsmall.const_add 1).pow 2).const_mul (3*c)
  simp only [sub_zero,add_zero,one_pow,mul_one] at ht hs
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := ((ht.eventually (lt_mem_nhds hx)).and
    ((hs.eventually (gt_mem_nhds hy)).and
      ((hsmall.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin))).exists
  change 0 < d at h₃
  exact ⟨1-d,1+d,by linarith,by linarith,by linarith,hd,h₁⟩

theorem scaled_close (g : Laws H c) :
    Tendsto (fun h : ℝ => volume.real (close φ (level H c h))/h^2)
      (𝓝[>] 0) (𝓝 (3*c)) := by
  have ha : ∀ x y : ℝ, x < 3*c → 3*c < y →
      ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (close φ (level H c h))/h^2 ∈ Ioo x y := by
    intro x y hx hy
    obtain ⟨a,b,ha,ha',hb,hl,hu⟩ := around c hx hy
    obtain ⟨N,hN⟩ := sandwich g ha ha' hb
    have ht := (tube_scale g ha).sub (prefix_limit c N)
    have hs := (tube_scale g (zero_lt_one.trans hb)).add (prefix_limit c N)
    rw [sub_zero] at ht
    rw [add_zero] at hs
    filter_upwards [ht.eventually (lt_mem_nhds hl),hs.eventually (gt_mem_nhds hu),
      hN] with h hlo hhi hn
    rw [←sub_div] at hlo
    rw [←add_div] at hhi
    exact ⟨hlo.trans_le (div_le_div_of_nonneg_right hn.1 (sq_nonneg _)),
      lt_of_le_of_lt (div_le_div_of_nonneg_right hn.2 (sq_nonneg _)) hhi⟩
  rw [tendsto_order]
  exact ⟨fun x hx => (ha x (3*c+1) hx (by linarith)).mono fun _ h => h.1,
    fun y hy => (ha (3*c-1) y (by linarith) hy).mono fun _ h => h.2⟩

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
