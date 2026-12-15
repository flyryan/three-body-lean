module

public import ThreeBody.SpatialWaitTail

/-! # The conditional distribution of the first successful pass -/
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
/-- Fraction of the near-encounter launches seen at the given horizon. -/
def distribution (z : ℝ) :=
  if z ≤ 1 then 2*z/3 else 1-1/(3*z^2)

lemma full (g : Laws H c) (hz : 0 < z) :
    Tendsto (fun h : ℝ => volume.real (first φ z h (level H c h))/h^2)
      (𝓝[>] 0) (𝓝 (3*c*distribution z)) := by
  unfold distribution
  by_cases hu : z ≤ 1
  · rw [ite_eq_left hu,show 3*c*(2*z/3) = 2*c*z by ring]
    exact early g hz hu
  have hl := (scaled_close g).sub (late_limit g (lt_of_not_ge hu))
  rw [ite_eq_right hu,show 3*c*(1-1/(3*z^2)) = 3*c-c/z^2 by field_simp]
  refine hl.congr' ?_
  filter_upwards [small_enough H c] with h hh
  rw [←sub_div,←sum H (Tube.cut z h) hh,add_sub_cancel_right]
  rfl

lemma positive_den (g : Laws H c) :
    0 < 3*c ∧ ∀ R > (0:ℝ), 0 < volume.real (close φ R) := by
  have hc := g.positive
  refine ⟨by positivity,fun R hR => ?_⟩
  rw [←same_length H]
  exact visits H R hR

/-- Conditional probability among all successful launches. -/
def share (φ : ℝ → ℝ) (N : ℕ) (R : ℝ) :=
  volume.real (within φ N R) / volume.real (close φ R)

theorem scaled_share (g : Laws H c) (hz : 0 < z) :
    Tendsto (fun h : ℝ => share φ (Tube.cut z h) (level H c h))
      (𝓝[>] 0) (𝓝 (distribution z)) := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  have hh := (full g hz).div (scaled_close g) (by positivity)
  rw [mul_div_cancel_left₀ _ (show 3*c ≠ 0 by positivity)] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  have ht : 0 < h := hp
  simp only [Pi.div_apply,share,first]
  exact div_div_div_cancel_right₀ (by positivity : h^2 ≠ 0) _ _

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
