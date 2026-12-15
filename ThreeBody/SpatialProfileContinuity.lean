module

public import ThreeBody.SpatialProfileExtrema

/-! # Approach either side of the two timing constants -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p d e : ℝ} {f : ℝ → Triple3}
lemma start_limit (a : ℝ) (hb : 0 < b) : Tendsto (start a) (𝓝 b) (𝓝 (start a b)) := by
  unfold start
  exact (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id)
    (by positivity : 1+b ≠ 0)).sqrt

lemma finish_limit (a : ℝ) (hb : b < 1) :
    Tendsto (finish a) (𝓝 b) (𝓝 (finish a b)) := by
  unfold finish
  exact (tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id)
    (sub_pos.mpr hb).ne').sqrt

lemma choose_pair {p : ℝ → Prop} (hb : 0 < b) (hb' : b < 1) (h : ∀ᶠ d in 𝓝 b, p d) :
    ∃ d e, 0 < d ∧ d < b ∧ b < e ∧ e < 1 ∧ p d ∧ p e := by
  obtain ⟨d,hd,h₁,h₂⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Iio b ∈ 𝓝[<] b)).and (((eventually_gt_nhds hb).and h).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e,he,h₃,h₄⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi b ∈ 𝓝[>] b)).and (((eventually_lt_nhds hb').and h).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,e,h₁,hd,he,h₃,h₂,h₄⟩

lemma short (hu : Tendsto u atTop (𝓝[>] H.tuned)) (z : ℝ) :
    Tendsto (fun j => z+10*√(u j-H.tuned)) atTop (𝓝 z) := by
  have hh := (((hu.mono_right nhdsWithin_le_nhds).sub_const H.tuned).sqrt.const_mul
    10).const_add z
  simpa only [sub_self,Real.sqrt_zero,mul_zero,add_zero] using hh

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
