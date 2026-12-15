module

public import ThreeBody.SpatialWeightScale

/-! # Small neighborhoods of finitely many isolated contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
lemma measurable_head (H : Curve φ) (ρ : ℝ) (N : ℕ) :
    MeasurableSet (head H ρ N) := by
  induction N with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact ih.union measurableSet_Icc

lemma thin_length (H : Curve φ) (N : ℕ) :
    Tendsto (fun R : ℝ => volume.real (head H (3*√R) N)/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := root_ratio.const_mul ((6:ℝ)*N)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with R hr
    have hr' : 0 < R := hr
    exact div_nonneg measureReal_nonneg (by positivity)
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  refine (div_le_div_of_nonneg_right (head_bound H N (show 0 ≤ 3*√R by positivity))
    (show 0 ≤ R^((1:ℝ)/3) by positivity)).trans (le_of_eq ?_)
  ring

omit [IsFiniteMeasure μ] in
lemma Sparse.thin_mass (hs : Sparse H μ) (N : ℕ) :
    Tendsto (fun R : ℝ => μ.real (head H (3*√R) N)/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 0) := by
  induction N with
  | zero => simp [head]
  | succ n ih =>
    have ht := ih.add (isolated_scale (hs n) (show (0:ℝ) < 3 by norm_num))
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with R hr
      have hr' : 0 < R := hr
      exact div_nonneg measureReal_nonneg (by positivity)
    filter_upwards [self_mem_nhdsWithin] with R hr
    have hr' : 0 < R := hr
    rw [head,←add_div]
    exact div_le_div_of_nonneg_right (measureReal_union_le ..) (by positivity)

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
