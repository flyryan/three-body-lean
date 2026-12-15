module

public import ThreeBody.SpatialWeightHead

/-! # Localizing all close launches away from finitely many contacts -/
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
lemma coarse (H : Curve φ) (hR : 0 < R) : close φ R ⊆ tube H (3*√R) := by
  intro k hk
  obtain ⟨F,hF⟩ := to_min H hk
  have hl : 246/1000*(H.margin k)^2 < R := (H.all_time F).1.trans_lt hF
  change H.margin k ≤ _
  by_contra! hh
  have hh' := pow_le_pow_left₀ (show 0 ≤ 3*√R by positivity) hh.le 2
  rw [mul_pow, sq_sqrt hR.le] at hh'
  linarith

lemma gather {H : Curve φ} (hu : U ∈ 𝓝 H.tuned) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in 𝓝[>] 0, close φ R \ head H (3*√R) N ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨N,hN⟩ := (H.accumulates.eventually
    (gt_mem_nhds (show H.tuned < H.tuned+δ/2 by linarith))).exists
  have ht := (tendsto_nhdsWithin_iff.mp (radius (show (0:ℝ)<3 by norm_num))).1
  refine ⟨N,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)),
    self_mem_nhdsWithin] with R hh hr
  rintro k ⟨hk,hn⟩
  obtain ⟨hl,hu'⟩ := (cover H _ N (coarse H hr hk)).resolve_left hn
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

lemma around_contact (H : Curve φ) (n : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Icc (H.contact n-r) (H.contact n+r) ⊆ close φ (r^2) := by
  filter_upwards [self_mem_nhdsWithin,hsmall.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with r hr hs
  have hr' : 0 < r := hr
  intro k hk
  have hk' : |k| ≤ 1/100 := by
    have ht := abs_le.mp (H.tight n)
    rw [mem_Icc] at hk
    rw [abs_le];constructor <;> linarith
  obtain ⟨G⟩ := H.pull hk'
  have hl : H.margin k ≤ r := by
    apply (H.margin_pass k n).trans
    rw [mem_Icc] at hk
    rw [abs_le];constructor <;> linarith
  refine from_min G ((H.all_time G).2.trans_lt ?_)
  linarith only [pow_le_pow_left₀ (H.nonnegative k) hl 2, sq_pos_of_pos hr']

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
