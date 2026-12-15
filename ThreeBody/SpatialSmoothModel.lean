module

public import ThreeBody.SpatialSmoothCauchy

/-! # Uniform local linearization over a compact set of states -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
variable {A : Set X}

def Models (F : X → X) (x : X) (δ ε K : ℝ) :=
  ∃ L : X →L[ℝ] X, ‖L‖ ≤ K ∧ ∀ u ∈ Metric.ball x δ, ∀ v ∈ Metric.ball x δ,
    ‖F u - F v - L (u-v)‖ ≤ ε * ‖u-v‖

lemma centered (h : ContDiffAt ℝ 1 F x) (he : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Metric.ball x δ, ∀ v ∈ Metric.ball x δ,
      ‖F u-F v-fderiv ℝ F x (u-v)‖ ≤ ε*‖u-v‖ := by
  have hh := h.hasStrictFDerivAt (h.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hh.isLittleO he)
  refine ⟨δ,hd,?_⟩
  intro u hu v hv
  apply hb (a:=(u,v))
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt hu hv

theorem uniform_model (ha : IsCompact A) (h : ∀ x ∈ A, ContDiffAt ℝ 1 F x) :
    ∃ K > 0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, Models F x δ ε K := by
  obtain ⟨B,hb⟩ := ha.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) A from fun x hx =>
      ((h x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro ε he
  choose r hr hr' using (fun x : A => centered (h x x.property) he)
  have hc : A ⊆ ⋃ x : A, Metric.ball (x : X) (r x) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩
  obtain ⟨δ,hd,hu⟩ := lebesgue_number_lemma_of_metric ha (fun _ => Metric.isOpen_ball) hc
  refine ⟨δ,hd,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := hu x hx
  exact ⟨fderiv ℝ F a,(hb a a.property).trans (le_max_left _ _),
    fun u h₁ v h₂ => hr' a u (ha h₁) v (ha h₂)⟩

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
