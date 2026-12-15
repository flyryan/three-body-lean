module

public import ThreeBody.SpatialSmoothDistance

/-! # Uniform dependence on a compact time interval by a first exit argument -/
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
variable {g h : ℝ → X}

lemma stays (hK : 0 < K) (hd : 0 < δ)
    (hF : ∀ t ∈ Icc 0 T, Models F (h t) δ 1 K)
    (hg : Solves F g T) (hh : Solves F h T)
    (h₀ : ‖g 0-h 0‖*exp ((K+1)*T) < δ) :
    ∀ t ∈ Icc 0 T, g t ∈ Metric.ball (h t) δ := by
  intro t ht
  rw [Metric.mem_ball,dist_eq_norm]
  by_contra! hn
  let A := {s : ℝ | s ∈ Icc 0 T ∧ δ ≤ ‖g s-h s‖}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const (hg.continuous.sub hh.continuous).norm)
    (fun _ h => h.1)
  obtain ⟨u,⟨hu,hb⟩,hmin⟩ := ha.exists_isLeast ⟨t,ht,hn⟩
  have hx (s : ℝ) (hs : s ∈ Ico 0 u) : g s ∈ Metric.ball (h s) δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact lt_of_not_ge fun he => hs.2.not_ge
      (hmin (show s ∈ A from ⟨⟨hs.1,hs.2.le.trans hu.2⟩,he⟩))
  have he := distance hF hg hh hu hx (fun _ _ => Metric.mem_ball_self hd)
  have hi := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ K+1))
  exact h₀.not_ge ((hb.trans he).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))

structure Family (F : X → X) (z : ℝ → ℝ → X) (k T : ℝ) : Prop where
  time : 0 ≤ T
  motion : ∀ᶠ a in 𝓝 k, Solves F (z a) T
  field : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F (z k t)
  starts : ∃ v, HasStrictDerivAt (fun a => z a 0) v k

namespace Family
variable (H : Family F z k T)
include H

lemma baseline : Solves F (z k) T := H.motion.self_of_nhds

lemma model : ∃ K > 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, Models F (z k t) δ ε K := by
  obtain ⟨K,hK,hF⟩ := uniform_model (F:=F) (isCompact_Icc.image_of_continuousOn H.baseline.continuous)
    (by rintro _ ⟨t,ht,rfl⟩;exact H.field t ht)
  refine ⟨K,hK,?_⟩
  intro ε he
  obtain ⟨δ,hd,hg⟩ := hF ε he
  exact ⟨δ,hd,fun t ht => hg _ ⟨t,ht,rfl⟩⟩

lemma together (he : 0 < ε) :
    ∀ᶠ a in 𝓝 k, Solves F (z a) T ∧ ∀ t ∈ Icc 0 T, z a t ∈ Metric.ball (z k t) ε := by
  obtain ⟨K,hK,hF⟩ := H.model
  obtain ⟨δ,hd,hg⟩ := hF 1 one_pos
  obtain ⟨v,hv⟩ := H.starts
  have hc := (hv.hasDerivAt.continuousAt.tendsto.sub_const (z k 0)).norm.mul_const
    (exp ((K+1)*T))
  rw [sub_self,norm_zero,zero_mul] at hc
  let d := min δ ε
  have h : 0 < d := lt_min hd he
  filter_upwards [H.motion,hc.eventually (gt_mem_nhds h)] with a ha hx
  refine ⟨ha,fun t ht => Metric.ball_subset_ball (min_le_right δ ε)
    (stays hK h ?_ ha H.baseline hx t ht)⟩
  intro t ht
  obtain ⟨L,hL,hl⟩ := hg t ht
  have hh := Metric.ball_subset_ball (x:=z k t) (min_le_left δ ε)
  exact ⟨L,hL,fun _ hu _ hv => hl _ (hh hu) _ (hh hv)⟩

end Family

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
