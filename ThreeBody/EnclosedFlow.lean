module

public import ThreeBody.LocalFlow

/-! # Picard existence with the closed-ball conclusion retained

This uses the fixed point underlying Mathlib's differential form of
Picard–Lindelöf. We keep the estimate on the entire solution and work
inside the time interval so that the derivatives are two-sided.
-/
@[expose] public section
noncomputable section
open Set Metric ODE
open scoped NNReal
namespace ThreeBody.Release
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : E → E} {x y : E} {T U : ℝ} {a r L K : ℝ≥0}

theorem enclosed_curve {lo hi : ℝ} {t₀ : Icc lo hi}
    (hf : IsPicardLindelof (fun _ => F) t₀ x a r L K)
    (hy : y ∈ closedBall x r) :
    ∃ z : ℝ → E, z t₀ = y ∧ (∀ u, z u ∈ closedBall x a) ∧
      ∀ u ∈ Ioo lo hi, HasDerivAt z (F (z u)) u := by
  obtain ⟨β,hβ⟩ := FunSpace.exists_isFixedPt_next hf hy
  have hb (u : ℝ) : β.compProj u ∈ closedBall x a :=
    β.compProj_mem_closedBall hf.mul_max_le
  refine ⟨β.compProj,?_,hb,?_⟩
  · rw [FunSpace.compProj_val,← hβ,FunSpace.next_apply₀]
  intro u hu
  have hd := hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    β.continuous_compProj.continuousOn (fun s _ => hb s) y (Ioo_subset_Icc_self hu)
  apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds hu.1 hu.2)
  apply hd.congr_of_mem _ (Ioo_subset_Icc_self hu)
  intro s hs
  nth_rw 1 [← hβ]
  rw [FunSpace.compProj_of_mem hs,FunSpace.next_apply]

theorem confined [ProperSpace E] (ht : 0 < T) (hu : T < U)
    (hf : ∀ p ∈ closedBall x a, ContDiffAt ℝ 1 F p)
    (hb : ∀ p ∈ closedBall x a, ‖F p‖ ≤ L)
    (hbudget : (L:ℝ)*U ≤ (a:ℝ)-r)
    (hy : y ∈ closedBall x r) :
    ∃ z : ℝ → E, z 0 = y ∧ ∀ t ∈ Icc 0 T,
      z t ∈ closedBall x a ∧ HasDerivAt z (F (z t)) t := by
  have hc : ContDiffOn ℝ 1 F (closedBall x a) := fun p hp => (hf p hp).contDiffWithinAt
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x _) (isCompact_closedBall _ _)
  have hp := ht.trans hu
  let t₀ : Icc (-U) U := ⟨0,neg_nonpos.mpr hp.le,hp.le⟩
  have H : IsPicardLindelof (fun _ => F) t₀ x a r L K :=
    IsPicardLindelof.of_time_independent hb hK (by simpa [t₀] using hbudget)
  obtain ⟨z,hz,hb',hd⟩ := enclosed_curve H hy
  exact ⟨z,hz,fun t h => ⟨hb' t,hd t ⟨(neg_lt_zero.mpr hp).trans_le h.1,h.2.trans_lt hu⟩⟩⟩

end ThreeBody.Release
