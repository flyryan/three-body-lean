module

public import ThreeBody.BrakeLimit

/-! # Velocities have finite limits at ordinary endpoints for every choice of initial velocity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

theorem bounded_velocity_limit [CompleteSpace E] (hT : 0 < T)
    (hc : ContinuousOn q (Icc 0 T))
    (hn : ∀ s ∈ Ico 0 T, HasDerivAt v (M.accel (q s)) s)
    (ho : Sundman.ordinary (q T)) : ∃ W, Tendsto v (𝓝[<] T) (𝓝 W) := by
  let K := ‖M.accel (q T)‖+1
  have hk : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hh : ∀ᶠ u in 𝓝[<] T, ‖M.accel (q u)‖ < K :=
    ((accel_regular M ho).continuousAt.tendsto.comp (end_tendsto hT hc)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hT (show r < T from hr))
  have h₀ := (le_max_left _ _).trans_lt hs
  have h₁ := (le_max_right _ _).trans_lt hs
  apply register_end hs' (mul_pos hT (sq_pos_of_pos hk))
  intro a b ha hb hab
  have hc : Icc a b ⊆ Ico 0 T := fun _ hu => ⟨h₀.le.trans (ha.trans hu.1),hu.2.trans_lt hb⟩
  have hv : ‖v b-v a‖ ≤ K * (b-a) := by
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun _ hu => (hn _ (hc hu)).continuousAt.continuousWithinAt)
      (fun _ hu => (hn _ (hc (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu => (show ‖M.accel (q u)‖ < K from
        h ⟨h₁.trans_le (ha.trans hu.1),hu.2.trans hb⟩).le) b (right_mem_Icc.mpr hab.le)
  apply (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
  have hu : b-a ≤ T := by linarith only [h₀,ha,hb]
  have hp := mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg K))
  linarith only [hp]

end ThreeBody.Release
