module

public import ThreeBody.EscapeOpenFastData

/-! # Velocity limits give the actual asymptotic direction of flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

variable {q w : ℝ → Bodies ℂ} {l : Filter ℝ}

theorem average_forward {x v : ℝ → ℂ} {V : ℂ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun t => t⁻¹ • x t) atTop (𝓝 V) := by
  let g : ℝ → ℂ := fun t => x t - t • V
  have hd (t : ℝ) : HasDerivAt g (v t-V) t := by
    have h := (hx t).sub ((hasDerivAt_id' t).smul_const V)
    rw [one_smul] at h
    exact h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp hv (ε/2) he))
  have hp : 0 < s := (hs s le_rfl).1
  have ht : Tendsto (fun t : ℝ => ‖g s‖/t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  filter_upwards [eventually_ge_atTop s,ht.eventually (gt_mem_nhds he)] with t hst hu
  have htp := hp.trans_le hst
  have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun u => v u-V)
    (a := s) (b := t) (C := ε/2) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u h => (dist_eq_norm _ _).symm.trans_le (hs u h.1).2.le) t (right_mem_Icc.mpr hst)
  rw [dist_eq_norm,show t⁻¹ • x t - V = t⁻¹ • g t by
    rw [show g t = x t - t • V from rfl,smul_sub,inv_smul_smul₀ htp.ne'],
    norm_smul_of_nonneg (inv_pos.mpr htp).le,inv_mul_lt_iff₀ htp]
  have h₂ := (div_lt_iff₀ htp).mp hu
  linarith only [h₁,h₂,norm_le_norm_sub_add (g t) (g s),mul_pos he hp]

theorem average_past {x v : ℝ → ℂ} {V : ℂ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : Tendsto v atBot (𝓝 V)) :
    Tendsto (fun t => t⁻¹ • x t) atBot (𝓝 V) := by
  have hd (t : ℝ) : HasDerivAt (fun t => -(x (-t))) (v (-t)) t := by
    have hh : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
    have hg := (HasDerivAt.scomp t (hx (-t)) hh).neg
    rw [neg_smul,one_smul,neg_neg] at hg
    exact hg
  have hh := (average_forward hd (hv.comp tendsto_neg_atTop_atBot)).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def,neg_neg,inv_neg,neg_smul,smul_neg] using hh

theorem Ballistic.positive_speed (B : Ballistic q w l) :
    ∃ s > 0, Tendsto (fun t => ‖(w t).2.2‖) l (𝓝 s) ∧
      Tendsto (fun t => ‖(q t).2.2‖ / |t|) l (𝓝 s) := by
  obtain ⟨V,hV,hv,hx⟩ := B
  have hp : 0 < ‖V‖ := (hV.trans_le (le_abs_self _)).trans_le (Complex.abs_im_le_norm V)
  refine ⟨‖V‖,hp,hv.norm,?_⟩
  simpa only [norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul] using hx.norm

end ThreeBody.Release.Escape
