module

public import ThreeBody.SpaceFieldLip

/-! # Quantitative stability of a real step in either direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- Control one step by the maximum deviation on a symmetric interval.
The constant η allows an additional error in the differential equation. -/
lemma short_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {r K η t : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hk : K*r < 1)
    (df : ∀ s ∈ Icc (-r) r, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (-r) r, ‖g s‖ ≤ K*‖f s‖+η)
    (ht : |t| ≤ r) : ‖f t‖ ≤ (‖f 0‖ + η*r)/(1-K*r) := by
  have hr := (abs_nonneg _).trans ht
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  have hc : ContinuousOn (fun s => ‖f s‖) (Icc (-r) r) :=
    (show ContinuousOn f (Icc (-r) r) from fun s hs =>
      (df s hs).continuousAt.continuousWithinAt).norm
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hc
  have hb : ∀ s ∈ Icc (-r) r, ‖g s‖ ≤ K*‖f a‖+η := by
    intro s hs
    exact (hg s hs).trans (add_le_add (mul_le_mul_of_nonneg_left (hmax hs) hK) le_rfl)
  have hx : ‖f a - f 0‖ ≤ (K*‖f a‖+η)*r := by
    have hn : ‖a-0‖ ≤ r := by rw [sub_zero,Real.norm_eq_abs]; exact abs_le.mpr ha
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (df s hs).hasDerivWithinAt) hb (convex_Icc _ _) h0 ha).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  refine (show ‖f t‖ ≤ ‖f a‖ from hmax (abs_le.mp ht)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  linarith only [hx,norm_le_norm_sub_add (f a) (f 0)]

variable {M : Masses} {e t : ℝ} {v w : ℝ → Sphere}

theorem step_lip_tight
    (dv : ∀ s, HasDerivAt v (sphereField M e (v s)) s) (bv : ∀ s, ‖v s‖ ≤ 1)
    (dw : ∀ s, HasDerivAt w (sphereField M e (w s)) s) (bw : ∀ s, ‖w s‖ ≤ 1)
    (ht : |t| ≤ width M e) :
    ‖v t - w t‖ ≤ (20480/19994:ℝ) * ‖v 0 - w 0‖ := by
  let K := 486 * fieldWeight M e
  have hp := fieldWeight_pos M e
  have hk : K * width M e = 486/20480 := by
    unfold K width
    field_simp
  have h := short_growth (f := fun s => v s - w s)
    (g := fun s => sphereField M e (v s) - sphereField M e (w s)) (K := K) (η := 0)
    (by unfold K; positivity) le_rfl (by rw [hk]; norm_num)
    (fun s _ => (dv s).sub (dw s)) (fun s _ => by
      rw [add_zero]; exact sphereField_lip (bv s) (bw s)) ht
  rw [hk,zero_mul,add_zero] at h
  exact h.trans_eq (by ring)

theorem step_lip
    (dv : ∀ s, HasDerivAt v (sphereField M e (v s)) s) (bv : ∀ s, ‖v s‖ ≤ 1)
    (dw : ∀ s, HasDerivAt w (sphereField M e (w s)) s) (bw : ∀ s, ‖w s‖ ≤ 1)
    (ht : |t| ≤ width M e) :
    ‖v t - w t‖ ≤ 2 * ‖v 0 - w 0‖ :=
  (step_lip_tight dv bv dw bw ht).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

end ThreeBody.Space
