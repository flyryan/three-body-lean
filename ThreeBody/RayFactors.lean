module

public import ThreeBody.RaySlopes
public import ThreeBody.RayIdentity

/-! # Integrating factors on a closed interval with interior derivative data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

open MeasureTheory
variable {f g : ℝ → ℝ}

lemma positive_weight (ht : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 T) ∧ (∀ t, 0 < w t) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt w (-w t * g t) t := by
  let z (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  have hc : ContinuousOn z (Icc 0 T) := by
    have hi : IntegrableOn g (uIcc 0 T) volume := by
      rw [uIcc_of_le ht.le]
      exact hg.integrableOn_Icc
    simpa only [uIcc_of_le ht.le] using intervalIntegral.continuousOn_primitive_interval hi
  refine ⟨fun t => exp (-z t),continuous_exp.comp_continuousOn hc.neg,fun _ => exp_pos _,?_⟩
  intro t he
  have hi : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le he.1.le]
    exact Icc_subset_Icc_right he.2.le
  have hd : HasDerivAt z (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.mono hi).intervalIntegrable
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t he)
      (hg.continuousAt (Icc_mem_nhds he.1 he.2))
  simpa only [mul_neg,neg_mul,Pi.neg_apply] using hd.neg.exp

lemma factor_nonneg (ht : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hc : ContinuousOn f (Icc 0 T)) (h0 : 0 ≤ f 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt f d t ∧ g t * f t ≤ d) : 0 ≤ f T := by
  obtain ⟨w,hw,hp,ha⟩ := positive_weight ht hg
  have he (t) (h : t ∈ Ioo 0 T) : ∃ d, HasDerivAt (fun u => w u*f u) d t ∧ 0 ≤ d := by
    obtain ⟨d,hd,hi⟩ := hd t h
    refine ⟨_,(ha t h).mul hd,?_⟩
    linarith only [mul_nonneg (hp t).le (sub_nonneg.mpr hi)]
  have hm : MonotoneOn (fun u => w u*f u) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hw.mul hc)
    · rw [interior_Icc]
      exact fun t h => (he t h).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t h
    obtain ⟨d,h₁,h₂⟩ := he t h
    change 0 ≤ deriv (fun u => w u*f u) t
    rwa [h₁.deriv]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (hp 0).le h0).trans
    (hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le)) (hp T)

lemma factor_positive (ht : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hc : ContinuousOn f (Icc 0 T)) (h0 : 0 ≤ f 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt f d t ∧ g t * f t < d) : 0 < f T := by
  obtain ⟨w,hw,hp,ha⟩ := positive_weight ht hg
  have hm : StrictMonoOn (fun u => w u*f u) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hw.mul hc)
    rw [interior_Icc]
    intro t h
    obtain ⟨d,hd,hi⟩ := hd t h
    rw [((ha t h).mul hd).deriv]
    linarith only [mul_pos (hp t) (sub_pos.mpr hi)]
  exact pos_of_mul_pos_right ((mul_nonneg (hp 0).le h0).trans_lt
    (hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht)) (hp T).le

end ThreeBody.Release.Cut
