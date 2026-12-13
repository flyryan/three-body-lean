module

public import ThreeBody.SpatialInertia

/-! # Bounding a velocity on the last visit to a close-pair region -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma last_visit {g : ℝ → ℝ} (hc : Continuous g) (ht : S ≤ T) (hd : g T ≤ d) :
    ∃ s ∈ Icc S T, (s = S ∨ g s = d) ∧ ∀ u ∈ Icc s T, g u ≤ d := by
  let A := {s ∈ Icc S T | s = S ∨ g s = d}
  have ha : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_singleton.union (isClosed_eq hc continuous_const))
  obtain ⟨s,hs,hh⟩ := ha.exists_isMaxOn
    (show A.Nonempty from ⟨S,left_mem_Icc.mpr ht,Or.inl rfl⟩) continuousOn_id
  refine ⟨s,hs.1,hs.2,?_⟩
  intro u hu
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hu.2 hc.continuousOn ⟨hd,h.le⟩
  have he : r ≤ s := hh (show r ∈ A from ⟨⟨hs.1.1.trans (hu.1.trans hr.1),hr.2⟩,Or.inr hr'⟩)
  exact h.ne (hr'.symm.trans (congrArg g (le_antisymm (he.trans hu.1) hr.1)))

lemma Run.impulse (H : Run M e z) {f : ℝ → E} {F : ℝ → E} (hs : 0 ≤ s) (ht : s ≤ t)
    (hb' : 0 ≤ b) (hc : ContinuousOn f (Icc s t))
    (hf : ∀ u ∈ Ioo s t, Clear z u → HasDerivAt f (tick M e (z u) • F u) u)
    (hb : ∀ u ∈ Ioo s t, Clear z u → ‖F u‖ ≤ b) :
    ‖f t - f s‖ ≤ b * (clock M e z t - clock M e z s) := by
  let v := f t - f s
  have h (x : E) : b * ‖x‖ * clock M e z s - ⟪x,f s⟫ ≤
      b * ‖x‖ * clock M e z t - ⟪x,f t⟫ := by
    apply (H.pieces t).compare hs le_rfl ht
      ((continuousOn_const.mul H.clock_cont.continuousOn).sub (continuousOn_const.inner hc))
    intro u hu hv
    have hi := (hasDerivAt_const u x).inner ℝ (hf u hu hv)
    have hd := ((H.clock_deriv u).const_mul (b*‖x‖)).sub hi
    refine ⟨_,?_,hd⟩
    rw [inner_zero_left,add_zero,real_inner_smul_right]
    have hx := (real_inner_le_norm x (F u)).trans
      (mul_le_mul_of_nonneg_left (hb u hu hv) (norm_nonneg x))
    linarith only [mul_le_mul_of_nonneg_right hx (tick_nn M e (z u))]
  rcases eq_or_ne v 0 with he|he
  · change ‖v‖ ≤ _
    rw [he,norm_zero]
    exact mul_nonneg hb' (sub_nonneg.mpr (H.increasing.monotone ht))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  have heq : ‖v‖ * ‖f t - f s‖ = ⟪v,f t⟫ - ⟪v,f s⟫ := by
    rw [←inner_sub_right]
    exact (sq ‖v‖).symm.trans (real_inner_self_eq_norm_sq v).symm
  rw [heq]
  linarith only [h v]

lemma Run.visit (H : Run M e z) {f : ℝ → E} {F : ℝ → E} {g : ℝ → ℝ}
    (hg : Continuous g) (hs : 0 ≤ S) (ht : S ≤ T) (hd : g T ≤ d)
    (hc : ∀ u ≥ S, g u ≤ d → ContinuousAt f u)
    (hf : ∀ u ≥ S, g u ≤ d → Clear z u → HasDerivAt f (tick M e (z u) • F u) u)
    (hb : ∀ u ≥ S, g u ≤ d → Clear z u → ‖F u‖ ≤ b)
    (he : ∀ u ≥ S, g u = d → ‖f u‖ ≤ a)
    (hb' : 0 ≤ b) (hT : clock M e z T ≤ c) :
    ‖f T‖ ≤ max ‖f S‖ a + b * c := by
  obtain ⟨s,hs',h₀,h⟩ := last_visit hg ht hd
  have hi := H.impulse (F := F) (f := f) (hs.trans hs'.1) hs'.2 hb'
    (fun u hu => (hc u (hs'.1.trans hu.1) (h _ hu)).continuousWithinAt)
    (fun u hu => hf u (hs'.1.trans hu.1.le) (h _ (Ioo_subset_Icc_self hu)))
    (fun u hu => hb u (hs'.1.trans hu.1.le) (h _ (Ioo_subset_Icc_self hu)))
  have hi' : ‖f s‖ ≤ max ‖f S‖ a := by
    rcases h₀ with rfl|h₀
    · exact le_max_left _ _
    exact (he s hs'.1 h₀).trans (le_max_right _ _)
  have hp := H.increasing.monotone (hs.trans hs'.1)
  rw [clock_zero] at hp
  have hh := mul_le_mul_of_nonneg_left ((sub_le_self _ hp).trans hT) hb'
  linarith only [hi,hi',hh,norm_sub_norm_le (f T) (f s)]

end ThreeBody.Space
