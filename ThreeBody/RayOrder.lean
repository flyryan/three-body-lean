module

public import ThreeBody.RayTrack

/-! # On either side of the Euler ratio the middle fraction moves away from it -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Regular
variable (H : Regular M h T P)
include H

lemma dw (ht : t ∈ Icc 0 T) : HasDerivAt (fun u => W M (P.x u))
    (dW M (P.x t) * (P.rate t * P.p t)) t :=
  (W_deriv M (H.inside t ht)).comp t (H.dx t ht)

lemma product (ht : t ∈ Icc 0 T) : 0 ≤ P.p t * W M (P.x t) := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,H.rest,zero_mul]
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun u => P.rate u * P.v u/2) (Icc 0 T) :=
    (H.clock.mul H.radial).div_const _
  apply factor_nonneg hp (hc.mono hi) ((H.pc.mul H.Wc).mono hi)
  · simp [H.rest]
  intro u hu
  have hw := hi (Ioo_subset_Icc_self hu)
  refine ⟨_,(H.dp _ hw).mul (H.dw hw),?_⟩
  simp only [Pi.mul_apply]
  have := mul_nonneg (H.tick _ hw).le (add_nonneg (sq_nonneg (W M (P.x u)))
    (mul_nonneg (dW_pos M (H.inside _ hw)).le (sq_nonneg (P.p u))))
  linarith only [this]

lemma square_mono : MonotoneOn (fun u => W M (P.x u)^2) (Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (H.Wc.pow 2)
  · rw [interior_Icc]
    exact fun t ht => ((H.dw (Ioo_subset_Icc_self ht)).pow 2).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  have hw := Ioo_subset_Icc_self hu
  rw [((H.dw hw).pow 2).deriv]
  have ha := mul_nonneg (dW_pos M (H.inside _ hw)).le
    (mul_nonneg (H.tick _ hw).le (H.product hw))
  norm_num
  linarith only [ha]

lemma W_positive (ha : 0 < W M (P.x 0)) (ht : t ∈ Icc 0 T) : 0 < W M (P.x t) := by
  by_contra! hw
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1
    (H.Wc.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (W M (P.x t)) (W M (P.x 0))
      from ⟨hw,ha.le⟩)
  have h := H.square_mono H.start ⟨hu.1,hu.2.trans ht.2⟩ hu.1
  simp only [he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h
  exact (sq_pos_of_pos ha).not_ge h

lemma p_positive (ha : 0 < W M (P.x 0)) (ht : t ∈ Ioc 0 T) : 0 < P.p t := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun u => P.rate u * P.v u/2) (Icc 0 T) :=
    (H.clock.mul H.radial).div_const _
  apply factor_positive ht.1 (hc.mono hi) (H.pc.mono hi) H.rest.ge
  intro u hu
  have hw := hi (Ioo_subset_Icc_self hu)
  refine ⟨_,H.dp _ hw,?_⟩
  linarith only [mul_pos (H.tick _ hw) (H.W_positive ha hw)]

theorem rising (ha : 0 < W M (P.x 0)) : StrictMonoOn P.x (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) H.xc
  rw [interior_Icc]
  intro t ht
  have hc := Ioo_subset_Icc_self ht
  rw [(H.dx _ hc).deriv]
  exact mul_pos (H.tick _ hc) (H.p_positive ha (Ioo_subset_Ioc_self ht))

end Regular

end ThreeBody.Release.Cut
