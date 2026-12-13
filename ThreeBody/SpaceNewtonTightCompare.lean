module

public import ThreeBody.SpaceNewtonTightBarrier

/-! # Compare vector errors by two integrations, including the first possible contact with the error bound. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

variable {f u₀ a₀ : ℝ → Triple3}
  (B₀ : Barrier q₀ q₁ q₂ q₃ q₄ C D₀)
  (fc : Continuous f) (h₀ : ‖f 0‖ < q₀) (h₁ : ‖u₀ 0‖ ≤ q₁)
  (hd : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ height q₀ q₁ q₂ q₃ q₄ x →
    HasDerivAt f (u₀ x) x ∧ HasDerivAt u₀ (a₀ x) x ∧ ‖a₀ x‖ ≤ D₀+C*‖f x‖)

include B₀ h₁ hd
lemma Barrier.speed (hx : x ∈ Icc (0:ℝ) 1)
    (hm : ∀ y ∈ Icc (0:ℝ) x, ‖f y‖ ≤ height q₀ q₁ q₂ q₃ q₄ y) :
    ∀ y ∈ Icc (0:ℝ) x, ‖u₀ y‖ ≤ pace q₁ q₂ q₃ q₄ y := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have he := fun y hy => (hd y (hs hy) (hm y hy)).2
  exact fun y hy => image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun y h => (he y h).1.continuousAt.continuousWithinAt)
    (fun y h => (he y (Ico_subset_Icc_self h)).1.hasDerivWithinAt)
    (by simpa [pace] using h₁) (pace_diff _ _ _ _) (fun y hy => by
      have h := Ico_subset_Icc_self hy
      exact (he y h).2.trans ((add_le_add_right
        (mul_le_mul_of_nonneg_left (hm y h) B₀.lip) _).trans (B₀.dominates (hs h)))) hy

include h₀
lemma Barrier.improve (hx : x ∈ Icc (0:ℝ) 1)
    (hm : ∀ y ∈ Icc (0:ℝ) x, ‖f y‖ ≤ height q₀ q₁ q₂ q₃ q₄ y) :
    ‖f x‖ < height q₀ q₁ q₂ q₃ q₄ x := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have he := fun y hy => (hd y (hs hy) (hm y hy)).1
  have hb := fun t => (height_diff q₀ q₁ q₂ q₃ q₄ t).sub_const (q₀ - ‖f 0‖)
  have he₀ : ‖f 0‖ ≤ height q₀ q₁ q₂ q₃ q₄ 0 - (q₀-‖f 0‖) := by simp [height]
  have hz := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun y h => (he y h).continuousAt.continuousWithinAt)
    (fun y h => (he y (Ico_subset_Icc_self h)).hasDerivWithinAt)
    he₀ hb (fun y h => B₀.speed h₁ hd hx hm y (Ico_subset_Icc_self h))
    (right_mem_Icc.mpr hx.1)
  exact hz.trans_lt (sub_lt_self _ (sub_pos.mpr h₀))

include fc
theorem Barrier.compare (hx : x ∈ Icc (0:ℝ) 1) :
    ‖f x‖ < height q₀ q₁ q₂ q₃ q₄ x ∧ ‖u₀ x‖ ≤ pace q₁ q₂ q₃ q₄ x := by
  let R := height q₀ q₁ q₂ q₃ q₄
  have hr : Continuous R := continuous_iff_continuousAt.mpr fun x =>
    (height_diff _ _ _ _ _ x).continuousAt
  have hs : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ < R t := by
    intro t ht
    by_contra! ht₀
    let S := {z : ℝ | R z ≤ ‖f z‖}
    have hi : IsClosed S := isClosed_le hr fc.norm
    obtain ⟨b,hb,hl⟩ := (isCompact_Icc.inter_right hi).exists_isLeast ⟨t,ht,ht₀⟩
    have hn : ‖f 0‖ - R 0 ≤ 0 := by simpa [R,height] using h₀.le
    have hp : 0 ≤ ‖f b‖ - R b := sub_nonneg.mpr hb.2
    obtain ⟨a,ha,hz⟩ := intermediate_value_Icc hb.1.1
      (fc.norm.sub hr).continuousOn ⟨hn,hp⟩
    have ha₀ : ‖f a‖ - R a = 0 := hz
    have ht₁ : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hb.1.2⟩
    have hn₁ : ∀ y ∈ Icc (0:ℝ) a, ‖f y‖ ≤ R y := by
      intro y hy
      rcases lt_or_eq_of_le hy.2 with h|rfl
      · by_contra! hbad
        exact (h.trans_le ha.2).not_ge (hl ⟨⟨hy.1,h.le.trans ht₁.2⟩,hbad.le⟩)
      exact (sub_eq_zero.mp ha₀).le
    exact (B₀.improve h₀ h₁ hd ht₁ hn₁).ne (sub_eq_zero.mp ha₀)
  exact ⟨hs x hx,B₀.speed h₁ hd hx (fun _ h => (hs _ ⟨h.1,h.2.trans hx.2⟩).le) x
    (right_mem_Icc.mpr hx.1)⟩

end Tight

end Newton

end ThreeBody.Space
