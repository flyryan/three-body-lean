module

public import ThreeBody.SpaceSharedFlight

/-! # Within a shared page the compactification height stays above half its target value -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {v : ℝ}

lemma log_height (H : Run M e z) (s : ℝ) :
    HasDerivAt (fun t => Real.log (globe M e z t).2.2) (-chi M e (globe M e z s)) s := by
  have h : HasDerivAt (fun t => (globe M e z t).2.2)
      (sphereField M e (globe M e z s)).2.2 s := (H.globe_deriv s).snd.snd
  have hp := (globe_positive M e z s).ne'
  have h' := h.log hp
  rwa [sphere_height,mul_div_cancel_right₀ _ hp] at h'

lemma height_radius (H : Run M e z) (hst : |s-t| ≤ 2*width M e) :
    (globe M e z s).2.2 / 2 ≤ (globe M e z t).2.2 := by
  have hw := fieldWeight_pos M e
  have hl : ‖Real.log (globe M e z s).2.2 - Real.log (globe M e z t).2.2‖ ≤
      39 * fieldWeight M e * ‖s-t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (log_height H a).hasDerivWithinAt)
      (fun a _ => by
        rw [norm_neg]
        exact Meter.norm_major (budget_chi M e) (globe_bound M e z a))
      convex_univ (mem_univ t) (mem_univ s)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hl
  have h := (le_abs_self _).trans (hl.trans
    (mul_le_mul_of_nonneg_left hst (by positivity)))
  have h' : 39*fieldWeight M e*(2*width M e) = 78 / 20480 := by
    unfold width
    field_simp
    norm_num
  rw [h'] at h
  have hs := globe_positive M e z s
  have ht := globe_positive M e z t
  rw [← Real.log_le_log_iff (by positivity) ht,Real.log_div hs.ne' (by norm_num)]
  linarith only [h,binary_ternary_logs.1]

theorem page_height (H : Run M e z) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hb : b ≤ (refocus M e z s u).2.2) :
    b/2 ≤ (refocus M e z s v).2.2 := by
  apply (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2)).trans
  apply height_radius H
  rw [add_sub_add_left_eq_sub]
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (half_width (width_pos M e) hu) (half_width (width_pos M e) hv)

end Shared
end Horizon

end ThreeBody.Space
