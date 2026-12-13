module

public import ThreeBody.SpaceMeterFlow

/-! # A quarter interval on which the small root has a positive lower bound -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

/-- Compare the chord with the tangent at the initial point. -/
lemma chord {u f : ℝ → U} (h : ∀ r, HasDerivAt u (f r) r)
    (hf : ∀ r ∈ Icc s (s+t), ‖f r - f s‖ ≤ L/4)
    (hs : L/2 ≤ ‖f s‖) (hx : x ∈ Icc s (s+t)) (hy : y ∈ Icc s (s+t)) (hxy : x ≤ y) :
    (y-x)*(L/4) ≤ ‖u y - u x‖ := by
  have hd (r : ℝ) : HasDerivAt (fun a => u a - a • f s) (f r - f s) r := by
    have h₁ := (hasDerivAt_id' r).smul_const (f s)
    rw [one_smul] at h₁
    exact (h r).sub h₁
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hf (convex_Icc _ _) hx hy
  have hn := norm_le_norm_sub_add ((y-x) • f s) (u y - u x)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at hn
  simp only [sub_sub_sub_comm,← sub_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hxy)] at he
  linarith only [he,hn,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hxy)]

/-- If the first quarter contains a small value, the entire last quarter
is large. This avoids selecting a direction for the colliding pair. -/
lemma quarter {u f : ℝ → U} (h : ∀ r, HasDerivAt u (f r) r)
    (hP : 0 < P) (hL : 0 < L) (ht : 0 < t)
    (hr : 131072*(P+L)^2*t ≤ L)
    (hs : L ≤ ‖f s‖ + 57*P*‖u s‖)
    (hu : ∀ x ∈ Icc s (s+t), ‖u x - u s‖ ≤ 51*P*t)
    (hf : ∀ x ∈ Icc s (s+t), ‖f x - f s‖ ≤ 486*P*(51*P*t)) :
    ∃ a, s ≤ a ∧ a+t/4 ≤ s+t ∧ ∀ y ∈ Icc a (a+t/4), L/16*t ≤ ‖u y‖ := by
  by_cases hd : ∀ x ∈ Icc s (s+t/4), L/16*t ≤ ‖u x‖
  · exact ⟨s,le_rfl,by linarith,hd⟩
  push Not at hd
  obtain ⟨x,⟨hxl,hxr⟩,hxu⟩ := hd
  have hx : x ∈ Icc s (s+t) := ⟨hxl,by linarith only [hxr,ht]⟩
  obtain ⟨h₁,h₂⟩ := rate_budget hP hL ht hr
  have hnear : ‖u s‖ ≤ L/16*t + 51*P*t := by
    have hn := norm_le_norm_sub_add (u s) (u x)
    rw [norm_sub_rev] at hn
    linarith only [hu x hx,hxu,hn]
  have hstart : L/2 ≤ ‖f s‖ := by
    linarith only [hs,h₂,mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 57*P)]
  refine ⟨s+3*t/4,by linarith,by linarith,?_⟩
  rintro y ⟨hyl,hyr⟩
  have hy : y ∈ Icc s (s+t) := ⟨by linarith,by linarith⟩
  have hxy : t/2 ≤ y-x := by linarith only [hxr,hyl]
  have hh := chord h (fun r h' => (hf r h').trans h₁) hstart hx hy
    (by linarith only [hxy,ht])
  linarith only [hh,hxu,norm_sub_le (u y) (u x),
    mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ L/4)]

end Meter

end ThreeBody.Space
