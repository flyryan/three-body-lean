module

public import ThreeBody.EscapeDriftData
public import ThreeBody.EscapeReal

/-! # Integrated comparison on a finite interval without differentiated norms -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

namespace Drift

variable {K : ℝ}

lemma vector_change {f : ℝ → ℂ} (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, ∃ d, HasDerivAt f d u ∧ ‖d‖ ≤ K) :
    ‖f t‖ ≤ ‖f 0‖ + K*t := by
  have hf (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt f (deriv f u) u ∧ ‖deriv f u‖ ≤ K := by
    obtain ⟨d,h,h'⟩ := hd u hu
    rw [h.deriv]
    exact ⟨h,h'⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv f)
    (fun u hu => (hf u hu).1.hasDerivWithinAt)
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).2) t (right_mem_Icc.mpr ht)
  rw [sub_zero] at hh
  linarith only [hh,norm_le_norm_sub_add (f t) (f 0)]

lemma scalar_change {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, ∃ d, HasDerivAt f d u ∧ d ≤ K) :
    f t ≤ f 0 + K*t := by
  have hh : f t - K*t ≤ f 0 - K*0 := by
    apply decreasing (f := fun u => f u - K*u) ht
    intro u hu
    obtain ⟨d,h,h'⟩ := hd u hu
    exact ⟨_,h.sub ((hasDerivAt_id' u).const_mul K),by simpa using sub_nonpos.mpr h'⟩
  linarith only [hh]

lemma decay_deriv (K : ℝ) (hr : 0 < R) (ht : 0 ≤ t) :
    HasDerivAt (fun u => K/(R+u)) (-(K/(R+t)^2)) t := by
  have h := (((hasDerivAt_id' t).const_add R).inv (show R+t ≠ 0 by positivity)).const_mul K
  convert! h using 1
  ring

/-- The same estimate is valid on a subinterval of the tail. -/
lemma decay_change {f : ℝ → ℝ} (hr : 0 < R) (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : ∀ u ∈ Icc s t, ∃ d, HasDerivAt f d u ∧ |d| ≤ K/(R+u)^2) :
    |f t - f s| ≤ K/(R+s) - K/(R+t) := by
  have hh : f t + K/(R+t) ≤ f s + K/(R+s) := by
    apply decreasing (f := fun u => f u + K/(R+u)) ht
    intro u hu
    obtain ⟨d,h,h'⟩ := hd u hu
    exact ⟨_,h.add (decay_deriv K hr (hs.trans hu.1)),by linarith only [(abs_le.mp h').2]⟩
  have hl : f s - K/(R+s) ≤ f t - K/(R+t) := by
    apply increasing (f := fun u => f u - K/(R+u)) ht
    intro u hu
    obtain ⟨d,h,h'⟩ := hd u hu
    exact ⟨_,h.sub (decay_deriv K hr (hs.trans hu.1)),by linarith only [(abs_le.mp h').1]⟩
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hh]⟩

end Drift

end ThreeBody.Release.Escape
