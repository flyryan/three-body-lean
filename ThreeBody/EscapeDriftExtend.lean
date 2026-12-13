module

public import ThreeBody.EscapeDriftStrict

/-! # Continuation of the drift comparison to any finite horizon -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

namespace Drift

namespace Budget
variable (D : Budget A R δ)
include D

lemma strict (H : Drift A R δ T F h j v y) (ht : t ∈ Icc 0 T)
    (hf : ∀ u ∈ Icc 0 t, Fits A δ F h v y u) :
    0 < gap A δ F h v y t := by
  have hh (u : ℝ) (hu : u ∈ Icc 0 t) :=
    D.rates H (Icc_subset_Icc_right ht.2 hu) (hf u hu)
  have ha := D.ap
  have hb := D.bp
  have hc := D.kp
  have hd := D.delta
  have hr := D.rp
  have h₀ := ht.1
  unfold gap
  refine lt_min (sub_pos.mpr (D.close_F h₀ H.startF ?_)) (lt_min
    (sub_pos.mpr (D.close_h H.starth ?_)) (lt_min
      (sub_pos.mpr (D.close_v h₀ H.startv ?_)) (sub_pos.mpr (D.close_y h₀ H.starty ?_))))
  · apply scalar_change h₀
    intro u hu
    obtain ⟨f,df,hf⟩ := (hh u hu).1
    exact ⟨f,df,hf.trans (mul_le_mul_of_nonneg_left (by linarith only [hu.2]) (by positivity))⟩
  · have hdec := decay_change (K := cost A*δ) hr le_rfl h₀
      (f := h) (fun u hu => (hh u hu).2.1)
    rw [add_zero] at hdec
    exact hdec.trans ((sub_le_self _ (by positivity)).trans D.total)
  · exact vector_change h₀ (fun u hu => (hh u hu).2.2.2.1)
  · apply vector_change h₀
    intro u hu
    obtain ⟨z,dz,hz⟩ := (hh u hu).2.2.2.2
    exact ⟨z,dz,hz.trans (mul_le_mul_of_nonneg_left (by linarith only [hu.2]) (by positivity))⟩

theorem fits (H : Drift A R δ T F h j v y) (ht : t ∈ Icc 0 T) :
    Fits A δ F h v y t := by
  rw [fits_iff]
  refine maintain (fun _ hu => (gap_continuous H hu).continuousWithinAt)
    (D.init H) ?_ t ht
  intro u hu h
  have hi := Ico_subset_Icc_self hu
  have hp := D.strict H hi (fun _ hv => fits_iff.mpr (h _ hv))
  have hn := (gap_continuous H hi).eventually (lt_mem_nhds hp)
  exact (hn.filter_mono nhdsWithin_le_nhds).mono (fun _ he => le_of_lt he)

theorem increments (H : Drift A R δ T F h j v y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |h t - h s| ≤ cost A*δ/(R+s) - cost A*δ/(R+t) ∧
    |j t - j s| ≤ cost A*δ/(R+s) - cost A*δ/(R+t) := by
  have hh (u : ℝ) (hu : u ∈ Icc s t) :=
    D.rates H (show u ∈ Icc 0 T from ⟨hs.trans hu.1,hu.2.trans ht⟩)
      (D.fits H ⟨hs.trans hu.1,hu.2.trans ht⟩)
  exact ⟨decay_change D.rp hs hst (fun u hu => (hh u hu).2.1),
    decay_change D.rp hs hst (fun u hu => (hh u hu).2.2.1)⟩

end Budget
end Drift

end ThreeBody.Release.Escape
