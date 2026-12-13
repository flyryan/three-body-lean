module

public import ThreeBody.ReleaseTracking
public import ThreeBody.LineWarning

/-! # Short time certificates persist under small perturbations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Axis

theorem Contact.segment (H : Contact M T q v) : Segment M T q v := by
  refine ⟨H.continuous.mono Ico_subset_Icc_self,
    fun u hu => (H.newton u hu).continuousAt.continuousWithinAt,
    H.rank,fun u hu => H.speed u (Ioo_subset_Ico_self hu),
    fun u hu => H.newton u (Ioo_subset_Ico_self hu),?_⟩
  exact fun u hu => (H.truncate hu).no_spin (right_mem_Icc.mpr hu.1.le)

def Urgent (M : Masses) (δ : ℝ) (z : State E) :=
  A M z.1 z.2 < -δ⁻¹ ∨ C M z.1 z.2 < -δ⁻¹

lemma urgency_near {δ : ℝ} {z : State E} (hq : triangle z.1) (h : Urgent M δ z) :
    ∀ᶠ y in 𝓝 z, Urgent M δ y := by
  have hp := positive M hq
  have hq' := (show Continuous (fun s : State E => x s.1) by unfold x rightGap;fun_prop)
  have hy := (show Continuous (fun s : State E => y M s.1) by unfold y x rightGap;fun_prop)
  have hv := (show Continuous (fun s : State E => x s.2) by unfold x rightGap;fun_prop)
  have hw := (show Continuous (fun s : State E => y M s.2) by unfold y x rightGap;fun_prop)
  rcases h with ha|hc
  · have hh : ContinuousAt (fun s : State E => A M s.1 s.2) z := by
      unfold A coeff
      exact (by fun_prop : ContinuousAt _ _).div
        (by unfold area2;fun_prop) hp.ne'
    exact (hh.eventually (gt_mem_nhds ha)).mono fun _ h => Or.inl h
  have hh : ContinuousAt (fun s : State E => C M s.1 s.2) z := by
    unfold C coeff
    exact (by fun_prop : ContinuousAt _ _).div
      (by unfold area2;fun_prop) (by rw [swap_area];exact hp.ne')
  exact (hh.eventually (gt_mem_nhds hc)).mono fun _ h => Or.inr h

lemma Expires.short {δ : ℝ} {f : ℝ → ℝ} (H : Expires f T) (ht : t ∈ Ico 0 T)
    (hd : 0 < δ) (ha : f t < -δ⁻¹) : T < t+δ := by
  have hh : δ⁻¹ < -f t := by linarith only [ha]
  have hp := (inv_pos.mpr hd).trans hh
  have he := (inv_lt_inv₀ hp (inv_pos.mpr hd)).mpr hh
  rw [inv_neg,inv_inv] at he
  exact (H.deadline ht (neg_pos.mp hp)).trans (by linarith only [he])

lemma short_end {δ : ℝ} (H : Segment M T q v) (ht : t ∈ Ico 0 T)
    (hd : 0 < δ) (ha : Urgent M δ (phase q v t)) : T < t+δ := by
  obtain ⟨h₁,h₂⟩ := two_clocks H
  exact ha.elim (h₁.short ht hd) (h₂.short ht hd)

end ThreeBody.Release
