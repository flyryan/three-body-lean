module

public import ThreeBody.PowerTide
public import ThreeBody.PowerClock

/-! # First energy correction, uniform down to a shrinking gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam δ t : ℝ}

/-- Vary k to bracket the effect of the third body. -/
def adjusted (P : Track) (s k t : ℝ) :=
  excess P s t / P.ε^3 + k * (1 - P.a t ^ 2)

namespace Law
variable (H : Law P)
include H

lemma adjusted_deriv (s k : ℝ) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (adjusted P s k)
      (2 * P.u t / P.a t ^ 2 * (k * P.a t ^ 3 - (s - P.f t) / P.ε ^ 3)) t := by
  have hd := ((H.excess_deriv s ht).div_const (P.ε^3)).add
    ((((H.da _ ht).pow 2).const_sub 1).const_mul k)
  have he := H.small
  have ha := H.gap _ (Ioo_subset_Icc_self ht)
  convert! hd using 1
  norm_num
  field_simp
  ring

lemma adjusted_sample (s k : ℝ) (ht : t ∈ Icc 0 P.T) :
    ∃ x ∈ Ioo 0 P.T, adjusted P s k t =
      2 * P.u x / P.a x ^ 2 * (k * P.a x ^ 3 - (s - P.f x)/P.ε^3) * t := by
  have hc : ContinuousOn (adjusted P s k) (Icc 0 P.T) :=
    ((H.excess_cont s).div_const _).add (continuousOn_const.mul
      (continuousOn_const.sub (H.ac.pow 2)))
  obtain ⟨x,hx,h⟩ := H.sample ht hc (fun _ hz => (H.adjusted_deriv s k hz).differentiableAt)
  have h0 : adjusted P s k 0 = 0 := by simp [adjusted,excess,H.rest,H.unit]
  rw [h0,sub_zero,(H.adjusted_deriv s k hx).deriv] at h
  exact ⟨x,hx,h⟩

lemma Q_error (hs : 0 < s) (ht : t ∈ Icc 0 P.T) :
    (Q P s t - 1) / P.ε^3 = P.a t * (excess P s t / P.ε^3) / (2*s) := by
  have ha := H.gap _ ht
  have he := H.small
  unfold Q excess
  field_simp
  ring

end Law

namespace Tidal
variable (h : Tidal P s lam δ)
include h

lemma force_error (H : Law P) (hd : 0 ≤ δ) (ht : t ∈ Ioo 0 P.T) :
    |(s-P.f t)/P.ε^3 - 2*lam*P.a t^3| ≤ δ := by
  have hz := Ioo_subset_Icc_self ht
  exact (h _ ht).trans (mul_le_of_le_one_right hd (pow_le_one₀ (H.gap _ hz).le (H.short hz)))

lemma energy_error (H : Law P) (hd : 0 ≤ δ) (ht : t ∈ Icc 0 P.T) :
    |excess P s t / P.ε^3 + 2*lam*(1-P.a t^2)| ≤ δ := by
  have h₁ : 0 ≤ adjusted P s (2*lam+δ) t := by
    obtain ⟨x,hx,he⟩ := H.adjusted_sample s (2*lam+δ) ht
    have hu := H.speed _ (Ioo_subset_Icc_self hx)
    have hh : 0 ≤ (2*lam+δ) * P.a x ^ 3 - (s-P.f x)/P.ε^3 := by
      linarith only [(abs_le.mp (h x hx)).2]
    rw [he]
    exact mul_nonneg (mul_nonneg (by positivity) hh) ht.1
  have h₂ : adjusted P s (2*lam-δ) t ≤ 0 := by
    obtain ⟨x,hx,he⟩ := H.adjusted_sample s (2*lam-δ) ht
    have hu := H.speed _ (Ioo_subset_Icc_self hx)
    have hh : (2*lam-δ) * P.a x ^ 3 - (s-P.f x)/P.ε^3 ≤ 0 := by
      linarith only [(abs_le.mp (h x hx)).1]
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh) ht.1
  unfold adjusted at h₁ h₂
  have hb := mul_nonneg hd (sq_nonneg (P.a t))
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hb]

end Tidal
end ThreeBody.Release.Power
