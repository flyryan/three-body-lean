module

public import ThreeBody.PowerAccuracy

/-! # The endpoint impulse and energy have no linear or quadratic terms -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t : ℝ}

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma field_remainder (h : Tidal P s lam 1) (he : P.ε ≤ 1) (ht : t ∈ Ioo 0 P.T) :
    |P.W t * (P.f t - s) / P.a t ^ 2| ≤ (3*lam+1) * Tmax * (2*lam+1) := by
  have ht' := Ioo_subset_Icc_self ht
  have ha := B.gap _ ht'
  have hl := B.grav
  have hp := B.small
  have hw := B.torque ht'
  have h₁ := h _ ht
  have h₂ : |(s - P.f t) / P.ε^3| ≤ (2*lam+1)*P.a t^3 := by
    have hg := (abs_sub ((s-P.f t)/P.ε^3 - 2*lam*P.a t^3) (-(2*lam*P.a t^3)))
    rw [sub_neg_eq_add, sub_add_cancel, abs_neg,abs_of_pos
      (by positivity : 0 < 2*lam*P.a t^3)] at hg
    linarith only [hg,h₁]
  rw [abs_div,abs_of_pos (pow_pos hp 3),div_le_iff₀ (pow_pos hp 3)] at h₂
  have h₃ : |P.f t - s| ≤ (2*lam+1)*P.a t^2 := by
    rw [abs_sub_comm]
    calc
      _ ≤ _ := h₂
      _ ≤ (2*lam+1)*P.a t^3 :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le he)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (show P.a t ^ 3 ≤ P.a t ^ 2 by
          rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (B.short ht'))
        (by positivity)
  rw [abs_div,abs_of_pos (pow_pos ha 2),div_le_iff₀ (pow_pos ha 2),
    abs_mul,abs_of_nonneg hw.1,mul_assoc]
  exact mul_le_mul hw.2 h₃ (abs_nonneg _) (hw.1.trans hw.2)

lemma sharp_impulse (h : Tidal P s lam 1) (he : P.ε ≤ 1) :
    |P.ε^3 * (P.u P.T * P.W P.T) - s| ≤ P.ε^3 *
      ((rateCap s lam Tmax + (3*lam+1) * Tmax * (2*lam+1)) * Tmax) := by
  obtain ⟨t,ht,hh⟩ := B.balance_sample s B.finish
  have h₁ := B.regular_bound B.strength.le (le_add_of_nonneg_right zero_le_one) ht
  have h₂ := B.field_remainder h he ht
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have h₄ : P.ε^3 * (P.u P.T * P.W P.T) - s = balance P s P.T := by
    unfold balance
    rw [B.focus]
    ring
  rw [h₄,hh,abs_mul,abs_mul,abs_of_pos (pow_pos B.small 3),abs_of_pos B.time,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ B.cap B.time.le
    ((abs_nonneg _).trans h₃)) (pow_pos B.small 3).le

end Bounds

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable (A : Family L p s lam Tmax d)
include A

lemma gap_flat : Matches L (fun i => (p i).ε) (fun i => (p i).a (p i).T) (fun _ => 0) := by
  have h := A.gap_limit.mul (A.thin.pow 4)
  rw [zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero] at h
  apply h.congr'
  filter_upwards [A.pos] with i hi
  rw [sub_zero]
  field_simp

variable (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ)
include hc

lemma impulse_match : Matches L (fun i => (p i).ε)
    (fun i => (p i).ε^3 * ((p i).u (p i).T * (p i).W (p i).T)) (fun _ => s) := by
  apply A.cubic_bound (tendsto_const_nhds (x :=
    (rateCap s lam Tmax + (3*lam+1)*Tmax*(2*lam+1))*Tmax))
  filter_upwards [A.bounds,hc 1 one_pos,A.thin.eventually (gt_mem_nhds one_pos)]
    with i B h₁ h₂
  exact B.sharp_impulse h₁ (le_of_lt h₂)

lemma excess_zero :
    Tendsto (fun i => excess (p i) s (p i).T) L (𝓝 0) := by
  have h₁ : Matches L (fun i => (p i).ε) (fun i => excess (p i) s (p i).T)
      (fun _ => 0) := by
    apply A.cubic_bound (tendsto_const_nhds (x := 1 + 2*lam))
    filter_upwards [A.bounds,hc 1 one_pos] with i B h
    have he := h.energy_error B.toLaw zero_le_one B.finish
    have hl := B.grav
    have hs := B.square B.finish
    have hu := abs_sub (excess (p i) s (p i).T / (p i).ε^3 +
      2*lam*(1-(p i).a (p i).T^2)) (2*lam*(1-(p i).a (p i).T^2))
    rw [add_sub_cancel_right,abs_div,abs_of_pos (pow_pos B.small 3),
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2*lam) (sub_nonneg.mpr hs))] at hu
    rw [sub_zero,mul_comm]
    apply (div_le_iff₀ (pow_pos B.small 3)).mp
    exact hu.trans (add_le_add he (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (sq_nonneg _))))
  exact h₁.limit A.thin A.pos tendsto_const_nhds

lemma energy_match : Matches L (fun i => (p i).ε)
    (fun i => (p i).a (p i).T * (p i).u (p i).T ^ 2) (fun _ => 2*s) := by
  have h := A.gap_flat.mul_right ((A.excess_zero hc).sub_const (2*s))
  unfold Matches at *
  apply h.congr'
  filter_upwards [A.bounds] with i B
  rw [zero_mul,sub_zero]
  exact congrArg (fun z : ℝ => z / (p i).ε^2) (by linarith only [B.excess_mul s B.finish])

end Family
end ThreeBody.Release.Power
