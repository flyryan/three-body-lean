module

public import ThreeBody.ObliqueAllEnergy

/-! # The angular timing correction on arbitrary interior samples -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Band
variable (N : Band P s K Tmax)
include N

lemma shift_eq (ht : t ∈ Ioo 0 P.T) :
    shift P s t = (P.a t^2 * (drift P s t / P.ε^3) - P.H t^2 / P.ε^3) / (2*s) := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  have he := N.small
  unfold shift
  rw [N.Q_eq ht]
  unfold radial
  field_simp
  ring

lemma rate_eq (ht : t ∈ Ioo 0 P.T) :
    P.a t * ((rate P s 0 t - 1) / P.ε^3) =
      (P.a t * (P.f t * P.a t ^ 3 - P.a t * (drift P s t / P.ε^3)) -
        s * (shift P s t * (Q P s t - 1))) / (s * Q P s t ^ 2) := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  have he := N.small
  have hq : 0 < Q P s t := by unfold Q; positivity
  have hv : 2*s*Q P s t = s + radial P s t + P.a t * drift P s t := by
    rw [N.Q_eq ht]
    field_simp
  simp only [rate,shift,bending,pow_zero,mul_one,zero_add]
  field_simp
  linear_combination -hv


end Band
namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

lemma H_zero : Tendsto (fun i => (p i).H (x i)) L (𝓝 0) := by
  apply B.remove_scale (b := 0)
  apply B.cubic (D := K^3*Tmax)
  filter_upwards [B.band,B.interior] with i N hx
  exact (N.H_small (Ioo_subset_Ico_self hx)).trans_eq (by ring)

lemma H_sq_scaled :
    Tendsto (fun i => (p i).H (x i)^2 / (p i).ε^3) L (𝓝 0) := by
  have hz := (B.H_zero).zero_mul_isBoundedUnder_le
    (g := fun i => (p i).H (x i) / (p i).ε^3) (by
      refine ⟨K^3 * Tmax,?_⟩
      change ∀ᶠ i in L, ‖(p i).H (x i) / (p i).ε^3‖ ≤ K^3 * Tmax
      filter_upwards [B.band,B.interior] with i N ht
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos N.small 3),
        div_le_iff₀ (pow_pos N.small 3)]
      exact (N.H_small (Ioo_subset_Ico_self ht)).trans_eq (by ring))
  simpa only [← mul_div_assoc,sq] using hz



lemma shift_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => shift (p i) s (x i)) L
      (𝓝 (z^2 * (quad lam c * (z^2-1)) / (2*s))) := by
  have ht := (((B.a_lim.pow 2).mul (B.drift_scaled hc)).sub
    (B.H_sq_scaled)).div_const (2*s)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [B.band,B.interior] with i N hx
  exact (N.shift_eq hx).symm

lemma shift_product (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => shift (p i) s (x i) * (Q (p i) s (x i) - 1)) L (𝓝 0) := by
  have hh := (B.shift_lim hc).mul (B.Q_lim.sub_const 1)
  by_cases hz : z = 0
  · simpa only [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] using hh
  rwa [(B.at_positive hz).2.2,sub_self,mul_zero] at hh

lemma time_rate_change (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => (p i).a (x i) * ((rate (p i) s 0 (x i)-1)/(p i).ε^3)) L
      (𝓝 (z * (quad lam c / s * (z - 2*z^3)))) := by
  have hh := ((B.a_lim.mul (((B.f_lim hc).mul (B.a_lim.pow 3)).sub
    (B.a_lim.mul (B.drift_scaled hc)))).sub ((B.shift_product hc).const_mul s)).div
      ((B.Q_lim.pow 2).const_mul s)
      (mul_ne_zero B.strength.ne' (pow_ne_zero _ B.q_pos.ne'))
  have he : (z * (-quad lam r * z ^ 3 - z * (quad lam c * (z ^ 2 - 1))) - s * 0) /
      (s * q ^ 2) = z * (quad lam c / s * (z - 2*z^3)) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [(B.at_positive hz).2.2,(B.at_positive hz).1]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [B.band,B.interior] with i N hx
  exact (N.rate_eq hx).symm


end Pin

end ThreeBody.Release.Oblique
