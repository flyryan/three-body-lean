module

public import ThreeBody.ObliqueExchange

/-! # Cancelling the linear spin term in the time rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def shift (P : Track) (s t : ℝ) := P.a t * (Q P s t - 1) / P.ε^3

namespace Near
variable (N : Near P s lam K Tmax c)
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

end Near
namespace Site
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {z r h : ℝ}
variable (B : Site L p x s lam K Tmax c d z r h)
include B

lemma shift_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => shift (p i) s (x i)) L
      (𝓝 (z^2 * (quad lam c * (z^2-1)) / (2*s))) := by
  have ht := (((B.radius_lim.pow 2).mul (B.drift_scaled hc)).sub
    (B.H_sq_scaled B.closed)).div_const (2*s)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [B.near,B.interior] with i N hx
  exact (N.shift_eq hx).symm

lemma shift_product (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => shift (p i) s (x i) * (Q (p i) s (x i) - 1)) L (𝓝 0) := by
  have hh := (B.shift_lim hc).mul (B.Q_lim.sub_const 1)
  by_cases hz : z = 0
  · simpa only [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] using hh
  rwa [B.scale_eq hz,sub_self,mul_zero] at hh

lemma rate_change (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => (p i).a (x i) * ((rate (p i) s 0 (x i)-1)/(p i).ε^3)) L
      (𝓝 (z * (quad lam c / s * (z - 2*z^3)))) := by
  have hh := ((B.radius_lim.mul (((B.f_lim hc).mul (B.radius_lim.pow 3)).sub
    (B.radius_lim.mul (B.drift_scaled hc)))).sub ((B.shift_product hc).const_mul s)).div
      ((B.Q_lim.pow 2).const_mul s)
      (mul_ne_zero B.strength.ne' (pow_ne_zero _ B.scale_pos.ne'))
  have he : (z * (-quad lam r * z ^ 3 - z * (quad lam c * (z ^ 2 - 1))) - s * 0) /
      (s * scale s c d r h ^ 2) = z * (quad lam c / s * (z - 2*z^3)) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [B.scale_eq hz,(B.angle_eq hz).1]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [B.near,B.interior] with i N hx
  exact (N.rate_eq hx).symm

end Site

end ThreeBody.Release.Oblique
