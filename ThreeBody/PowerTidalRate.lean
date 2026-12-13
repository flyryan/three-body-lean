module

public import ThreeBody.PowerTidalEnergy
public import ThreeBody.PowerSample

/-! # First variation of the elapsed-time rate at an arbitrary interior time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

lemma rate_change (P : Track) (s : ℝ) (t : ℝ) (hs : 0 < s) (H : Law P)
    (ht : t ∈ Ioo 0 P.T) :
    (rate P s 0 t - 1) / P.ε ^ 3 =
      (-((s - P.f t) / P.ε^3) - s * ((Q P s t - 1) / P.ε^3) * (Q P s t + 1)) /
        (s * Q P s t ^ 2) := by
  have he := H.small
  have hq := H.Q_pos hs (Ioo_subset_Icc_self ht)
  simp only [rate,pow_zero,mul_one,zero_add]
  field_simp
  ring

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d x : ι → ℝ}
variable {s lam Tmax c : ℝ} (A : Family L p s lam Tmax d)
  (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ)
  (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
  (ha : Tendsto (fun i => (p i).a (x i)) L (𝓝 c))
include A hc hx ha

lemma tide_limit : Tendsto (fun i => (s - (p i).f (x i)) / (p i).ε^3)
    L (𝓝 (2*lam*c^3)) := by
  have hz : Tendsto (fun i => (s - (p i).f (x i)) / (p i).ε^3 -
      2*lam*((p i).a (x i))^3) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [A.bounds,hx,hc (ε/2) (half_pos he)] with i B ht h
    rw [Real.dist_eq,sub_zero]
    exact (h.force_error B.toLaw (half_pos he).le ht).trans_lt (half_lt_self he)
  have h := hz.add ((ha.pow 3).const_mul (2*lam))
  rw [zero_add] at h
  simpa only [sub_add_cancel] using h

lemma excess_limit : Tendsto (fun i => excess (p i) s (x i) / (p i).ε^3)
    L (𝓝 (-(2*lam*(1-c^2)))) := by
  have hz : Tendsto (fun i => excess (p i) s (x i) / (p i).ε^3 +
      2*lam*(1-((p i).a (x i))^2)) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [A.bounds,hx,hc (ε/2) (half_pos he)] with i B ht h
    rw [Real.dist_eq,sub_zero]
    exact (h.energy_error B.toLaw (half_pos he).le
      (Ioo_subset_Icc_self ht)).trans_lt (half_lt_self he)
  have h := hz.sub (((ha.pow 2).const_sub 1).const_mul (2*lam))
  rw [zero_sub] at h
  simpa only [add_sub_cancel_right] using h

lemma Q_change : Tendsto (fun i => (Q (p i) s (x i) - 1) / (p i).ε^3) L
    (𝓝 (c * (-(2*lam*(1-c^2))) / (2*s))) := by
  apply ((ha.mul (A.excess_limit hc hx ha)).div_const (2*s)).congr'
  filter_upwards [A.bounds,hx] with i B ht
  exact (B.Q_error A.strength (Ioo_subset_Icc_self ht)).symm

lemma rate_change_limit :
    Tendsto (fun i => (rate (p i) s 0 (x i) - 1) / (p i).ε^3) L
      (𝓝 (2*lam/s * (c - 2*c^3))) := by
  have hq := A.Q_limit hx
  have hs := A.strength
  have h₁ := ((A.Q_change hc hx ha).const_mul s).mul (hq.add_const 1)
  have h₂ := ((A.tide_limit hc hx ha).neg.sub h₁).div
    ((hq.pow 2).const_mul s) (by positivity)
  rw [show (-(2*lam*c^3) - s * (c * (-(2*lam*(1-c^2))) / (2*s)) * (1+1)) /
        (s * (1:ℝ)^2) = 2*lam/s * (c-2*c^3) by field_simp; ring] at h₂
  apply h₂.congr'
  filter_upwards [A.bounds,hx] with i B ht
  exact (rate_change _ _ _ hs B.toLaw ht).symm

end Family
end ThreeBody.Release.Power
