module

public import ThreeBody.ObliqueProfile

/-! # Kepler moment errors are smaller than second order at every sample -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


lemma small_sq {y : ι → ℝ} {D : ℝ}
    (hh : ∀ᶠ i in L, |y i| ≤ (p i).ε^3 * D) :
    Tendsto (fun i => y i / (p i).ε^2) L (𝓝 0) := by
  have hz : Tendsto (fun i => (p i).ε * D) L (𝓝 0) := by
    simpa using A.thin.mul_const D
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.thin_pos,hh] with i hp hv
  rw [Function.comp_apply,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  exact hv.trans_eq (by ring)

end Window

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B


lemma cos_sq :
    Tendsto (fun i => (p i).a (x i) * ((p i).C (x i) - (p i).C 0) / (p i).ε^2)
      L (𝓝 0) := by
  apply B.small_sq (D := (K*(margin s K Tmax*Tmax) + K^3*Tmax*(K+K))/s)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_cos_error ht

lemma sin_sq :
    Tendsto (fun i => (p i).a (x i) * (sineRatio (p i) (x i) - 1) / (p i).ε^2)
      L (𝓝 0) := by
  apply B.small_sq (D := (K*sineCap s K Tmax + spinCap K Tmax*(K+K))/s)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_sin_error ht

lemma Q_sq :
    Tendsto (fun i => (p i).a (x i) * (Q (p i) s (x i) - 1) / (p i).ε^2)
      L (𝓝 0) := by
  apply B.small_sq (D := (K*K*(4*K^2*Tmax) + K^3*Tmax*K)/(2*s))
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_Q_error ht

lemma bend_sq :
    Tendsto (fun i => (p i).a (x i) * (bending (p i) s (x i) - s) / (p i).ε^2)
      L (𝓝 0) := by
  apply B.small_sq (D := K^5 + K^3*Tmax*K)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_bend_error ht

lemma Q_power_sq (n : ℕ) :
    Tendsto (fun i => (p i).a (x i) * (Q (p i) s (x i)^n - 1) / (p i).ε^2) L (𝓝 0) := by
  induction n with
  | zero => simpa using (tendsto_const_nhds (f := L) (x := (0:ℝ)))
  | succ n ih =>
    have ht := (ih.mul B.Q_lim).add B.Q_sq
    rw [zero_mul,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards with i
    rw [pow_succ]
    ring

lemma rate_change_sq (n : ℕ) :
    Tendsto (fun i => (rate (p i) s (n+1) (x i) - (p i).a (x i)^(n+1))/(p i).ε^2)
      L (𝓝 0) := by
  have hu := B.bend_sq.sub ((B.Q_power_sq (n+1+2)).const_mul s)
  have hv := (hu.mul (B.a_lim.pow n)).div ((B.Q_lim.pow (n+1+2)).const_mul s)
    (mul_ne_zero B.strength.ne' (pow_ne_zero _ B.q_pos.ne'))
  rw [mul_zero,sub_zero,zero_mul,zero_div] at hv
  apply hv.congr'
  filter_upwards [B.stable,B.interior] with i N ht
  have hp : 0 < Q (p i) s (x i) := (by norm_num : (0 : ℝ) < 1/4).trans_le (N.Q_floor ht)
  have hs := N.strength
  have he := N.small
  rw [Pi.div_apply,rate,pow_succ ((p i).a (x i)) n]
  field_simp
  ring

end Pin

end ThreeBody.Release.Oblique
