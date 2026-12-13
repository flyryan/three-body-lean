module

public import ThreeBody.ObliqueWeighted

/-! # First-order control of moment clocks without a positive minimum gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

lemma cos_err :
    Tendsto (fun i => (p i).a (x i) * ((p i).C (x i) - (p i).C 0) / (p i).ε)
      L (𝓝 0) := by
  apply B.cubic (D := (K*(margin s K Tmax*Tmax) + K^3*Tmax*(K+K))/s)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_cos_error ht

lemma sin_err :
    Tendsto (fun i => (p i).a (x i) * (sineRatio (p i) (x i) - 1) / (p i).ε)
      L (𝓝 0) := by
  apply B.cubic (D := (K*sineCap s K Tmax + spinCap K Tmax*(K+K))/s)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_sin_error ht

lemma Q_err :
    Tendsto (fun i => (p i).a (x i) * (Q (p i) s (x i) - 1) / (p i).ε)
      L (𝓝 0) := by
  apply B.cubic (D := (K*K*(4*K^2*Tmax) + K^3*Tmax*K)/(2*s))
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_Q_error ht

lemma bend_err :
    Tendsto (fun i => (p i).a (x i) * (bending (p i) s (x i) - s) / (p i).ε)
      L (𝓝 0) := by
  apply B.cubic (D := K^5 + K^3*Tmax*K)
  filter_upwards [B.stable,B.interior] with i N ht
  exact N.weighted_bend_error ht

lemma at_positive (hz : z ≠ 0) : r = c ∧ h = 1 ∧ q = 1 := by
  have := B.proper
  have hc := tendsto_nhds_unique (B.remove_scale B.cos_err)
    (B.a_lim.mul (B.c_lim.sub B.initial))
  have hs := tendsto_nhds_unique (B.remove_scale B.sin_err)
    (B.a_lim.mul (B.ratio_lim.sub_const 1))
  have hq := tendsto_nhds_unique (B.remove_scale B.Q_err)
    (B.a_lim.mul (B.Q_lim.sub_const 1))
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left hz),
    sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left hz),
    sub_eq_zero.mp ((mul_eq_zero.mp hq.symm).resolve_left hz)⟩

lemma Q_power (n : ℕ) :
    Tendsto (fun i => (p i).a (x i) * (Q (p i) s (x i)^n - 1) / (p i).ε) L (𝓝 0) := by
  induction n with
  | zero => simpa using (tendsto_const_nhds (f := L) (x := (0:ℝ)))
  | succ n ih =>
    have ht := (ih.mul B.Q_lim).add B.Q_err
    rw [zero_mul,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards with i
    rw [pow_succ]
    ring

lemma rate_change (n : ℕ) :
    Tendsto (fun i => (rate (p i) s (n+1) (x i) - (p i).a (x i)^(n+1))/(p i).ε)
      L (𝓝 0) := by
  have hu := B.bend_err.sub ((B.Q_power (n+1+2)).const_mul s)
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

lemma moment (n : ℕ) :
    Tendsto (fun i => rate (p i) s (n+1) (x i)) L (𝓝 (z^(n+1))) := by
  have ht := (B.remove_scale (B.rate_change n)).add (B.a_lim.pow (n+1))
  simpa only [sub_add_cancel,zero_add] using ht

end Pin

end ThreeBody.Release.Oblique
