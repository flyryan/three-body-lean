module

public import ThreeBody.PowerPrimitive
public import ThreeBody.PowerEnergy

/-! # Squeezing the squared-gap moment using two constant fields -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t k : ℝ}

/-- Factoring out the gap keeps the denominator near one, including at
times when the speed is large. -/
def momentRate (P : Track) (k t : ℝ) :=
  P.f t * P.a t ^ 2 / (P.a t * (1 + P.u t ^ 2 / (2*k))) ^ 4

namespace Law
variable (H : Law P)
include H

lemma moment_path (hk : 0 < k) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (fun x => moment k (P.u x)) (momentRate P k t) t := by
  have ha := H.gap _ (Ioo_subset_Icc_self ht)
  have h := (moment_deriv hk (P.u t)).comp t (H.du t ht)
  convert! h using 1
  unfold momentRate
  field_simp

lemma moment_sample (hk : 0 < k) (b c : ℝ) :
    ∃ x ∈ Ioo 0 P.T, b * P.W P.T - c * moment k (P.u P.T) =
      (b * (P.g x * P.a x ^ 2 * P.θ x) - c * momentRate P k x) * P.T := by
  let y := fun z => b * P.W z - c * moment k (P.u z)
  have hc : Continuous (moment k) := continuous_iff_continuousAt.mpr
    (fun v => (moment_deriv hk v).continuousAt)
  have hy : ContinuousOn y (Icc 0 P.T) := (continuousOn_const.mul H.Wc).sub
    (continuousOn_const.mul (hc.comp_continuousOn H.uc))
  have hd (x) (hx : x ∈ Ioo 0 P.T) : HasDerivAt y
      (b * (P.g x * P.a x ^ 2 * P.θ x) - c * momentRate P k x) x :=
    ((H.dW x hx).const_mul b).sub ((H.moment_path hk hx).const_mul c)
  obtain ⟨x,hx,he⟩ := H.sample H.finish hy (fun z hz => (hd z hz).differentiableAt)
  have h0 : y 0 = 0 := by simp [y,H.zero,H.rest,moment_zero]
  rw [h0,sub_zero,(hd x hx).deriv] at he
  exact ⟨x,hx,he⟩

end Law

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma moment_low (ht : t ∈ Ioo 0 P.T) :
    (s - δ) * P.a t ^ 2 ≤ momentRate P (s+δ) t := by
  have hu := Ioo_subset_Icc_self ht
  have ha := B.gap _ hu
  have hk := B.high
  have hi : P.a t * (1 + P.u t ^ 2 / (2*(s+δ))) ≤ 1 := by
    field_simp
    linarith only [(B.energy hu).2]
  have hw : 0 < P.a t * (1 + P.u t ^ 2 / (2*(s+δ))) := by positivity
  unfold momentRate
  rw [le_div_iff₀ (pow_pos hw 4)]
  exact (mul_le_of_le_one_right (mul_nonneg B.low.le (sq_nonneg _))
    (pow_le_one₀ hw.le hi)).trans (mul_le_mul_of_nonneg_right (B.force ht).1 (sq_nonneg _))

lemma moment_high (ht : t ∈ Ioo 0 P.T) :
    momentRate P (s-δ) t ≤ (s + δ) * P.a t ^ 2 := by
  have hu := Ioo_subset_Icc_self ht
  have ha := B.gap _ hu
  have hk := B.low
  have hi : 1 ≤ P.a t * (1 + P.u t ^ 2 / (2*(s-δ))) := by
    field_simp
    linarith only [(B.energy hu).1]
  have hw : 0 < P.a t * (1 + P.u t ^ 2 / (2*(s-δ))) := lt_of_lt_of_le zero_lt_one hi
  unfold momentRate
  rw [div_le_iff₀ (pow_pos hw 4)]
  exact (mul_le_mul_of_nonneg_right (B.force ht).2 (sq_nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg B.high.le (sq_nonneg _)) (one_le_pow₀ hi))

lemma W_upper :
    P.W P.T ≤ (3 * lam + δ) * moment (s+δ) (P.u P.T) / (s - δ) := by
  obtain ⟨x,hx,he⟩ := B.moment_sample B.high (s-δ) (3*lam+δ)
  have hn := B.grav
  have hd := B.tol
  have hi : (s-δ) * (P.g x * P.a x ^ 2 * P.θ x) ≤ (3*lam+δ) * momentRate P (s+δ) x := by
    calc
      _ ≤ (s-δ) * ((3*lam+δ) * P.a x ^ 2) :=
        mul_le_mul_of_nonneg_left (B.increment hx).2 B.low.le
      _ = (3*lam+δ) * ((s-δ) * P.a x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (B.moment_low hx) (by positivity)
  rw [le_div_iff₀ B.low,mul_comm]
  exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hi) B.time.le))

end Bounds
end ThreeBody.Release.Power
