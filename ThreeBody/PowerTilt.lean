module

public import ThreeBody.PowerEnergy

/-! # Compensating the large angular derivative by a speed term -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t k : ℝ}

/-- Combining the tilt and the speed removes the potentially singular term
up to a factor f-k with a selectable sign. -/
def balance (P : Track) (k t : ℝ) :=
  k * (P.θ t - 1) + P.ε ^ 3 * (P.u t * P.W t)

def regularPart (P : Track) (k t : ℝ) :=
  P.u t * (P.g t * P.a t ^ 2 * P.θ t) - k * P.W t * P.j t

def rateCap (s lam Tmax : ℝ) :=
  (2 * (s + 1) + 1) * (3 * lam + 1) + (s + 1) * ((3 * lam + 1) * Tmax)

namespace Law
variable (H : Law P)
include H

lemma balance_cont (k : ℝ) : ContinuousOn (balance P k) (Icc 0 P.T) :=
  (continuousOn_const.mul (H.θc.sub continuousOn_const)).add
    (continuousOn_const.mul (H.uc.mul H.Wc))

lemma balance_deriv (k : ℝ) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (balance P k) (P.ε ^ 3 *
      (regularPart P k t + P.W t * (P.f t - k) / P.a t ^ 2)) t := by
  have hd := (((H.dθ _ ht).sub_const 1).const_mul k).add
    (((H.du _ ht).mul (H.dW _ ht)).const_mul (P.ε ^ 3))
  convert! hd using 1
  unfold regularPart
  ring

lemma balance_sample (k : ℝ) (ht : t ∈ Icc 0 P.T) :
    ∃ x ∈ Ioo 0 P.T, balance P k t = P.ε ^ 3 *
      (regularPart P k x + P.W x * (P.f x - k) / P.a x ^ 2) * t := by
  obtain ⟨x,hx,he⟩ := H.sample ht (H.balance_cont k)
    (fun _ hz => (H.balance_deriv k hz).differentiableAt)
  have h0 : balance P k 0 = 0 := by simp [balance,H.initial,H.rest]
  rw [h0,sub_zero,(H.balance_deriv k hx).deriv] at he
  exact ⟨x,hx,he⟩

end Law

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma rate_pos : 0 < rateCap s lam Tmax := by
  have := B.strength
  have := B.grav
  have := B.top_pos
  unfold rateCap
  positivity

lemma regular_bound (hk : 0 ≤ k) (hk' : k ≤ s + 1) (ht : t ∈ Ioo 0 P.T) :
    |regularPart P k t| ≤ rateCap s lam Tmax := by
  have h := Ioo_subset_Icc_self ht
  have hp := B.speed _ h
  have hg := B.upperG
  have hs := B.strength
  have hW := B.torque h
  have h₁ := B.increment ht
  have h₂ := (B.close t ht).2.2.trans B.smallTol
  have hi : |P.u t * (P.g t * P.a t ^ 2 * P.θ t)| ≤
      (2 * (s + 1) + 1) * (3 * lam + 1) := by
    rw [abs_of_nonneg (mul_nonneg hp h₁.1)]
    calc
      _ ≤ P.u t * ((3 * lam + δ) * P.a t ^ 2) := mul_le_mul_of_nonneg_left h₁.2 hp
      _ = P.u t * P.a t ^ 2 * (3 * lam + δ) := by ring
      _ ≤ _ := mul_le_mul (B.speed_cap h) (by linarith only [B.smallTol])
        (by have := B.grav; have := B.tol; positivity) (by positivity)
  have hj : |k * P.W t * P.j t| ≤ (s + 1) * ((3 * lam + 1) * Tmax) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hk hW.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hk hW.1) h₂).trans
      (mul_le_mul hk' hW.2 hW.1 (by positivity))
  unfold regularPart rateCap
  exact (abs_sub _ _).trans (add_le_add hi hj)

lemma lower_balance (ht : t ∈ Icc 0 P.T) :
    -(P.ε^3 * rateCap s lam Tmax * Tmax) ≤ balance P (s-δ) t := by
  obtain ⟨x,hx,he⟩ := B.balance_sample (s-δ) ht
  have hn := (abs_le.mp (B.regular_bound B.low.le
    (by linarith only [B.tol]) hx)).1
  have hw := (B.torque (Ioo_subset_Icc_self hx)).1
  have hf := sub_nonneg.mpr (B.force hx).1
  have hd := B.rate_pos
  have hp := B.small
  have hi := ht.2.trans B.cap
  rw [he]
  calc
    _ ≤ -(P.ε^3 * rateCap s lam Tmax * t) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hi (by positivity))
    _ = P.ε^3 * -rateCap s lam Tmax * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hn.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hw hf) (sq_nonneg _))))
      (by positivity)) ht.1

lemma upper_balance (ht : t ∈ Icc 0 P.T) :
    balance P (s+δ) t ≤ P.ε^3 * rateCap s lam Tmax * Tmax := by
  obtain ⟨x,hx,he⟩ := B.balance_sample (s+δ) ht
  have hn := (abs_le.mp (B.regular_bound B.high.le
    (by linarith only [B.smallTol]) hx)).2
  have hw := (B.torque (Ioo_subset_Icc_self hx)).1
  have hf := sub_nonpos.mpr (B.force hx).2
  have hd := B.rate_pos
  have hp := B.small
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hw hf) (sq_nonneg _))).trans hn)
    (by positivity)) (ht.2.trans B.cap) ht.1 (by positivity)

lemma terminal :
    s - δ - P.ε^3 * rateCap s lam Tmax * Tmax ≤ P.ε^3 * (P.u P.T * P.W P.T) ∧
    P.ε^3 * (P.u P.T * P.W P.T) ≤ s + δ + P.ε^3 * rateCap s lam Tmax * Tmax := by
  have h₁ := B.lower_balance B.finish
  have h₂ := B.upper_balance B.finish
  unfold balance at h₁ h₂
  rw [B.focus] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end Bounds
end ThreeBody.Release.Power
