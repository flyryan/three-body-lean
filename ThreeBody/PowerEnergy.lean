module

public import ThreeBody.PowerBounds

/-! # Kepler comparison without differentiating the force coefficient -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t k : ℝ}

/-- Twice the energy relative to rest at unit gap in a field of strength k. -/
def excess (P : Track) (k t : ℝ) :=
  P.u t ^ 2 - 2 * k * (1 / P.a t - 1)

namespace Law
variable (H : Law P)
include H

lemma excess_cont (k : ℝ) : ContinuousOn (excess P k) (Icc 0 P.T) := by
  exact (H.uc.pow 2).sub (continuousOn_const.mul
    ((continuousOn_const.div H.ac (fun _ ht => (H.gap _ ht).ne')).sub continuousOn_const))

lemma excess_deriv (k : ℝ) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (excess P k) (2 * P.u t * (P.f t - k) / P.a t ^ 2) t := by
  have ha := (H.gap _ (Ioo_subset_Icc_self ht)).ne'
  have h := ((H.du t ht).pow 2).sub ((((hasDerivAt_const t (1:ℝ)).div
    (H.da _ ht) ha).sub_const 1).const_mul (2*k))
  convert! h using 1
  ring

/-- There is no division by the speed, which vanishes at release. -/
lemma excess_sample (k : ℝ) (ht : t ∈ Icc 0 P.T) :
    ∃ x ∈ Ioo 0 P.T, excess P k t =
      2 * P.u x * (P.f x - k) / P.a x ^ 2 * t := by
  obtain ⟨x,hx,he⟩ := H.sample ht (H.excess_cont k)
    (fun _ hz => (H.excess_deriv k hz).differentiableAt)
  have h0 : excess P k 0 = 0 := by simp [excess,H.rest,H.unit]
  rw [h0,sub_zero,(H.excess_deriv k hx).deriv] at he
  exact ⟨x,hx,he⟩

lemma excess_mul (k : ℝ) (ht : t ∈ Icc 0 P.T) :
    P.a t * excess P k t = P.a t * P.u t ^ 2 - 2 * k * (1 - P.a t) := by
  have ha := (H.gap _ ht).ne'
  unfold excess
  field_simp

end Law

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma energy (ht : t ∈ Icc 0 P.T) :
    2 * (s - δ) * (1 - P.a t) ≤ P.a t * P.u t ^ 2 ∧
    P.a t * P.u t ^ 2 ≤ 2 * (s + δ) * (1 - P.a t) := by
  constructor
  · apply sub_nonneg.mp
    rw [← B.excess_mul (s-δ) ht]
    obtain ⟨x,hx,he⟩ := B.excess_sample (s-δ) ht
    rw [he]
    have := B.speed _ (Ioo_subset_Icc_self hx)
    have := sub_nonneg.mpr (B.force hx).1
    have := B.gap _ ht
    have := ht.1
    positivity
  · apply sub_nonpos.mp
    rw [← B.excess_mul (s+δ) ht]
    obtain ⟨x,hx,he⟩ := B.excess_sample (s+δ) ht
    rw [he]
    have hp := B.speed _ (Ioo_subset_Icc_self hx)
    have hn := sub_nonpos.mpr (B.force hx).2
    exact mul_nonpos_of_nonneg_of_nonpos (B.gap _ ht).le
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (sq_nonneg _)) ht.1)

lemma speed_cap (ht : t ∈ Icc 0 P.T) :
    P.u t * P.a t ^ 2 ≤ 2 * (s + 1) + 1 := by
  have ha := B.gap _ ht
  have hu := B.speed _ ht
  have h₁ := B.short ht
  have h₂ := B.high
  have h₃ : P.a t * P.u t ^ 2 ≤ 2 * (s + 1) :=
    (B.energy ht).2.trans ((mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 ha.le)).trans (by linarith only [B.smallTol]))
  have h₄ : (P.u t * P.a t)^2 ≤ 2 * (s + 1) := by
    rw [show (P.u t * P.a t)^2 = P.a t * P.u t ^ 2 * P.a t by ring]
    exact (mul_le_of_le_one_right (by positivity) h₁).trans h₃
  calc
    _ = P.u t * P.a t * P.a t := by ring
    _ ≤ P.u t * P.a t := mul_le_of_le_one_right (by positivity) h₁
    _ ≤ _ := by nlinarith only [h₄, sq_nonneg (P.u t * P.a t - 1/2)]

end Bounds
end ThreeBody.Release.Power
