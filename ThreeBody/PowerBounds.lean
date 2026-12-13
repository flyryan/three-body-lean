module

public import ThreeBody.PowerTrack

/-! # Estimates valid right through the focus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

variable {P : Track} {s lam Tmax δ t x k : ℝ}

namespace Law
variable (H : Law P)
include H

lemma start : 0 ∈ Icc 0 P.T := left_mem_Icc.mpr H.time.le

lemma finish : P.T ∈ Icc 0 P.T := right_mem_Icc.mpr H.time.le

/-- Use a mean-value point strictly inside the track even when t = 0. -/
lemma sample (ht : t ∈ Icc 0 P.T) {y : ℝ → ℝ}
    (hc : ContinuousOn y (Icc 0 P.T))
    (hd : ∀ x ∈ Ioo 0 P.T, DifferentiableAt ℝ y x) :
    ∃ x ∈ Ioo 0 P.T, y t - y 0 = deriv y x * t := by
  rcases ht.1.eq_or_lt with he | hp
  · obtain ⟨b,hb,hb'⟩ := exists_between H.time
    exact ⟨b,⟨hb,hb'⟩,by rw [← he, sub_self, mul_zero]⟩
  have sub : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope y (deriv y) hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun z hz => (hd z (sub hz)).hasDerivAt)
  rw [sub_zero] at he
  exact ⟨x,sub hx,((eq_div_iff hp.ne').mp he).symm⟩

lemma short (ht : t ∈ Icc 0 P.T) : P.a t ≤ 1 := by
  obtain ⟨x,hx,he⟩ := H.sample ht H.ac (fun z hz => (H.da z hz).differentiableAt)
  rw [(H.da x hx).deriv, H.unit] at he
  exact sub_nonpos.mp (he.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (H.speed _ (Ioo_subset_Icc_self hx))) ht.1))

lemma square (ht : t ∈ Icc 0 P.T) : P.a t ^ 2 ≤ 1 :=
  pow_le_one₀ (H.gap _ ht).le (H.short ht)

end Law

/-- Estimates for a single track. Uniform convergence is used later to
obtain such bounds with tolerance δ tending to zero. -/
structure Bounds (P : Track) (s lam Tmax δ : ℝ) : Prop extends Law P where
  strength : 0 < s
  grav : 0 < lam
  cap : P.T ≤ Tmax
  tol : 0 ≤ δ
  smallTol : δ ≤ 1
  below : δ < s
  margin : δ ≤ 3 * lam
  close : Close P s lam δ

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma top_pos : 0 < Tmax := B.time.trans_le B.cap
lemma low : 0 < s - δ := sub_pos.mpr B.below
lemma high : 0 < s + δ := add_pos_of_pos_of_nonneg B.strength B.tol
lemma lowerG : 0 ≤ 3 * lam - δ := sub_nonneg.mpr B.margin
lemma upperG : 0 < 3 * lam + 1 := by have := B.grav; positivity

lemma force (ht : t ∈ Ioo 0 P.T) : s - δ ≤ P.f t ∧ P.f t ≤ s + δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (B.close _ ht).1
  constructor <;> linarith only [h₁,h₂]

lemma tide (ht : t ∈ Ioo 0 P.T) : 3 * lam - δ ≤ P.g t ∧ P.g t ≤ 3 * lam + δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (B.close _ ht).2.1
  constructor <;> linarith only [h₁,h₂]

lemma increment (ht : t ∈ Ioo 0 P.T) :
    0 ≤ P.g t * P.a t ^ 2 * P.θ t ∧
    P.g t * P.a t ^ 2 * P.θ t ≤ (3 * lam + δ) * P.a t ^ 2 := by
  have hz := Ioo_subset_Icc_self ht
  have hn := mul_nonneg (B.lowerG.trans (B.tide ht).1) (sq_nonneg (P.a t))
  exact ⟨mul_nonneg hn (B.tilt _ hz).1,
    (mul_le_of_le_one_right hn (B.tilt _ hz).2).trans
      (mul_le_mul_of_nonneg_right (B.tide ht).2 (sq_nonneg _))⟩

lemma torque (ht : t ∈ Icc 0 P.T) :
    0 ≤ P.W t ∧ P.W t ≤ (3 * lam + 1) * Tmax := by
  obtain ⟨x,hx,he⟩ := B.sample ht B.Wc (fun z hz => (B.dW z hz).differentiableAt)
  rw [(B.dW x hx).deriv, B.zero, sub_zero] at he
  have hu : (3 * lam + δ) * P.a x ^ 2 ≤ 3 * lam + 1 :=
    (mul_le_mul_of_nonneg_right (add_le_add_right B.smallTol _) (sq_nonneg _)).trans
      (mul_le_of_le_one_right B.upperG.le (B.square (Ioo_subset_Icc_self hx)))
  rw [he]
  exact ⟨mul_nonneg (B.increment hx).1 ht.1,
    mul_le_mul ((B.increment hx).2.trans hu) (ht.2.trans B.cap) ht.1 B.upperG.le⟩

end Bounds
end ThreeBody.Release.Power
