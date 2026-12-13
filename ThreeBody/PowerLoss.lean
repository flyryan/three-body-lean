module

public import ThreeBody.PowerTilt
public import ThreeBody.PowerMoment

/-! # A uniform weighted tilt loss and the lower torque bound -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t : ℝ}

/-- This bounds a²(1-θ). It need not bound 1-θ near the last instant. -/
def loss (ε s lam Tmax δ : ℝ) : ℝ :=
  ε^3 * ((2*(s+1)+1) * ((3*lam+1)*Tmax) + rateCap s lam Tmax * Tmax) / (s-δ)

namespace Bounds
variable (B : Bounds P s lam Tmax δ)
include B

lemma tilt_loss (ht : t ∈ Icc 0 P.T) :
    P.a t ^ 2 * (1 - P.θ t) ≤ loss P.ε s lam Tmax δ := by
  have hb := B.lower_balance ht
  unfold balance at hb
  have hw := B.torque ht
  have he := B.small
  have hd := B.rate_pos
  have hs := B.strength
  have hT := B.top_pos
  have hi : (1-P.θ t)*(s-δ) ≤
      P.ε^3 * (P.u t * P.W t) + P.ε^3 * rateCap s lam Tmax * Tmax := by
    linarith only [hb]
  unfold loss
  rw [le_div_iff₀ B.low]
  calc
    _ = P.a t ^ 2 * ((1-P.θ t)*(s-δ)) := by ring
    _ ≤ P.a t ^ 2 * (P.ε^3 * (P.u t * P.W t) + P.ε^3 * rateCap s lam Tmax * Tmax) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = P.ε^3 * ((P.u t * P.a t ^ 2) * P.W t +
        rateCap s lam Tmax * Tmax * P.a t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (B.speed_cap ht) hw.2 hw.1 (by positivity))
        (mul_le_of_le_one_right (by positivity) (B.square ht))) (by positivity)

lemma tilt_gain (ht : t ∈ Ioo 0 P.T) :
    (3*lam-δ) * (P.a t ^ 2 - loss P.ε s lam Tmax δ) ≤
      P.g t * P.a t ^ 2 * P.θ t := by
  have hu := Ioo_subset_Icc_self ht
  have hi : P.a t ^ 2 - loss P.ε s lam Tmax δ ≤ P.a t ^ 2 * P.θ t := by
    linarith only [B.tilt_loss hu]
  calc
    _ ≤ (3*lam-δ) * (P.a t ^ 2 * P.θ t) := mul_le_mul_of_nonneg_left hi B.lowerG
    _ ≤ P.g t * (P.a t ^ 2 * P.θ t) := mul_le_mul_of_nonneg_right (B.tide ht).1
      (mul_nonneg (sq_nonneg _) (B.tilt _ hu).1)
    _ = _ := by ring

lemma W_lower :
    (3*lam-δ) * moment (s-δ) (P.u P.T) / (s+δ) -
      (3*lam-δ) * loss P.ε s lam Tmax δ * Tmax ≤ P.W P.T := by
  obtain ⟨x,hx,he⟩ := B.moment_sample B.low (s+δ) (3*lam-δ)
  have hg := B.lowerG
  have hs := B.high
  have hj : 0 ≤ loss P.ε s lam Tmax δ := by
    have hu := Ioo_subset_Icc_self hx
    exact (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (B.tilt _ hu).2)).trans (B.tilt_loss hu)
  have hd : (s+δ) * (3*lam-δ) * loss P.ε s lam Tmax δ ≥ 0 :=
    mul_nonneg (mul_nonneg hs.le hg) hj
  have hi : (3*lam-δ) * momentRate P (s-δ) x -
      (s+δ) * (P.g x * P.a x ^ 2 * P.θ x) ≤
      (s+δ) * (3*lam-δ) * loss P.ε s lam Tmax δ := by
    linarith only [mul_le_mul_of_nonneg_left (B.moment_high hx) hg,
      mul_le_mul_of_nonneg_left (B.tilt_gain hx) hs.le]
  have hu := (mul_le_mul_of_nonneg_right hi B.time.le).trans
    (mul_le_mul_of_nonneg_left B.cap hd)
  rw [sub_le_iff_le_add,div_le_iff₀ B.high]
  linarith only [he,hu]

end Bounds
end ThreeBody.Release.Power
