module

public import ThreeBody.ObliqueCompareOuter

/-! # The tilt difference varies slowly despite a vanishing denominator -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

def scaledSpin (P : Branch) (a : ℝ → ℝ) (t : ℝ) := P.H t / a t ^ 2
def lever (P : Branch) (a : ℝ → ℝ) (t : ℝ) := 1 + a t^2 * P.j t
def angleSource (P : Branch) (a : ℝ → ℝ) (t : ℝ) :=
  scaledSpin P a t * P.S t * lever P a t

lemma Path.spin_bound {ρ : ℝ → ℝ} (N : Path P a ρ T ε s K)
    (ht : t ∈ Ioo 0 T) (ha : 0 < a t) :
    |scaledSpin P a t| ≤ K*ε^3 := by
  rw [scaledSpin,abs_div,abs_of_pos (sq_pos_of_pos ha),div_le_iff₀ (sq_pos_of_pos ha)]
  exact N.spin _ ht

lemma Path.lever_bound {ρ : ℝ → ℝ} (N : Path P a ρ T ε s K)
    (ht : t ∈ Ioo 0 T) (ha : a t ∈ Ioo (0:ℝ) 1) : |lever P a t| ≤ 1+K := by
  apply (abs_add_le _ _).trans (add_le_add (abs_one (α := ℝ)).le _)
  exact unit_left ((abs_of_nonneg (sq_nonneg (a t))).trans_le (pow_le_one₀ ha.1.le ha.2.le))
    (N.bounds _ ht).2.2.2.2.1

lemma Path.angle_deriv {ρ : ℝ → ℝ} (N : Path P a ρ T ε s K)
    (ht : t ∈ Ioo 0 T) (ha : 0 < a t) :
    HasDerivAt P.C (angleSource P a t * ρ t) t := by
  convert! N.dC t ht using 1
  unfold angleSource scaledSpin lever
  field_simp

namespace Bound
variable (N : Bound P Q a T ε s lam K L)
include N

lemma H_diff (ht : t ∈ Ioo 0 T) :
    |scaledSpin P a t - scaledSpin Q a t| ≤ spinCost s lam K * ε^3 * L := by
  have ha := (N.gap _ ht).1
  rw [scaledSpin,scaledSpin,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos ha),
    div_le_iff₀ (sq_pos_of_pos ha)]
  exact N.spin_bound ht

lemma lever_diff (ht : t ∈ Ioo 0 T) :
    |lever P a t - lever Q a t| ≤ K*L := by
  have ha := N.gap t ht
  rw [lever,lever,add_sub_add_left_eq_sub,← mul_sub]
  exact unit_left ((abs_of_nonneg (sq_nonneg (a t))).trans_le (pow_le_one₀ ha.1.le ha.2.le))
    ((N.lipschitz _ ht).2.2.1.trans (mul_le_mul_of_nonneg_left (N.limit _ ht) N.kpos.le))

lemma angle_bound (ht : t ∈ Ioo 0 T) :
    |angleSource P a t - angleSource Q a t * ratio P Q t| ≤ angleRate s lam K * ε^3 * L := by
  have ha := N.gap t ht
  have hP := (N.left.bounds _ ht).2.1
  have hQ := (N.right.bounds _ ht).2.1
  have hj := N.left.lever_bound ht ha
  have hj' := N.right.lever_bound ht ha
  have hh := N.right.spin_bound ht ha.1
  have hd := (N.lipschitz _ ht).2.1.trans (mul_le_mul_of_nonneg_left
    (N.limit _ ht) N.kpos.le)
  have h₁ := prod_bound (prod_bound (N.H_diff ht) hP) hj
  have h₂ := prod_bound (prod_bound hh hd) hj
  have h₃ := prod_bound (prod_bound hh hQ) (N.lever_diff ht)
  have h₄ := prod_bound (prod_bound (prod_bound hh hQ) hj') (N.weak_clock_bound ht)
  have hv := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
  convert! hv using 1
  · congr 1
    unfold angleSource
    ring
  unfold angleRate
  ring

lemma angle_change (ht : t ∈ Ioo 0 T) :
    |(P.C t - Q.C t) - (P.C 0 - Q.C 0)| ≤ angleCost s lam K * ε^3 * L := by
  have hh := N.forward (D := angleRate s lam K * ε^3 * L) ht
    (N.left.Cc.sub N.right.Cc) (by
      intro x hx
      have ha := (N.gap _ hx).1
      refine ⟨_,(N.left.angle_deriv hx ha).sub (N.right.angle_deriv hx ha),?_⟩
      rw [mul_one]
      exact N.angle_bound hx)
  rw [Pi.sub_apply,Pi.sub_apply] at hh
  exact hh.trans_eq (by unfold angleCost; ring)

end Bound

end Binary

end ThreeBody.Release.Oblique
