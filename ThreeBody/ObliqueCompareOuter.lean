module

public import ThreeBody.ObliqueRolle

/-! # The two outer trajectories on the common gap clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

lemma Pair.forward (N : Pair P Q a T ε s lam K) {y : ℝ → ℝ} {D : ℝ}
    (ht : t ∈ Ioo 0 T) (hc : ContinuousOn y (Icc 0 T))
    (hd : ∀ z ∈ Ioo 0 T, ∃ r, HasDerivAt y r z ∧ |r| ≤ D) :
    |y t - y 0| ≤ K*D := by
  have hi : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope y (deriv y) ht.1
    (hc.mono (Icc_subset_Icc_right ht.2.le))
    (fun z hz => (hd _ (hi hz)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨r,hr,hb⟩ := hd _ (hi hx)
  rw [hr.deriv,sub_zero,eq_div_iff ht.1.ne'] at he
  rw [← he,mul_comm r]
  exact prod_bound ((abs_of_pos ht.1).trans_le (ht.2.le.trans N.cap)) hb

namespace Bound
variable (N : Bound P Q a T ε s lam K L)
include N

lemma weak_clock_bound (ht : t ∈ Ioo 0 T) :
    |ratio P Q t - 1| ≤ clockCost s K * L :=
  (N.clock_bound ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (clock_pos N.strength N.kpos).le N.cube) N.nonneg)

lemma dv_gap (ht : t ∈ Ioo 0 T) :
    |P.W t - Q.W t * ratio P Q t| ≤ (K + K*clockCost s K) * L := by
  have h₁ := (N.lipschitz _ ht).2.2.2.1.trans
    (mul_le_mul_of_nonneg_left (N.limit _ ht) N.kpos.le)
  have h₂ := prod_bound (N.right.bounds _ ht).2.2.2.2.2.1 (N.weak_clock_bound ht)
  have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
  convert! hh using 1
  · congr 1
    ring
  ring

lemma v_bound (ht : t ∈ Ioo 0 T) :
    |P.v t - Q.v t| ≤ speedCost s K * ε^3 * L := by
  have hh := N.forward (D := ε^3*((K + K*clockCost s K)*L)) ht
    (N.left.vc.sub N.right.vc) (by
      intro x hx
      refine ⟨_,(N.left.dv _ hx).sub (N.right.dv _ hx),?_⟩
      have h := prod_bound (abs_of_pos (pow_pos N.small 3)).le (N.dv_gap hx)
      convert! h using 2
      unfold ratio
      ring)
  rw [Pi.sub_apply,Pi.sub_apply,N.left.still,N.right.still,sub_self,sub_zero] at hh
  exact hh.trans_eq (by unfold speedCost; ring)

lemma dr_gap (ht : t ∈ Ioo 0 T) :
    |P.v t - Q.v t * ratio P Q t| ≤ (speedCost s K + K*clockCost s K) * ε^3 * L := by
  have h₁ := N.v_bound ht
  have h₂ := prod_bound (N.right.bounds _ ht).2.2.2.1 (N.clock_bound ht)
  have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
  convert! hh using 1
  · congr 1
    ring
  ring

lemma r_bound (ht : t ∈ Ioo 0 T) :
    |P.r t - Q.r t| ≤ outerCost s K * ε^3 * L := by
  have hh := N.forward (D := (speedCost s K + K*clockCost s K)*ε^3*L) ht
    (N.left.rc.sub N.right.rc) (by
      intro x hx
      refine ⟨_,(N.left.dr _ hx).sub (N.right.dr _ hx),?_⟩
      rw [mul_one]
      exact N.dr_gap hx)
  rw [Pi.sub_apply,Pi.sub_apply,N.left.radius,N.right.radius,sub_self,sub_zero] at hh
  exact hh.trans_eq (by unfold outerCost; ring)

end Bound

end Binary

end ThreeBody.Release.Oblique
