module

public import ThreeBody.ObliqueDistance

/-! # The central inverse-square forces cancel in the energy difference -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

def work (P Q : Branch) (a : ℝ → ℝ) (ε t : ℝ) :=
  (Q.H t ^ 2 - P.H t ^ 2) / a t ^ 3 + ε^3 * (P.f t - Q.f t) * a t

def kinetic (P Q : Branch) (t : ℝ) := P.u t ^ 2 - Q.u t ^ 2

namespace Pair
variable (N : Pair P Q a T ε s lam K)
include N

lemma kinetic_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (kinetic P Q) (2 * work P Q a ε t * P.u t) t := by
  have hu := N.right.speed t ht
  have ha := (N.gap t ht).1
  convert! ((N.left.du t ht).pow 2).sub ((N.right.du t ht).pow 2) using 1
  unfold work
  field_simp
  ring

/-- Compare the change of energy with the gap lost since the common start. -/
lemma kinetic_sample (ht : t ∈ Ioo 0 T) :
    ∃ x ∈ Ioo 0 T, kinetic P Q t = 2 * work P Q a ε x * (1-a t) := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have ho : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hc : ContinuousOn (kinetic P Q) (Ico 0 T) :=
    (N.left.uc.pow 2).sub (N.right.uc.pow 2)
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (kinetic P Q) (fun z => 2 * work P Q a ε z * P.u z) ht.1 (hc.mono hi)
    (fun _ h => N.kinetic_deriv (ho h)) a (fun z => -P.u z)
    (N.ac.mono (Icc_subset_Icc_right ht.2.le)) (fun _ h => N.da _ (ho h))
  rw [N.unit,show kinetic P Q 0 = 0 by simp [kinetic,N.left.rest,N.right.rest],
    sub_zero] at he
  refine ⟨x,ho hx,?_⟩
  apply mul_right_cancel₀ (N.left.speed _ (ho hx)).ne'
  linarith only [he]

end Pair

namespace Bound
variable (N : Bound P Q a T ε s lam K L)
include N

lemma scaled_diff (ht : t ∈ Ioo 0 T) : |P.H t - Q.H t| ≤ L * a t^2 :=
  (spin_delta (N.gap _ ht).1).trans (mul_le_mul_of_nonneg_right (N.limit _ ht) (sq_nonneg _))

lemma spin_work (ht : t ∈ Ioo 0 T) :
    |(Q.H t ^ 2 - P.H t ^ 2) / a t^3| ≤ 2*K*ε^3*L := by
  have ha := (N.gap _ ht).1
  have hk := N.kpos
  have he := N.small
  have hl := N.nonneg
  have hb := (abs_add_le _ _).trans (add_le_add (N.right.spin _ ht) (N.left.spin _ ht))
  have hd := (abs_sub_comm _ _).trans_le (N.scaled_diff ht)
  rw [abs_div,abs_of_pos (pow_pos ha 3),div_le_iff₀ (pow_pos ha 3),sq_sub_sq]
  apply (prod_bound hb hd).trans
  calc
    _ = 2*K*ε^3*L * a t^3 * a t := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (N.gap _ ht).2.le

lemma work_bound (ht : t ∈ Ioo 0 T) : |work P Q a ε t| ≤ 3*K*ε^3*L := by
  have hi := (N.lipschitz _ ht).1.trans (mul_le_mul_of_nonneg_left (N.limit _ ht) N.kpos.le)
  have hh := unit_right (prod_bound (abs_of_pos (pow_pos N.small 3)).le hi)
    ((abs_of_pos (N.gap _ ht).1).trans_le (N.gap _ ht).2.le)
  exact ((abs_add_le _ _).trans (add_le_add (N.spin_work ht) hh)).trans_eq (by ring)

lemma kinetic_bound (ht : t ∈ Ioo 0 T) :
    |kinetic P Q t| ≤ 6*K*ε^3*L*(1-a t) := by
  obtain ⟨x,hx,he⟩ := N.kinetic_sample ht
  rw [he]
  exact (prod_bound (prod_bound (by norm_num : |(2:ℝ)| ≤ 2) (N.work_bound hx))
    (abs_of_pos (sub_pos.mpr (N.gap _ ht).2)).le).trans_eq (by ring)

lemma clock_bound (ht : t ∈ Ioo 0 T) :
    |ratio P Q t - 1| ≤ clockCost s K * ε^3 * L := by
  have hs := N.strength
  have hk := N.kpos
  have he := N.small
  have hl := N.nonneg
  have hr := N.right.speed _ ht
  have hp := N.left.speed _ ht
  have ha := N.gap _ ht
  have hh : s*(1-a t) ≤ (P.u t + Q.u t) * Q.u t := by
    calc
      _ ≤ Q.u t^2 * a t := (div_le_iff₀ ha.1).mp (N.right.lower t ht)
      _ ≤ Q.u t^2 := mul_le_of_le_one_right (sq_nonneg _) ha.2.le
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) hr.le
  have hi : ratio P Q t - 1 = kinetic P Q t / ((P.u t + Q.u t) * Q.u t) := by
    unfold ratio kinetic
    field_simp
    ring
  rw [hi,abs_div,abs_of_pos (by positivity : 0 < (P.u t + Q.u t) * Q.u t),div_le_iff₀ (by positivity)]
  apply (N.kinetic_bound ht).trans
  calc
    _ = clockCost s K * ε^3 * L * (s*(1-a t)) := by unfold clockCost; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by have := clock_pos hs hk; positivity)

end Bound

end Binary

end ThreeBody.Release.Oblique
