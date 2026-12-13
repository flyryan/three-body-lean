module

public import ThreeBody.ObliqueLenz

/-! # Bounded combinations at a shrinking gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma prod_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a*b :=
  (abs_mul _ _).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

lemma unit_left {x y b : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ b) : |x * y| ≤ b := by
  simpa only [one_mul] using prod_bound hx hy

lemma unit_right {x y a : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ 1) : |x * y| ≤ a := by
  simpa only [mul_one] using prod_bound hx hy

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma a_bound (ht : t ∈ Ioo 0 P.T) : |P.a t| ≤ K :=
  (abs_of_pos (N.gap _ (Ioo_subset_Ico_self ht))).trans_le (N.radius t ht)

lemma au_bound (ht : t ∈ Ioo 0 P.T) : |P.a t * P.u t| ≤ K := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  apply abs_le_of_sq_le_sq _ N.bound.le
  rw [mul_pow,sq (P.a t),mul_assoc,sq K]
  exact mul_le_mul (N.radius t ht) (N.speed t ht)
    (mul_nonneg ha.le (sq_nonneg _)) N.bound.le

lemma spin_bound (ht : t ∈ Ioo 0 P.T) : |P.H t| ≤ K := by
  apply abs_le_of_sq_le_sq _ N.bound.le
  rw [sq K]
  exact (N.spin _ ht).trans (mul_le_mul_of_nonneg_left (N.radius _ ht) N.bound.le)

lemma tangent_bound (ht : t ∈ Ioo 0 P.T) : |tangent P t| ≤ K := by
  apply abs_le_of_sq_le_sq _ N.bound.le
  unfold tangent
  rw [mul_pow,sq K]
  exact (mul_le_mul_of_nonneg_right (N.spin _ ht) (sq_nonneg (P.u t))).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (N.speed t ht) N.bound.le))

lemma radial_bound (ht : t ∈ Ioo 0 P.T) : |radial P s t| ≤ s+K := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  apply (abs_sub _ _).trans
  rw [abs_of_pos N.strength, abs_of_nonneg (div_nonneg (sq_nonneg _) ha.le)]
  exact add_le_add le_rfl ((div_le_iff₀ ha).mpr (N.spin _ ht))

lemma XY_bound (ht : t ∈ Ioo 0 P.T) :
    |X P s t| ≤ s+K+K ∧ |Y P s t| ≤ s+K+K := by
  obtain ⟨hc,hs⟩ := N.on_circle (Ioo_subset_Ico_self ht)
  have ha := N.radial_bound ht
  have hb := N.tangent_bound ht
  exact ⟨(abs_sub _ _).trans (add_le_add (unit_left hc ha) (unit_left hs hb)),
    (abs_add_le _ _).trans (add_le_add (unit_left hs ha) (unit_left hc hb))⟩

lemma forcing (ht : t ∈ Ioo 0 P.T) : |α P t| ≤ 2*K^3 ∧ |β P t| ≤ 2*K^3 := by
  have hs := (N.on_circle (Ioo_subset_Ico_self ht)).2
  have hh := N.spin_bound ht
  have hg := N.torque t ht
  have ha := N.a_bound ht
  constructor
  · exact (unit_right (prod_bound (prod_bound (prod_bound
      (by norm_num : |(-2:ℝ)| ≤ 2) hh) hg) ha) hs).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add
    (prod_bound (unit_right (prod_bound hg ha) hs) (N.au_bound ht))
    (prod_bound (prod_bound hh (N.force _ ht)) ha))).trans_eq (by ring)

lemma drift_force (ht : t ∈ Ioo 0 P.T) :
    |2 * (P.f t * (P.a t * P.u t) + P.g t * P.S t * P.H t)| ≤ 4*K^2 := by
  have hs := (N.on_circle (Ioo_subset_Ico_self ht)).2
  exact (prod_bound (by norm_num : |(2:ℝ)| ≤ 2) ((abs_add_le _ _).trans (add_le_add
    (prod_bound (N.force _ ht) (N.au_bound ht))
    (prod_bound (unit_right (N.torque _ ht) hs) (N.spin_bound ht))))).trans_eq (by ring)

end Near

end ThreeBody.Release.Oblique
