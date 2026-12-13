module

public import ThreeBody.SpatialGrowth

/-! # The perimeter and the moment of inertia control one another -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def smallMass (M : Masses) :=
  min (M.m₁*M.m₂/M.total) (min (M.m₂*M.m₃/M.total) (M.m₁*M.m₃/M.total))

def largeMass (M : Masses) :=
  M.m₁*M.m₂/M.total + M.m₂*M.m₃/M.total + M.m₁*M.m₃/M.total

lemma mass_factors (M : Masses) :
    0 < M.m₁*M.m₂/M.total ∧ 0 < M.m₂*M.m₃/M.total ∧ 0 < M.m₁*M.m₃/M.total :=
  ⟨div_pos (mul_pos M.h₁ M.h₂) M.total_pos,div_pos (mul_pos M.h₂ M.h₃) M.total_pos,
   div_pos (mul_pos M.h₁ M.h₃) M.total_pos⟩

lemma small_pos (M : Masses) : 0 < smallMass M := by
  obtain ⟨a,b,c⟩ := mass_factors M
  exact lt_min a (lt_min b c)

lemma large_pos (M : Masses) : 0 < largeMass M := by
  obtain ⟨a,b,c⟩ := mass_factors M
  exact add_pos (add_pos a b) c

lemma Valid.below (H : Valid M e p) : smallMass M * (R p)^2 ≤ 3 * inertia M p := by
  have h : (R p)^2 ≤ 3 * ((r₁ p)^2 + (r₂ p)^2 + (r₃ p)^2) := by
    unfold R
    linarith only [sq_nonneg (r₁ p-r₂ p),sq_nonneg (r₂ p-r₃ p),sq_nonneg (r₃ p-r₁ p)]
  have hm : smallMass M ≤ M.m₁*M.m₂/M.total ∧ smallMass M ≤ M.m₂*M.m₃/M.total ∧
      smallMass M ≤ M.m₁*M.m₃/M.total := by
    rw [←le_min_iff,←le_min_iff]
    exact le_rfl
  rw [H.inertia_eq]
  linarith only [mul_le_mul_of_nonneg_left h (small_pos M).le,
    mul_le_mul_of_nonneg_right hm.1 (sq_nonneg (r₁ p)),
    mul_le_mul_of_nonneg_right hm.2.1 (sq_nonneg (r₂ p)),
    mul_le_mul_of_nonneg_right hm.2.2 (sq_nonneg (r₃ p))]

lemma Valid.above (H : Valid M e p) : inertia M p ≤ largeMass M * (R p)^2 := by
  obtain ⟨ha,hb,hc⟩ := mass_factors M
  have x := r₁_nonneg p
  have y := r₂_nonneg p
  have z := r₃_nonneg p
  rw [H.inertia_eq,largeMass,add_mul,add_mul]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x ?_ 2) ha.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y ?_ 2) hb.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z ?_ 2) hc.le)
  all_goals unfold R; linarith only [x,y,z]

lemma Valid.inertia_nonneg (H : Valid M e p) : 0 ≤ inertia M p := by
  have h := mul_nonneg (small_pos M).le (sq_nonneg (R p))
  linarith only [h,H.below]

lemma Valid.perimeter_bound (H : Valid M e p) :
    1 + R p ≤ (2 + 3 / smallMass M) * (1 + inertia M p) := by
  have h : (R p)^2 ≤ 3 / smallMass M * inertia M p := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' (small_pos M)).mpr H.below
  linarith only [h,H.inertia_nonneg,sq_nonneg (R p-1/2),
    div_pos (by norm_num : (0:ℝ) < 3) (small_pos M)]

def growth (M : Masses) (e d b : ℝ) := 2 * allowance M e d b * (2 + 3 / smallMass M)

lemma growth_pos (M : Masses) (e b : ℝ) (hd : 0 < d) : 0 < growth M e d b := by
  have := allowance_pos M e b hd
  have := small_pos M
  unfold growth
  positivity

lemma Valid.radial_bound (H : Valid M e p) (hv : 0 < vol p) (hd : 0 < d)
    (h : Outside M d b p) :
    2 * radial p ≤ growth M e d b * (1 + inertia M p) := by
  rw [growth,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ((Space.radial_bound p).trans (H.size_bound hv hd h)).trans
    (mul_le_mul_of_nonneg_left H.perimeter_bound (allowance_pos M e b hd).le)

end ThreeBody.Space
