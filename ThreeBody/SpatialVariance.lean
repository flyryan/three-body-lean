module

public import ThreeBody.SpaceForces
public import ThreeBody.SpatialGain

/-! # The gauge converts the six lifted norms to weighted physical momenta -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

/-- Pairwise variance with the weights given by the three edge lengths. -/
lemma variance (a b c : ℝ) (x y v : E) (h : a • x + b • y + c • v = 0) :
    (a+b+c) * (a*‖x‖^2 + b*‖y‖^2 + c*‖v‖^2) =
      a*b*‖x-y‖^2 + b*c*‖y-v‖^2 + c*a*‖v-x‖^2 := by
  have hh : ⟪a • x + b • y + c • v,a • x + b • y + c • v⟫ = 0 := by rw [h,inner_zero_left]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm y x,real_inner_comm v y,real_inner_comm x v,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
  simp only [norm_sub_sq_real,real_inner_comm y x,real_inner_comm v y,real_inner_comm x v]
  linarith only [hh]

def mom₁ (M : Masses) (p : Phase) := M.m₁ • (vel M p).1
def mom₂ (M : Masses) (p : Phase) := M.m₂ • (vel M p).2.1
def mom₃ (M : Masses) (p : Phase) := M.m₃ • (vel M p).2.2

theorem Valid.variance (H : Valid M e p) (hv : 0 < vol p) :
    R p * (sizeSq p - R p) =
      4 * (r₁ p * r₂ p * ‖mom₂ M p‖^2 + r₂ p * r₃ p * ‖mom₃ M p‖^2 +
        r₃ p * r₁ p * ‖mom₁ M p‖^2) := by
  rw [sizeSq,H.w₁_sq hv,H.w₂_sq hv,H.w₃_sq hv,mom₁,mom₂,mom₃,momentum₁,
    momentum₂,momentum₃,R]
  linarith only [Space.variance _ _ _ _ _ _ H.weighted]

def reserve (M : Masses) (e d : ℝ) :=
  2 * (d * |e| + (c₁ M + c₂ M + c₃ M))

def cap (M : Masses) (e d : ℝ) := M.total * reserve M e d

lemma strengths (M : Masses) : 0 < c₁ M ∧ 0 < c₂ M ∧ 0 < c₃ M := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  unfold c₁ c₂ c₃
  exact ⟨by positivity,by positivity,by positivity⟩

lemma reserve_pos (M : Masses) (e : ℝ) (hd : 0 < d) : 0 < reserve M e d := by
  obtain ⟨h₁,h₂,h₃⟩ := strengths M
  unfold reserve
  positivity

lemma cap_pos (M : Masses) (e : ℝ) (hd : 0 < d) : 0 < cap M e d :=
  mul_pos M.total_pos (reserve_pos _ _ hd)

lemma Valid.reserve (H : Valid M e p) (hr : 0 < r) (h : r ≤ d)
    (h₁ : r ≤ r₁ p) (h₂ : r ≤ r₂ p) (h₃ : r ≤ r₃ p) :
    r * M.spread (vel M p) ≤ Space.reserve M e d := by
  have hv := (vol_pos _).mpr ⟨hr.trans_le h₁,hr.trans_le h₂,hr.trans_le h₃⟩
  have he := H.energyOf hv
  rw [Masses.energyOf,←H.edgePotential_eq,edgePotential] at he
  have aux (c u : ℝ) (hc : 0 < c) (hu : r ≤ u) : r * (c/u) ≤ c := by
    rw [←mul_div_assoc,div_le_iff₀ (hr.trans_le hu),mul_comm r]
    exact mul_le_mul_of_nonneg_left hu hc.le
  obtain ⟨a,b,c⟩ := strengths M
  have hf := (mul_le_mul_of_nonneg_left (le_abs_self e) hr.le).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  unfold Space.reserve
  linarith only [congrArg (r * ·) he,hf,aux _ _ a h₁,aux _ _ b h₂,aux _ _ c h₃]

end ThreeBody.Space
