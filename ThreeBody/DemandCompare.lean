module

public import ThreeBody.MixedRoots
public import ThreeBody.ExactLaunch

/-! # An exact energy test against a constant plus a square root -/
@[expose] public section
open Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q : Triple n}

def lessThan (Q V : Triple n) (u a b : ℚ) :=
  mixed (p.size V)
    (-2*p.gravity*p.ab/x Q) (-2*p.gravity*p.bc/y Q) (-2*p.gravity*p.ac/z Q)
    (-a*p.gravity*p.weight) (-b*p.gravity*p.weight)
    (x Q) (y Q) (z Q) u (p.weight/p.size Q)

private lemma root_product (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    -2*a*b/u^2*√(u^2) = -2*a*(b/u) := by
  rw [sqrt_sq hu]
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  field_simp

theorem lessThan_iff (V : Triple n) (a b : ℚ) {u : ℚ} (hu : 0 ≤ u)
    (h : regular Q = true) :
    p.lessThan Q V u a b = true ↔ 2*p.real.energyOf (embed Q) (embed V) <
      (a+b*√u)*kappa p.real/√(p.real.spread (embed Q)) := by
  have hx : 0 ≤ x Q := by unfold x dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hy : 0 ≤ y Q := by unfold y dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hz : 0 ≤ z Q := by unfold z dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hw : 0 ≤ p.weight := by
    have h' := (weight_pos p.real).le
    rw [← p.weight_cast] at h'
    exact_mod_cast h'
  rw [lessThan,mixed_iff _ _ _ _ _ _ hx hy hz hu (div_nonneg hw (p.size_pos h).le)]
  push_cast
  rw [x_cast,y_cast,z_cast,p.gravity_cast,p.ab_cast,p.bc_cast,p.ac_cast,
    p.size_cast,p.weight_cast,p.size_cast,Uniform.d12,Uniform.d23,Uniform.d13]
  rw [root_product _ _ (norm_nonneg _),root_product _ _ (norm_nonneg _),
    root_product _ _ (norm_nonneg _),Real.sqrt_div (weight_pos p.real).le]
  unfold Masses.energyOf
  rw [binding_eq,kappa]
  simp only [div_eq_mul_inv]
  constructor <;> intro hh <;> linarith only [hh]

def insufficient (Q V : Triple n) (u a b : ℚ) :=
  negative (-a) (-b) 0 0 0 u 0 0 0 && p.lessThan Q V u a b

theorem insufficient_iff (V : Triple n) (a b : ℚ) {u : ℚ} (hu : 0 ≤ u)
    (h : regular Q = true) :
    p.insufficient Q V u a b = true ↔
      p.real.shapeScale (embed Q) (embed V)-1 < (a:ℝ)+b*√u := by
  rw [insufficient,Bool.and_eq_true,
    negative_iff _ _ _ _ _ hu (le_refl 0) (le_refl 0) (le_refl 0),
    p.lessThan_iff V a b hu h,Masses.shapeScale,add_sub_cancel_left,max_lt_iff,
    div_lt_iff₀ (kappa_pos p.real),
    lt_div_iff₀ (sqrt_pos.mpr (Sundman.size_pos p.real
      (ordinary_triangle p.real ((regular_iff Q).mp h))))]
  push_cast
  simp only [zero_mul,add_zero,neg_mul,← neg_add,neg_lt_zero]

end ThreeBody.Exact.Parameters
