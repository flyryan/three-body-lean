module

public import ThreeBody.FlyCone

/-! # Evaluating the planar equations on the symmetric reference motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

open Complex (I)
variable {Y Q h : ℝ}

def axial (a b Y Q h : ℝ) : Phase := (a,b,Y • I,Q • I,h)
def seed : Phase := axial 1 0 0 (77/20) (-1)
lemma seed_mirror : mirror seed = seed := by
  simp [seed,mirror,axial,root,rate,outer,speed,innerEnergy]

lemma axial_length (a b Y Q h : ℝ) : length (axial a b Y Q h) = a^2 := by
  simp [length,root,axial]

lemma axial_sep (a b Y Q h : ℝ) :
    ‖minus (axial a b Y Q h)‖ = sep a Y ∧ ‖plus (axial a b Y Q h)‖ = sep a Y := by
  have hf : sep a Y ^ 2 = Y^2+a^4/4 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ sep a Y := Real.sqrt_nonneg _
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) hp).mp <;> rw [hf,Complex.sq_norm]
  · simp [Complex.normSq_apply,minus,outer,base,root,axial,Complex.real_smul,pow_two]
    ring
  simp [Complex.normSq_apply,plus,outer,base,root,axial,Complex.real_smul,pow_two]
  ring

lemma axial_near (hd : 0 < d) (hp : 0 < sep a Y) :
    near d (axial a b Y Q h) := by
  change 4 * √3 * |⟪(a:ℂ)^2,Y • I⟫| < d * (3*‖(a:ℂ)^2‖^2 + 4*‖Y • I‖^2)
  have hx : ⟪(a:ℂ)^2,Y • I⟫ = 0 := by simp [Complex.inner,Complex.real_smul,pow_two]
  rw [hx,abs_zero,mul_zero,norm_pow,norm_smul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have hs : 0 < Y^2 + a^4/4 := Real.sqrt_pos.mp hp
  exact mul_pos hd (by nlinarith only [hs,sq_nonneg Y,sq_nonneg (a^2)])

lemma axial_forces (a b Y Q h : ℝ) :
    tide (axial a b Y Q h) = (-(a^2)/(2 * sep a Y^3):ℝ) • (1:ℂ) ∧
    gravity (axial a b Y Q h) = (-3*Y/sep a Y^3:ℝ) • I := by
  have hs := axial_sep a b Y Q h
  rw [tide,gravity,pull,pull,hs.1,hs.2]
  have hb : base (axial a b Y Q h) = (a^2:ℝ) • (1:ℂ) := by
    simp [base,root,axial,Complex.real_smul]
  rw [minus,plus,hb]
  change (1/2:ℝ) • ((_:ℝ) • (Y • I - _) - (_:ℝ) • (Y • I + _)) = _ ∧
    (-3/2:ℝ) • ((_:ℝ) • (Y • I - _) + (_:ℝ) • (Y • I + _)) = _
  constructor <;> module

end ThreeBody.Release.Escape.Lift
