module

public import ThreeBody.EscapeSphere

/-! # The Hopf identity and the two equal physical sides -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace
variable {x y : ℂ} {p q : Space3} {δ ε : ℝ}

lemma dot3 (p q : Space3) : ⟪p,q⟫ = p 0*q 0 + p 1*q 1 + p 2*q 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

lemma norm3 (p : Space3) : ‖p‖^2 = p 0^2 + p 1^2 + p 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot3]
  ring

lemma complex_dot (x y : ℂ) : ⟪x,y⟫ = x.re*y.re+x.im*y.im := by
  have hh := norm_add_sq_real x y
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im] at hh
  linarith only [hh]

lemma complex_area (x y : ℂ) :
    ⟪x,y⟫^2 + (x.re*y.im-x.im*y.re)^2 = ‖x‖^2 * ‖y‖^2 := by
  simp only [complex_dot,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma hopf (x y : ℂ) :
    (3*‖x‖^2-4*‖y‖^2)^2+(4*√3*⟪x,y⟫)^2+
      (4*√3*(x.re*y.im-x.im*y.re))^2 = sizeSq x y^2 := by
  unfold sizeSq
  rw [mul_pow (4*√3),mul_pow (4*√3),mul_pow (4:ℝ) (√3),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linear_combination 48 * complex_area x y

lemma size_pos (hx : x ≠ 0 ∨ y ≠ 0) : 0 < sizeSq x y := by
  unfold sizeSq
  rcases hx with h|h <;> positivity

lemma shape_unit (h : 0 < sizeSq x y) : ‖shape x y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm3,one_pow]
  change ((3*‖x‖^2-4*‖y‖^2)/sizeSq x y)^2 + ((4*√3*⟪x,y⟫)/sizeSq x y)^2 +
    ((4*√3*(x.re*y.im-x.im*y.re))/sizeSq x y)^2 = 1
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,hopf,div_self (sq_pos_of_pos h).ne']

lemma shape_sphere (h : 0 < sizeSq x y) : shape x y ∈ Metric.sphere (0 : Space3) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,shape_unit h]

lemma equal_sides : ⟪x,y⟫ = 0 ↔ ‖y+x/2‖ = ‖y-x/2‖ := by
  have hs : x/2 = ((1:ℝ)/2) • x := by
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),hs,norm_add_sq_real,norm_sub_sq_real,
    inner_smul_right,real_inner_comm x y]
  constructor <;> intro h <;> linarith only [h]

theorem on_circle (h : 0 < sizeSq x y) :
    shape x y ∈ circle ↔ ‖y+x/2‖ = ‖y-x/2‖ := by
  change (‖shape x y‖ = 1 ∧ (4*√3*⟪x,y⟫)/sizeSq x y = 0) ↔ _
  rw [shape_unit h,← equal_sides,div_eq_zero_iff,mul_eq_zero]
  simp [h.ne',show (4:ℝ)*√3 ≠ 0 by positivity]

lemma CloseToCircle.size (h : CloseToCircle δ x y) : 0 < sizeSq x y := by
  have hn : 0 ≤ sizeSq x y := by unfold sizeSq; positivity
  apply hn.lt_of_ne
  intro he
  change _ < δ * sizeSq x y at h
  rw [← he,mul_zero] at h
  exact h.not_ge (by positivity)

lemma close_iff (h : 0 < sizeSq x y) :
    CloseToCircle δ x y ↔ |shape x y 1| < δ := by
  change 4*√3*|⟪x,y⟫| < δ*sizeSq x y ↔ |(4*√3*⟪x,y⟫)/sizeSq x y| < δ
  rw [abs_div,abs_of_pos h,abs_mul,abs_of_pos (by positivity : (0:ℝ)<4*√3),div_lt_iff₀ h]

end ThreeBody.Release.Escape
