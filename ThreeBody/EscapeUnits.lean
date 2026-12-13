module

public import ThreeBody.EscapeBodies

/-! # Length, velocity and time scales for arbitrary negative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

/-- With length and velocity factors a,b, normalized time runs at rate k. -/
structure Scale (M : Masses) (e E a b k : ℝ) : Prop where
  length : 0 < a
  speed : 0 < b
  clock : 0 < k
  drift : a*k = b
  force : b*k = M.G*M.m₁*(a^2)⁻¹
  square : b^2 = M.G*M.m₁/a
  energy : M.G*M.m₁^2/a*e = E

theorem rescale (M : Masses) (he : e < 0) (hE : E < 0) :
    ∃ a b k, Scale M e E a b k := by
  let a := M.G*M.m₁^2*(-e)/(-E)
  let b := √(M.G*M.m₁/a)
  have hg := M.grav
  have hm := M.h₁
  have ha : 0 < a := div_pos (mul_pos (by positivity) (neg_pos.mpr he)) (neg_pos.mpr hE)
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b^2 = M.G*M.m₁/a := sq_sqrt (by positivity)
  refine ⟨a,b,b/a,ha,hb,by positivity,mul_div_cancel₀ _ ha.ne',?_,hb2,?_⟩
  · rw [← mul_div_assoc,← sq,hb2]
    field_simp
  · unfold a
    have := he.ne
    have := hE.ne
    field_simp

lemma cross_scale (a b : ℝ) (x y : ℂ) :
    cross (a • x) (b • y) = a*b*cross x y := by
  simp only [cross,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

lemma shape_scale (ha : 0 < a) (x y : ℂ) : shape (a • x) (a • y) = shape x y := by
  have hd : sizeSq (a • x) (a • y) = a^2 * sizeSq x y := by
    simp only [sizeSq,norm_smul_of_nonneg ha.le]
    ring
  have h (c : ℝ) : a^2*c / sizeSq (a • x) (a • y) = c / sizeSq x y := by
    rw [hd,mul_div_mul_left _ _ (by positivity : a^2 ≠ 0)]
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  constructor
  · change (3*‖a • x‖^2-4*‖a • y‖^2)/sizeSq (a • x) (a • y) =
      (3*‖x‖^2-4*‖y‖^2)/sizeSq x y
    rw [← h,norm_smul_of_nonneg ha.le,norm_smul_of_nonneg ha.le]
    ring
  constructor
  · change (4*√3*⟪a • x,a • y⟫)/sizeSq (a • x) (a • y) = (4*√3*⟪x,y⟫)/sizeSq x y
    rw [← h,real_inner_smul_left,real_inner_smul_right]
    ring
  · change (4*√3*cross (a • x) (a • y))/sizeSq (a • x) (a • y) =
      (4*√3*cross x y)/sizeSq x y
    rw [← h,cross_scale]
    ring

lemma assembled_shape (ha : 0 < a) (x y : ℂ) :
    bodyShape (assemble a x y) = shape x y := by
  rw [bodyShape,leftGap,base_eq,outer_eq,shape_scale ha]

lemma pull_scale (ha : 0 < a) (x : ℂ) : pull (a • x) = (a^2)⁻¹ • pull x := by
  rw [pull,pull,norm_smul_of_nonneg ha.le,mul_pow,mul_inv,smul_smul,smul_smul]
  congr 1
  field_simp

lemma Scale.future (A : Scale M e E a b k) :
    Tendsto (fun t => k*t) atTop atTop := tendsto_id.const_mul_atTop A.clock

lemma Scale.past (A : Scale M e E a b k) :
    Tendsto (fun t => k*t) atBot atBot := tendsto_id.const_mul_atBot A.clock

end ThreeBody.Release.Escape
