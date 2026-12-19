module

public import Tilt.Projection

/-! Newton's acceleration along the moving orthonormal frame. -/
@[expose] public section
noncomputable section
namespace Tilt.Projected
open scoped Matrix
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {e f n : V F} {m l o k : F}
  (p : Projected D M q v e f n m l o k)
include p

omit [IsStrictOrderedRing F] in
theorem normal (i) : D k * comp q f i + 2*k*D (comp q f i) + k*o*comp q e i = 0 := by
  have g := comp_diff p.path.second n
  rw [p.zv,diffV_mul,M.normal p.inside,p.frame.dn,comp_scale,p.yv] at g
  have r := congrFun g i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,diffV_apply] at r
  linear_combination r

omit [IsStrictOrderedRing F] in
theorem ratio : k*D o = o*D k := by
  have g := congrArg D p.frame.rate
  rw [D.leibniz,D.leibniz,p.frame.dl,p.frame.dm] at g
  simp only [smul_eq_mul,mul_zero,add_zero] at g
  apply mul_left_cancel₀ p.frame.lp.ne'
  linear_combination k*g - D k * p.frame.rate

theorem ax : comp (M.accel q) e = diffV D (diffV D (comp q e)) := by
  have g := comp_diff p.path.second e
  rw [p.xv,diffV_sub,diffV_mul,p.frame.de,comp_scale,p.yv] at g
  ext i
  have r := congrFun g i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diffV_apply] at r ⊢
  apply mul_left_cancel₀ p.kp.ne'
  linear_combination -k*r - o*p.normal i - comp q f i * p.ratio

omit [IsStrictOrderedRing F] in
theorem ay : comp (M.accel q) f = diffV D (diffV D (comp q f)) +
    (2*o) • diffV D (comp q e) + (D o) • comp q e - (o^2+k^2) • comp q f := by
  have g := comp_diff p.path.second f
  rw [p.yv,diffV_add,diffV_mul,p.frame.df,comp_add,comp_scale,comp_scale,p.xv,p.zv] at g
  ext i
  have r := congrFun g i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diffV_apply] at r ⊢
  linear_combination -r

theorem scaled :
    ∃ X Y : F, 0 < X ∧ 0 < Y ∧ ∃ A B : V F, Label M A B ∧
      comp q e = X • A ∧ comp q f = Y • B ∧ l = k*Y^2 ∧ m = o*Y^2 := by
  obtain ⟨he,hf⟩ := p.frame.basis.rigid p.inside p.tri
  obtain ⟨X,xp,xx⟩ := Roots.pos _ (M.ip_pos he)
  obtain ⟨Y,yp,yy⟩ := Roots.pos _ (M.ip_pos hf)
  let A := X⁻¹ • comp q e
  let B := Y⁻¹ • comp q f
  have u : M.axial (comp q e) = 0 := by rw [← M.projection,p.path.centered,zero_dotProduct]
  have z : M.axial (comp q f) = 0 := by rw [← M.projection,p.path.centered,zero_dotProduct]
  have a : Label M A B := by
    unfold A B
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [M.axial_scale,u,mul_zero]
    · rw [M.axial_scale,z,mul_zero]
    · rw [M.ip_scaleL,M.ip_scale,← xx]; field_simp
    · rw [M.ip_scaleL,M.ip_scale,← yy]; field_simp
    · rw [M.ip_scaleL,M.ip_scale,p.perpendicular,mul_zero,mul_zero]
  refine ⟨X,Y,xp,yp,A,B,a,?_,?_,by rw [yy,p.lock],?_⟩
  · unfold A; rw [smul_smul,mul_inv_cancel₀ xp.ne',one_smul]
  · unfold B; rw [smul_smul,mul_inv_cancel₀ yp.ne',one_smul]
  · apply mul_right_cancel₀ p.kp.ne'
    rw [← p.frame.rate,p.lock,yy]; ring

theorem full {A B : V F} {X Y : F} (lab : Label M A B) (yp : 0 < Y)
    (xx : comp q e = X • A) (yy : comp q f = Y • B) (kl : l = k*Y^2) :
    diffV D B = -(o*X/(2*Y)) • A ∧ diffV D A = (o*X/(2*Y)) • B := by
  have dk := congrArg D kl
  rw [p.frame.dl,sq,D.leibniz,D.leibniz] at dk
  simp only [smul_eq_mul] at dk
  have db : diffV D B = -(o*X/(2*Y)) • A := by
    ext i
    have g := p.normal i
    rw [xx,yy] at g
    simp only [Pi.smul_apply,smul_eq_mul,D.leibniz,diffV_apply] at g ⊢
    have := p.kp
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero yp.ne' p.kp.ne')
    linear_combination Y*g + B i*dk
  refine ⟨db,?_⟩
  have r : M.axial (diffV D A) = 0 := by
    rw [← M.diff_axial p.path.constant,lab.ca,map_zero]
  have t : M.ip A (diffV D A) = 0 := by
    have g := congrArg D lab.aa
    rw [M.diff_ip p.path.constant,M.ip_swap _ A,D.map_one_eq_zero] at g
    linear_combination g/2
  have h := congrArg D lab.ab
  rw [M.diff_ip p.path.constant,db,M.ip_scale,lab.aa,mul_one,map_zero] at h
  rw [lab.expand _ r,t,zero_smul,zero_add,M.ip_swap B]
  rw [← sub_eq_add_neg] at h
  rw [sub_eq_zero.mp h]

end Tilt.Projected
