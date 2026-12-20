import LineConstantsBase

/-! The dilation proof preserves every specified coefficient -/
namespace Three.LineConstants
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {i : ℂ →+* K} {j : K →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


omit [CharZero K] [CharZero L] in
lemma independent (d : Law F) (e : Law U) (f : ∀ c, F (j c) = 0) (g : ∀ c, U (j c) = 0)
    (m : F z ≠ 0) (k : F x*U z-F z*U x ≠ 0) : LineChart.Free j x z := by
  have t : Law (fun y => U z*F y - F z*U y) :=
    (d.scale (U z)).minus (e.scale (F z))
  refine ⟨_,_,t,d,fun c => ?_,f,?_,?_,m⟩
  · rw [f,g,mul_zero,mul_zero,sub_zero]
  · rwa [mul_comm (U z)]
  ring

variable (m : Motion i j x z p q F b a w r s t) (n : q ≠ 0) (k : p*z-q*x ≠ 0)
include m n k

omit [CharZero K] in
lemma rank (c : LineDilation.Factor (j.comp i) x z l F U) (y : ∀ h, U (j h) = 0) :
    LineChart.Free j (l^2*x) (l^2*z) := by
  have g : (2:L) ≠ 0 := by norm_num
  refine independent m.1.law c.law m.2 y ?_ ?_
  · rw [prodD m.1.law,powerD m.1.law,c.rigid,m.1.zdot,mul_zero,zero_mul,zero_add]
    exact mul_ne_zero (pow_ne_zero _ c.ne) (mul_ne_zero g n)
  convert mul_ne_zero (mul_ne_zero (by norm_num : (4:L) ≠ 0) (pow_ne_zero 3 c.ne)) k using 1
  rw [prodD m.1.law,prodD m.1.law,prodD c.law,prodD c.law,powerD m.1.law,powerD c.law,
    c.rigid,c.ldot,m.1.xdot,m.1.zdot,c.left,c.right]
  ring

omit [CharZero K] in
lemma recover (y : ¬ LineChart.Free j x z) (v : Law W) (h : ∀ c, W (j c) = 0)
    (e : z*W x-x*W z = 0) : W x = 0 ∧ W z = 0 := by
  have a₀ : F z ≠ 0 := m.1.zdot.symm ▸ mul_ne_zero (by norm_num) n
  have d : p*W z-q*W x = 0 := by
    by_contra u
    apply y
    apply independent m.1.law v m.2 h a₀
    rw [m.1.xdot,m.1.zdot,mul_assoc,mul_assoc,←mul_sub]
    exact mul_ne_zero (by norm_num) u
  exact ⟨(mul_eq_zero.mp (show (p*z-q*x)*W x = 0 by linear_combination p*e + x*d)).resolve_left k,
    (mul_eq_zero.mp (show (p*z-q*x)*W z = 0 by linear_combination q*e + z*d)).resolve_left k⟩

end
end Three.LineConstants
