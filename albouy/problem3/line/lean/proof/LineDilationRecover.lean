import LineDilationRank

/-! Dependence of the original coordinates forces every ratio-fixing variation to fix both -/
namespace Three.LineDilation
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {L : Type*} [Field L] [CharZero L] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


omit [CharZero L] in
lemma position (c : Law W) (e : l ≠ 0)
    (a : W (l^2*x) = 0) (d : W (l^2*z) = 0) : z*W x-x*W z = 0 := by
  rw [prodD c] at a d
  apply (mul_eq_zero.mp (show l^2*(z*W x-x*W z) = 0 by
    linear_combination z*a - x*d)).resolve_left
  exact pow_ne_zero _ e

lemma recover (h : Laws j x z p q F b A B R) (n : q ≠ 0) (k : p*z-q*x ≠ 0)
    (y : ¬ LineChart.Free j x z) (v : Law W) (w : ∀ c, W (j c) = 0)
    (e : z*W x-x*W z = 0) : W x = 0 ∧ W z = 0 := by
  have m : F z ≠ 0 := h.zdot.symm ▸ mul_ne_zero (by norm_num) n
  have d : p*W z-q*W x = 0 := by
    by_contra u
    apply y
    apply free h.law v h.fixed w m
    rw [h.xdot,h.zdot,mul_assoc,mul_assoc,←mul_sub]
    exact mul_ne_zero (by norm_num) u
  constructor
  · apply (mul_eq_zero.mp (show (p*z-q*x)*W x = 0 by linear_combination p*e + x*d)).resolve_left k
  apply (mul_eq_zero.mp (show (p*z-q*x)*W z = 0 by linear_combination q*e + z*d)).resolve_left k

end
end Three.LineDilation
