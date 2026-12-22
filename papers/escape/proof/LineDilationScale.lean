import LineKineticFinal

/-! Zero energy is unchanged by a free change of length and speed -/
namespace Three.LineDilation
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {L : Type*} [Field L] [CharZero L] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


def rescale (l : L) (F : L → L) (u : L) := (l^3)⁻¹ * F u

omit [CharZero L] in
lemma terms (j : ℂ →+* L) (l x z : L) (A : Ray ℂ) :
    LineKinetic.value j (l^2*x) (l^2*z) A = LineKinetic.value j x z A/l^2 ∧
    dx j (l^2*x) (l^2*z) A = dx j x z A/l^4 ∧
    dz j (l^2*x) (l^2*z) A = dz j x z A/l^4 := by
  unfold LineKinetic.value dx dz
  rw [mul_left_comm (j A.a),←mul_sub,mul_inv]
  simp only [div_eq_mul_inv,←inv_pow]
  refine ⟨by ring,by ring,by ring⟩

omit [CharZero L] in
lemma length (d : Law F) (k : F l = 0) (e : l ≠ 0) (y : F x = 2*p) :
    rescale l F (l^2*x) = 2*(p/l) := by
  rw [rescale,prodD d,powerD d,k,y]
  field_simp
  ring

omit [CharZero L] in
lemma speed (d : Law F) (k : F l = 0) (e : l ≠ 0) (p : L) :
    rescale l F (p/l) = F p/l^4 := by
  rw [rescale,div_eq_mul_inv,prodD d,LineResidue.inv d e,k]
  field_simp
  ring

end
end Three.LineDilation
