import PlanarGapForce

/-! Dividing out the radial multiplicity while retaining a remainder. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {E : Type*} [Field E] {D L : E → E}

lemma correct (d : Law D) (l : Law L) {t ν a g k r : E} {m : ℕ} {n : E}
    (nt : t≠0) (dt : D t=0) (lt : L t=a*t) (dg : D g=0)
    (eq : t^2*D k=n*ν*g-L g+(m:E)*(2*a-ν)*g+r) :
    D (g/t^(2*m))=0 ∧
    t^2*D (k/t^(2*m))=(n-m)*ν*(g/t^(2*m))-L (g/t^(2*m))+r/t^(2*m) := by
  let A := t^(2*m)
  have u : A≠0 := pow_ne_zero _ nt
  have v : D A=0 := by
    rw [show A=t^(2*m) from rfl,power_rate d (a:=0) (by rw [dt,zero_mul]),mul_zero,zero_mul]
  have w : L A=(2*(m:E))*a*A := by simpa [A] using power_rate l lt (2*m)
  have i := congrArg D (div_mul_cancel₀ g u)
  have j := congrArg D (div_mul_cancel₀ k u)
  have z := congrArg L (div_mul_cancel₀ g u)
  rw [prodD d,v,mul_zero,add_zero,dg] at i
  rw [prodD d,v,mul_zero,add_zero] at j
  rw [prodD l,w] at z
  refine ⟨(mul_eq_zero.mp i).resolve_right u,?_⟩
  apply mul_right_cancel₀ u
  rw [mul_assoc, j,eq,add_mul,div_mul_cancel₀ r u,sub_mul,mul_assoc ((n-m)*ν),div_mul_cancel₀ _ u]
  have b := div_mul_cancel₀ g u
  linear_combination z-2*m*a*b


end
end Three.PlanarGap
