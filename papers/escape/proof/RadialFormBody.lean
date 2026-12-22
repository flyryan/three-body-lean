import RadialFormRead

/-! A rational expression with three displayed singular contributions. -/
namespace Three.RadialForm
noncomputable section
open MvPolynomial LineValue
variable {K E F : Type} [Field K] [Field E] [Field F] {k : ℝ →+* K} {i : ℝ →+* E}
  {P : LineValue.Point K E} {T r : E} {a b : K}

def body (i : ℝ →+* E) (T z r A B D : E) (p : Expr) : E :=
  read i T r p + A/(r*(r+T)^2*z) + B*(r+T)⁻¹/z^3 + D/z^4

lemma push (u : E →+* F) (i : ℝ →+* E) (T z r A B D : E) (p : Expr) :
    u (body i T z r A B D p) =
      body (u.comp i) (u T) (u z) (u r) (u A) (u B) (u D) p := by
  simp only [body,map_add,map_div₀,map_inv₀,map_pow,map_mul,read_map]
end
end Three.RadialForm
