import TurnJetAlgebra

/-! Read a quotient by a unit using the product identity in reverse. -/
namespace Three.TurnJet
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


namespace Jet

omit [CharZero K] [CharZero E] in
theorem cancel (t : Jet P z (x*y) (a*c) (i*c+a*k) (j*c+a*l))
    (s : Jet P z y c k l) (u : Data P H z) (n : c≠0) :
    Jet P z x a i j := by
  have f:= (t.endval.sub ((P.const a).mul s.endval)).sub
    (((P.const i).mul u.vanish).mul (s.low u))
  rw [add_sub_cancel_right,mul_zero,zero_mul,sub_zero] at f
  have h:=(s.base u).reduce (r:=(x-P.i a-P.i i*z^2)/z^3) n f (by
    simp only [map_mul,map_add]
    field_simp [u.nz]
    ring)
  rw [mul_div_cancel_right₀ _ n] at h
  exact ⟨h⟩

omit [CharZero K] [CharZero E] in
theorem div (t : Jet P z x a i j) (s : Jet P z y c k l) (u : Data P H z) (n : c≠0) :
    Jet P z (x/y) (a/c) ((i-a/c*k)/c) ((j-a/c*l)/c) := by
  apply cancel _ s u n
  rw [div_mul_cancel₀ _ ((s.base u).ne n),div_mul_cancel₀ _ n,
    div_mul_cancel₀ _ n,div_mul_cancel₀ _ n,sub_add_cancel,sub_add_cancel]
  exact t

end Jet

end
end Three.TurnJet
