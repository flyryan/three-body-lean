import TurnModelFinal

/-! A cubic root whose square is outside the real constants. -/
namespace Three.TurnCube
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {x₀ y₀ t₀ : ℝ} {q : ℚ}


theorem primitive [IsAlgClosed K] (k : ℝ →+* K) :
    ∃ r : K, r^3=8 ∧ ∀ x : ℝ, r^2≠k x := by
  obtain ⟨r,g⟩:=LineComplex.quadratic (x:=(1:K)) (y:=2) (u:=4) one_ne_zero
  refine ⟨r,by linear_combination (r-2)*g,?_⟩
  intro x p
  have d : (r^2)^2+4*r^2+16=0:=by linear_combination (r^2-2*r+4)*g
  rw [p] at d
  have h : x^2+4*x+16=0:=by
    apply k.injective
    simpa only [map_pow,map_add,map_mul,map_zero,map_ofNat] using d
  nlinarith [sq_nonneg (x+2)]

omit [CharZero K] [CharZero E] in
theorem outside (n : ∀ x : ℝ, r^2≠k x)
    (u : k x₀=r^2*k y₀) : x₀=0 ∧ y₀=0 := by
  have f : y₀=0:=by
    by_contra l
    apply n (x₀/y₀)
    rw [map_div₀,u,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ k.injective).mpr l)]
  exact ⟨k.injective (by rw [u,f,map_zero,mul_zero]),f⟩

end
end Three.TurnCube
