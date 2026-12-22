import TurnCubeEvaluate

/-! A nonnegative rational order controls the sign of the value at zero. -/
namespace Three.TurnCube
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {x₀ y₀ t₀ : ℝ} {q : ℚ}


omit [CharZero E] in
theorem constrain [IsAlgClosed K]
    (d : Cubes i R (model i R (k x₀) (k y₀) (k t₀))) :
    x₀≤0 ∧ y₀= -t₀ := by
  obtain ⟨r,g,n⟩:=primitive k
  obtain ⟨P,q,rfl,y,f,j⟩:=d r g
  obtain ⟨u,v⟩:=real n (evaluate y g j)
  have h : (0:ℝ)≤(q:ℝ):=by exact_mod_cast f
  exact ⟨by linarith,v⟩

end
end Three.TurnCube
