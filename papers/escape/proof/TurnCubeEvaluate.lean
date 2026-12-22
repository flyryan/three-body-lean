import TurnCubeRoot

/-! The logarithmic sum at either nonreal root forces two real identities. -/
namespace Three.TurnCube
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {x₀ y₀ t₀ : ℝ} {q : ℚ}


omit [CharZero E] in
theorem real (n : ∀ x : ℝ, r^2≠k x)
    (u : (k x₀+3*(q:K))=r^2*(k x₀-k y₀-k t₀+3*(q:K))) :
    x₀= -3*(q:ℝ) ∧ y₀= -t₀ := by
  have d : k (x₀+3*(q:ℝ))=r^2*k (x₀-y₀-t₀+3*(q:ℝ)):=by
    simpa only [map_add,map_mul,map_ofNat,map_sub,map_ratCast] using u
  obtain ⟨h,l⟩:=outside n d
  constructor <;> linarith

omit [CharZero E] in
theorem evaluate (g : Value P R r) (d : r^3=8)
    (v : Value P (model P.i R a b l) (24*N r*(q:K))) :
    (a+3*(q:K))=r^2*(a-b-l+3*(q:K)) := by
  have k : Value P 8 (8:K):=by simpa using P.nat 8
  have f:=((k.mul (P.const a)).add ((k.mul ((P.const b).sub (P.const a))).mul (g.pow 2))).add
    ((P.const l).mul (g.pow 5))
  have s:=f.unique v
  unfold N at s
  have t : 8*((a+3*(q:K))-r^2*(a-b-l+3*(q:K)))=0:=by
    linear_combination s-l*r^2*d
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by norm_num))

end
end Three.TurnCube
