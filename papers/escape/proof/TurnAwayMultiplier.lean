import TurnAwayPlace

/-! A common leading equation at finite points away from the two axial shapes. -/
namespace Three.TurnAway
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
variable (v : Here P D z R w b e γ T S h r)
include v


theorem generic (n : N r≠0) (g : Value P (ratio (logD D z) w) (q:K))
    (f : Value P (ratio (logD D z) b) (m:K))
    {u : ℚ} (j : x≠0) (l : Value P (ratio (logD D z) x) (u:K))
    (k : Value P (logD D z b/x) c) (t : c≠0)
    (a₀ : Value P (z/x * TurnOrder.force R w (P.i e) (P.i T)) a) :
    (m=u ∨ m=0 ∧ 0<u) ∧ (m≠0 ∨ 0<u) ∧ q^2-q+q*m/2=0 := by
  obtain ⟨a₁,a₂,a₃⟩:=leading v.data j v.state.nb l f k t
  have lhs:=(((gap v).mul (value v)).mul (TurnOrder.read v.data g f)).add (v.data.vanish.mul g)
  have rhs:=v.data.vanish.mul (a₁.mul a₀)
  rw [TurnOrder.finite v.data v.state,zero_mul,add_zero] at lhs
  rw [zero_mul] at rhs
  have l₀ : z*(x/b*(z/x*TurnOrder.force R w (P.i e) (P.i T))) =
      z^2/b*TurnOrder.force R w (P.i e) (P.i T) := by field_simp [j]
  rw [l₀] at rhs
  have m₀:=(mul_eq_zero.mp (lhs.unique rhs)).resolve_left (mul_ne_zero n v.nr)
  refine ⟨a₂,a₃,?_⟩
  apply Rat.cast_injective (α:=K)
  push_cast
  exact m₀

end
end Three.TurnAway
