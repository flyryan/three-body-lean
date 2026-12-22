import TurnOrderFinite

/-! Reading the local multipliers at a nonzero shape. -/
namespace Three.TurnOrder
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b e γ T S h z x y : E} {q m : ℚ}


theorem read (d : Data P H z) {c f : K}
    (p : Value P x c) (l : Value P y f) :
    Value P (body H x y) (c^2-c+c*f/2) := by
  have h:=((d.quiet.small x p.reg).add (p.pow 2)).sub p
  rw [zero_add] at h
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  exact h.add ((p.mul l).div n (by norm_num))

theorem generic_zero (n : q≠0) (b₀ : m≠0 ∨ 0<1-q) (s : m=1-q ∨ m=0 ∧ 0<1-q)
    (e : q^2-q+q*m/2=0) : False := by
  rcases s with rfl|⟨rfl,k⟩
  · have u : q*(q-1)=0:=by linear_combination 2*e
    have k:=sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left n)
    rcases b₀ with a|a <;> simp [k] at a
  apply mul_ne_zero n k.ne'
  linear_combination -e

theorem generic_pole (n : q<0) (s : m=1 ∨ m=0 ∧ 0<(1:ℚ))
    (e : q^2-q+q*m/2=0) : False := by
  rcases s with rfl|⟨rfl,_⟩ <;> nlinarith

theorem side (n : q<0) (s : m=1 ∨ m=0 ∧ 0<(1:ℚ))
    (e : 2*(q^2-q+q*m/2)+q=m/2) : q= -1/2 := by
  rcases s with rfl|⟨rfl,_⟩
  · have h : (2*q-1)*(2*q+1)=0:=by linear_combination 2*e
    rcases mul_eq_zero.mp h with h|h <;> linarith
  nlinarith

end
end Three.TurnOrder
