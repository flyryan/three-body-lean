import TurnAwayMultiplier

/-! At a non-axial ordinary place a zero requires a cube root of eight. -/
namespace Three.TurnAway
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
variable (v : Here P D z R w b e γ T S h r)
include v


theorem no_zero (n : N r≠0) (j : r^3≠8) (zero : Value P w 0) : False := by
  obtain ⟨q,h₀,g⟩ := v.data.positive zero v.state.nw
  obtain ⟨m,f⟩ := v.data.value v.state.nb
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have a:=(two.mul (value v)).mul ((gravity v).sub ((rot v n).mul zero))
  rw [mul_zero,sub_zero] at a
  have a' : Value P (logD D z b/(z/w)) (2*r*pull r) := by
    rw [logD,v.state.speed,show z*(2*R*(pull R/w-spin (P.i T) (P.i S) R))/(z/w)=
      2*R*(pull R-spin (P.i T) (P.i S) R*w) by field_simp [v.data.nz,v.state.nw]]
    exact a
  have b₀:=(compare v.data.law v.data.nz v.state.nw (uniform v.data) g)
  have a₀: Value P (ratio (logD D z) (z/w)) ((1-q:ℚ):K):=by simpa using b₀
  have t:=(((value v).pow 3).add (P.const e)).sub ((((P.const T).mul
    ((value v).pow 3)).mul zero))
  have h₁ : Value P (z/(z/w)*TurnOrder.force R w (P.i e) (P.i T)) (r^3+e) := by
    rw [TurnOrder.force,show z/(z/w)=w by field_simp [v.data.nz,v.state.nw],
      mul_sub,mul_div_cancel₀ _ v.state.nw,mul_comm w]
    simpa only [mul_zero,sub_zero] using t
  obtain ⟨i,k,d⟩:=generic v n g f (div_ne_zero v.data.nz v.state.nw) a₀ a'
    (mul_ne_zero (mul_ne_zero (by norm_num) v.nr) (pull_ne v.nr j)) h₁
  exact generic_zero h₀.ne' k i d

end
end Three.TurnAway
