import TurnAwayNoZero

/-! No pole of inverse size off the finite axial shapes and zero. -/
namespace Three.TurnAway
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
variable (v : Here P D z R w b e γ T S h r)
include v


theorem regular (n : N r≠0) : w∈P.S := by
  by_contra l
  have zero:=inverse_at_pole l
  obtain ⟨q,h₀,g⟩ := v.data.pole l
  obtain ⟨m,f⟩ := v.data.value v.state.nb
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have a:=(two.mul (value v)).mul (((gravity v).mul zero).sub (rot v n))
  rw [mul_zero,zero_sub] at a
  have a' : Value P (logD D z b/z) (2*r*(-spin T S r)) := by
    rw [logD,mul_div_cancel_left₀ _ v.data.nz,v.state.speed,div_eq_mul_inv (pull R)]
    exact a
  have t:=((((value v).pow 3).add (P.const e)).mul zero).sub
    ((P.const T).mul ((value v).pow 3))
  have h₁ : Value P (z/z*TurnOrder.force R w (P.i e) (P.i T)) (-(T*r^3)) := by
    rw [div_self v.data.nz,one_mul,TurnOrder.force,div_eq_mul_inv]
    simpa only [mul_zero,zero_sub] using t
  have u : Value P (ratio (logD D z) z) ((1:ℚ):K):=by simpa using uniform v.data
  obtain ⟨i,_,d⟩:=generic v n g f v.data.nz u a'
    (mul_ne_zero (mul_ne_zero (by norm_num) v.nr) (neg_ne_zero.mpr (spin_ne v.axis n))) h₁
  exact generic_pole h₀ i d

theorem ordinary (n : N r≠0) (j : r^3≠8) : ∃ a : K, Value P w a ∧ a≠0 := by
  obtain ⟨a,h⟩ := v.data.full _ (regular v n)
  exact ⟨a,h,fun e=>no_zero v n j (e ▸ h)⟩

end
end Three.TurnAway
