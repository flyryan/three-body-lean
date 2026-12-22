import TurnLimitBasic

/-! A regular source with a nonnegative integer multiplier cannot sustain a pole. -/
namespace Three.TurnLimit
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


omit v in
theorem remains (d : Data P H z) (u : Value P y (q:K)) (g : 0≤q)
    (j : Value P x a) (l : H b=y*b+x) : b∈P.S := by
  by_contra p
  have n : b≠0:=fun t=>p (t.symm ▸ P.S.zero_mem)
  have k : Value P (ratio H b) (q:K) := by
    rw [ratio,l,add_div,mul_div_cancel_right₀ _ n,div_eq_mul_inv]
    simpa using u.add (j.mul (inverse_at_pole p))
  exact p (d.no_pole k g)

omit [CharZero K] [CharZero E] in
theorem drive_at (u : Value P w⁻¹ a) :
    Value P (drive z (P.i T) (P.i S) w) (a-T) := by
  simpa [drive,div_eq_mul_inv] using ((grav_at v).mul u).sub (spin_at v)

omit [CharZero K] [CharZero E] in
theorem pull_at (u : Value P w⁻¹ a) :
    Value P (pullBack z (P.i e) (P.i T) w) (a-T) := by
  simpa [pullBack,div_eq_mul_inv] using
    ((P.one.add ((P.const e).mul (v.data.vanish.pow 3))).mul u).sub (P.const T)

omit [CharZero K] [CharZero E] in
theorem pay_at (u : Value P w⁻¹ a) :
    Value P (pay z (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h) w)
      (2*γ*(h*a^2+a)-γ*T) := by
  have k : Value P 2 (2:K):=by simpa using P.nat 2
  simpa [pay,div_eq_mul_inv] using
    (((k.mul (P.const γ)).mul (((P.const h).mul (u.pow 2)).add
      ((P.one.add ((P.const e).mul v.data.vanish)).mul u))).sub
      ((P.const γ).mul (P.const T))).sub
      (((P.const S).mul (v.data.vanish.pow 2)).div (band_at v) one_ne_zero)

end
end Three.TurnLimit
