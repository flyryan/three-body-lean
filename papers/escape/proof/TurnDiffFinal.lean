import TurnDiffUnit

/-! An equation that increases the order of the difference cannot have two distinct solutions. -/
namespace Three.TurnDiff
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W x' y' : E}


omit [CharZero K] [CharZero E] in
theorem coincide {t y y' : E}
    (nt : Value P t a) (n : a≠0) (d : Value P z 0)
    (f : Agree P (x-x') y y') (h : (x-x')*t=z*(y-y')) :
    x=x' := by
  by_contra k
  have m : t=z*((y-y')/(x-x')) := by
    rw [←mul_div_assoc,←h,mul_comm (x-x'),mul_div_cancel_right₀ _ (sub_ne_zero.mpr k)]
  have s:=small_product d f.diff
  rw [←m] at s
  exact n (nt.unique s)

omit [CharZero K] [CharZero E] in
theorem original (u : x∈P.S) (v : x'∈P.S) (e : x≠x') : Agree P (x-x') x x' :=
  ⟨u,v,by rw [div_self (sub_ne_zero.mpr e)];exact P.S.one_mem⟩

end
end Three.TurnDiff
