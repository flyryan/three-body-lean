import TurnHighBalance

/-! At order four both leading coefficients are forced. -/
namespace Three.TurnHigh
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
include v


theorem high (t : T=0) (p : Value P pt (q:K)) (l : q≤ -4) :
    q= -4 ∧ Value P iv (-8*S/9) ∧ Value P bt (-S/9) := by
  have s : S≠0:=by
    rcases v.axis with k|k
    · exact (k.1 t).elim
    · exact k.2
  have g:=regular_order v p
  obtain ⟨a,u⟩:=v.data.full _ (v.data.no_pole g (by linarith))
  obtain ⟨f,h⟩:=balance v t p l u
  have n : a≠0 := by
    intro r
    rw [r,zero_add] at h
    have d : (q:K)^2+2*(q:K)=0 := by
      apply mul_left_cancel₀ s
      linear_combination h
    have k : q^2+2*q=0:=by exact_mod_cast d
    nlinarith
  have k:=fork v.data (inv_ne_zero (mul_ne_zero (pow_ne_zero 4 v.data.nz) v.nw)) g u
  have r : q= -4 := by
    have y:=(k.resolve_right (fun x=>n x.2)).1
    linarith
  rw [r] at h
  push_cast at h
  have e : a= -8*S/9:=by linear_combination h/9
  have c : -(a+S)= -S/9:=by linear_combination -e
  exact ⟨r,e ▸ u,c ▸ f⟩

end
end Three.TurnHigh
