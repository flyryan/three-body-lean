import TurnProductRegular

/-! Only two rational orders meet both balance equations. -/
namespace Three.TurnProduct
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


theorem options (p : Value P pt (q:K)) (l : Low P z w e T S) :
    (q= -1 ∧ Value P (b*w) 2) ∨ (q=2 ∧ Value P (b*w) (1/2)) := by
  obtain ⟨a,j⟩:=v.data.full _ (finite v p l)
  obtain ⟨g,h⟩:=readings v p l j
  have e : ((q:K)+1)*(q-2)=0 := by
    linear_combination (2+(q:K))*h-((q:K)^2+q)*g
  have t : (q+1)*(q-2)=0:= by exact_mod_cast e
  rcases mul_eq_zero.mp t with k|k
  · have d : q= -1:=by linarith
    rw [d] at g
    norm_num at g
    exact .inl ⟨d,g ▸ j⟩
  · have d : q=2:=by linarith
    rw [d] at g
    push_cast at g
    have z : a=1/2:=by linear_combination g/4
    exact .inr ⟨d,z ▸ j⟩

end
end Three.TurnProduct
