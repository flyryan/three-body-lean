import TurnEndOrder

/-! A linear reading with the sign restored to the original variable. -/
namespace Three.TurnEnd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


def Rate (P : LineValue.Point K E) (z x : E) (a : K) : Prop :=
  Value P ((x-P.i a)/z) 0

def Cases (P : LineValue.Point K E) (z x w : E) (T : K) : Prop :=
  (T≠0 ∧ Rate P z x 0 ∧ Flat P z w (1/T)) ∨
  (Rate P z x 1 ∧ ∃ c, c≠0 ∧ Value P (z*w) c ∧ Value P (w-P.i c/z) 0) ∨
  (T=0 ∧ Rate P z x 4)

theorem unit (u : Value P w a) (n : a≠0) : Cases P z (-pt) w T := by
  obtain ⟨nt,f⟩:=TurnLimit.unit v u n
  refine .inl ⟨nt,?_,f⟩
  have h:= (((f.deriv v.data).first v.data).div u n).neg
  simp only [map_zero,sub_zero,zero_div,neg_zero] at h
  unfold Rate
  rw [map_zero,sub_zero,ratio]
  convert h using 1
  ring

theorem classify : Cases P z (-pt) w T := by
  by_cases n : w∈P.S
  · obtain ⟨a,g⟩:=v.data.full w n
    exact unit v g (fun k=>TurnReject.no_zero v (k ▸ g))
  obtain ⟨q,p⟩:=v.data.value v.nw
  rcases options v n p with rfl|⟨rfl,t⟩
  · obtain ⟨u,s⟩:=TurnSimple.principal v (by simpa using p)
    refine .inr (.inl ⟨?_,s⟩)
    unfold Rate
    rw [map_one]
    convert u.neg using 1 <;> ring
  · refine .inr (.inr ⟨t,?_⟩)
    have u:=TurnFourth.first v t (by simpa using p)
    unfold Rate
    rw [map_ofNat]
    convert u.neg using 1 <;> ring

end
end Three.TurnEnd
