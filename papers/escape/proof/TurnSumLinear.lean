import TurnSumData

/-! Add local coefficient readings, including the differential cubic test. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


omit [CharZero K] [CharZero E] in
theorem log_add (g : Law H) (f : Log P H z x a b) (t : Log P H z y c d) :
    Log P H z (x+y) (a+c) (b+d) := by
  refine ⟨f.rate.add t.rate,?_,?_⟩
  · rw [map_add]
    convert f.quad.add t.quad using 1
    ring
  · rw [map_add,map_add,g.add]
    convert f.cubic.add t.cubic using 1 <;> ring

omit [CharZero K] [CharZero E] in
theorem fifth_add (f : Fifth P z x a b c d) (t : Fifth P z y u v l m) :
    Fifth P z (x+y) (a+u) (b+v) (c+l) (d+m) := by
  obtain ⟨i,r⟩:=f
  obtain ⟨j,s⟩:=t
  refine ⟨i+j,?_⟩
  simp only [map_add]
  convert r.add s using 1
  rw [TurnZero.U,TurnZero.U,TurnZero.U]
  ring

omit [CharZero K] [CharZero E] in
theorem fifth_zero (P : LineValue.Point K E) (z : E) :
    Fifth P z 0 0 0 0 0 := by
  refine ⟨0,?_⟩
  simpa [TurnZero.U] using P.zero

omit [CharZero K] [CharZero E] in
theorem log_zero (P : LineValue.Point K E) (z : E) (g : Law H) :
    Log P H z 0 0 0 := by
  refine ⟨P.zero,?_,?_⟩ <;> simpa [g.zero] using P.zero

end
end Three.TurnSum
