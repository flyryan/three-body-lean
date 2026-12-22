import TurnJetDivide

/-! Euler derivatives in a cubic reading multiply each coefficient by its order. -/
namespace Three.TurnJet
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


namespace Jet
theorem deriv (t : Jet P z x a i j) (u : Data P H z) :
    Jet P z (H x) 0 (2*i) (3*j) := by
  have f:=IsoTaylor.shift u t.endval
  rw [u.law.sub,u.law.sub,u.fixed,prodD u.law,u.fixed,powerD u.law,u.hz] at f
  constructor
  convert f using 1
  · simp only [map_mul,map_ofNat,map_zero]
    push_cast
    ring

omit [CharZero K] [CharZero E] in
lemma negligible (r : Value P z 0) (h : x∈P.S) (n : z≠0) :
    Jet P z (z^4*x) 0 0 0 := by
  constructor
  simp only [map_zero,sub_zero,zero_mul]
  rw [show z^4*x/z^3=z*x by field_simp]
  exact small_product r h

end Jet

end
end Three.TurnJet
