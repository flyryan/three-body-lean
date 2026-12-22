import TurnJetFrame

/-! Products of cubic readings with no linear term. -/
namespace Three.TurnJet
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


namespace Jet
omit [CharZero K] [CharZero E] in
lemma add (t : Jet P z x a i j) (s : Jet P z y c k l) :
    Jet P z (x+y) (a+c) (i+k) (j+l) := by
  constructor
  convert t.endval.add s.endval using 1
  rw [map_add,map_add]
  ring

omit [CharZero K] [CharZero E] in
lemma sub (t : Jet P z x a i j) (s : Jet P z y c k l) :
    Jet P z (x-y) (a-c) (i-k) (j-l) := by
  constructor
  convert t.endval.sub s.endval using 1
  rw [map_sub,map_sub]
  ring

omit [CharZero K] [CharZero E] in
lemma mul (t : Jet P z x a i j) (s : Jet P z y c k l) (u : Data P H z) :
    Jet P z (x*y) (a*c) (i*c+a*k) (j*c+a*l) := by
  have r:=((t.endval.mul (P.const c)).add ((P.const a).mul s.endval)).add
    ((u.vanish.mul (t.low u)).mul (s.low u))
  rw [zero_mul,zero_mul,add_zero] at r
  constructor
  convert r using 1
  simp only [map_add,map_mul]
  field_simp [u.nz]
  ring
end Jet

end
end Three.TurnJet
