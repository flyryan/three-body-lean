import TurnFifthFinal

/-! Record enough coefficients to add all branches without requiring integer powers on each. -/
namespace Three.TurnLocal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


structure Log (P : LineValue.Point K E) (H : E → E) (z y : E) (a i : K) : Prop where
  rate : Value P y a
  quad : Value P ((y-P.i a)/z^2) i
  cubic : Value P ((2*H y-5*(y-P.i a)+P.i i*z^2)/z^3) (a/8)

def Fifth (P : LineValue.Point K E) (z w : E) (a i j k : K) :=
  ∃ f : K, Value P ((TurnZero.U z w-P.i a-P.i i*z^2-P.i j*z^3-P.i f*z^4)/z^5) k

structure Record (P : LineValue.Point K E) (H : E → E) (z w : E) (a i d j l k : K) : Prop where
  log : Log P H z (ratio H w) a i
  fifth : Fifth P z w d j l k

theorem from_jet (u : Data P H z) (v : TurnJet.Jet P z y a i (a/8)) :
    Log P H z y a i := by
  refine ⟨v.base u,v.low u,?_⟩
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have five : Value P 5 (5:K) := by simpa using P.nat 5
  have w:=(two.mul (v.deriv u).endval).sub (five.mul v.endval)
  simp only [map_zero,map_mul,map_ofNat] at w
  convert w using 1 <;> ring

omit [CharZero K] [CharZero E] in
theorem ordinary (u : Data P H z) (v : Value P ((w-P.i i)/z^2) k) :
    Fifth P z w 0 0 i k := by
  refine ⟨0,?_⟩
  convert v using 1
  simp only [TurnZero.U,map_zero,zero_mul,sub_zero]
  field_simp [u.nz]

end
end Three.TurnLocal
