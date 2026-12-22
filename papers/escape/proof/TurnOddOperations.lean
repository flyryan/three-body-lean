import TurnOddFrame

/-! The quadratic coefficient cannot enter a cubic product when the first-order terms vanish. -/
namespace Three.TurnOdd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


namespace Odd

omit [CharZero K] [CharZero E] in
lemma mul (r : Odd P z x a j) (s : Odd P z y c l) (u : Data P H z) :
    Odd P z (x*y) (a*c) (j*c+a*l) := by
  obtain ⟨_,v⟩:=r.get
  obtain ⟨_,w⟩:=s.get
  exact ofJet (v.mul w u)

omit [CharZero K] [CharZero E] in
lemma sq (r : Odd P z x a j) (u : Data P H z) :
    Odd P z (x^2) (a^2) (2*a*j) := by
  rw [pow_two,pow_two,show 2*a*j=j*a+a*j by ring]
  exact r.mul r u

omit [CharZero K] [CharZero E] in
lemma div (r : Odd P z x a j) (s : Odd P z y c l) (u : Data P H z) (n : c≠0) :
    Odd P z (x/y) (a/c) ((j-a/c*l)/c) := by
  obtain ⟨_,v⟩:=r.get
  obtain ⟨_,w⟩:=s.get
  exact ofJet (v.div w u n)

lemma deriv (r : Odd P z x a j) (u : Data P H z) :
    Odd P z (H x) 0 (3*j) := by
  obtain ⟨_,v⟩:=r.get
  exact ofJet (v.deriv u)

end Odd

end
end Three.TurnOdd
