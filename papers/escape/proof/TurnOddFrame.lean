import TurnStartFinal

/-! Retain the cubic coefficient and allow an unspecified quadratic term. -/
namespace Three.TurnOdd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


structure Odd (P : LineValue.Point K E) (z x : E) (a j : K) : Prop where
  get : ∃ i, TurnJet.Jet P z x a i j

namespace Odd
omit [CharZero K] [CharZero E] in
lemma ofJet (s : TurnJet.Jet P z x a i j) : Odd P z x a j := ⟨i,s⟩

omit [CharZero K] [CharZero E] in
lemma const (P : LineValue.Point K E) (z : E) (a : K) :
    Odd P z (P.i a) a 0 := ofJet (TurnJet.Jet.const P z a)

omit [CharZero K] [CharZero E] in
lemma square (P : LineValue.Point K E) (z : E) :
    Odd P z (z^2) 0 0 := ofJet (TurnJet.Jet.sq P z)

omit [CharZero K] [CharZero E] in
lemma add (r : Odd P z x a j) (s : Odd P z y c l) :
    Odd P z (x+y) (a+c) (j+l) := by
  obtain ⟨_,u⟩:=r.get
  obtain ⟨_,v⟩:=s.get
  exact ofJet (u.add v)

omit [CharZero K] [CharZero E] in
lemma sub (r : Odd P z x a j) (s : Odd P z y c l) :
    Odd P z (x-y) (a-c) (j-l) := by
  obtain ⟨_,u⟩:=r.get
  obtain ⟨_,v⟩:=s.get
  exact ofJet (u.sub v)
end Odd

end
end Three.TurnOdd
