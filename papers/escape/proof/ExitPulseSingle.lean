import ExitPulseInfinity

/-! A first moment of one inverse-cube force has no algebraic primitive. -/
namespace Three.ExitPulse
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


omit [CharZero K] [CharZero E] in
lemma scale (n : s≠0) (q : r^3*D y=s*(u*s+v)) :
    ((r/s)^2)^3*(logD (reverseD D s) s⁻¹ y)^2 = (u+v*s⁻¹)^2 := by
  have k : (r/s)^3 * logD (reverseD D s) s⁻¹ y= -(u+v*s⁻¹) := by
    rw [logD,reverseD]
    field_simp
    linear_combination -q
  rw [show ((r/s)^2)^3=((r/s)^3)^2 by ring,←mul_pow,k,neg_sq]

lemma obstruction (t : Charts i D s) (q : r^2=normSq s (i a) (i b))
    (u : admits D r (s*(i c*s+i d))) : c=0 := by
  obtain ⟨P,rfl,k⟩:=t.back
  obtain ⟨y,e⟩:=u
  have v:=(at_infinity t.nonzero k.vanish q).pow 3
  have w:=((P.const c).add ((P.const d).mul k.vanish)).pow 2
  have p:=v.reduce (by simp) w (scale t.nonzero e)
  have h₁:=no_residue k p
  simpa using h₁

end
end Three.ExitPulse
