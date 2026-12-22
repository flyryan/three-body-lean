import LineTrialRead

/-! The two cases on a complete scaled binary equation. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


theorem Jet.read (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (e : op H C Q L=0) (h : 4*d*Y=2*g^2-7*d*j)
    (b : Value P L (2*d) ∨ Value P L (d/2)) :
    (∃ X : K, Reading P H z L (2*d) X ((2*d*j-g*X-2*g^2)/d)) ∨
    witness d g j c q = 0 ∧ Reading P H z L (d/2) (-g) Y := by
  rcases b with a|a
  · exact Or.inl (t.read_high u e a)
  obtain ⟨r,k⟩ := t.low u h e a
  exact Or.inr ⟨r,read_of_error u a k⟩

end
end Three.LineTrial
