import TurnWholeValues

/-! Rescale the numerator by the squared angular gap. -/
namespace Three.TurnWhole
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b : FieldOf K} {q A : E}


theorem derivative (t : Board φ ψ D Z δ d) (h g b : FieldOf K) :
    ratio Z (ψ (curve h g b)) = reading (ψ (C h)) (ψ (C g)) (ψ (C b)) (ψ X) := by
  rw [ratio,curve,map_add,map_add,map_mul,map_mul,map_pow,t.other.scale.add,t.other.scale.add,
    prodD t.other.scale,prodD t.other.scale,t.other.fixed,t.other.fixed,t.other.fixed]
  rw [pow_two,prodD t.other.scale,t.other.change,reading,pow_two]
  congr 1
  ring

theorem rescale (n : q≠0) (h g b x : E) :
    reading h g b x = reading h (q*g) (q^2*b) (q*x) := by
  unfold reading
  rw [show 2*(h*(q*x)^2)+q*g*(q*x)=q^2*(2*(h*x^2)+g*x) by ring,
    show h*(q*x)^2+q*g*(q*x)+q^2*b=q^2*(h*x^2+g*x+b) by ring]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 n)).symm

end
end Three.TurnWhole
