import TurnWholeFormula

/-! Sufficient conditions for the irreducible energy test. -/
namespace Three.TurnWhole
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b : FieldOf K} {q A : E}


theorem irreducible_test (t : Board φ ψ D Z δ d) (z : Z A=0) (n : q≠0)
    (m : Irreducible (curve h g b))
    (l : ψ (C h)∈P.S) (i : q*ψ (C g)∈P.S)
    (k : q^2*ψ (C b)≠0) (j : (q^2*ψ (C b))⁻¹∈P.S) (v : Value P (q*ψ X) 0)
    (l' : ψ (C h)∈Q.S) (i' : q*ψ (C g)∉Q.S) (j' : q^2*ψ (C b)∈Q.S)
    (r : q*ψ X∈Q.S) (s : (q*ψ X)⁻¹∈Q.S) :
    EnergyTest φ ψ D Z A P Q Q (curve h g b) := by
  apply TurnEnergy.whole t z m
  · rw [derivative t,rescale n]
    exact low l i k j v
  rw [derivative t,rescale n]
  exact high l' i' j' (mul_ne_zero n t.other.nz) r s

end
end Three.TurnWhole
