import PoleTermFinal

/-! A simple pole against a distinct linear factor. -/
namespace Three.PoleRule
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole PoleTerm
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


lemma simple (l : b≠a) (j : ℕ) : Test a (term a b 1 j) (((b-a)⁻¹)^j) := by
  apply model
  intro K E _ _ _ _ B
  rw [pow_one,map_pow,map_inv₀]
  exact Reads.simple B.law B.localData.nz (((shift B b).inv (ok B l)).pow j)

lemma two_one (l : b≠a) : Test a (term a b 2 1) (-((b-a)⁻¹)^2) := by
  apply model
  intro K E _ _ _ _ B
  have m:=(shift B b).ne (ok B l)
  apply Reads.square B.law B.localData.nz (step B a)
  rw [pow_one,LineResidue.inv B.law m,step,neg_mul,one_mul,map_neg,map_pow,map_inv₀]
  exact (((shift B b).inv (ok B l)).pow 2).neg

end
end Three.PoleRule
