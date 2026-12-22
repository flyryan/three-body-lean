import PoleTermShift

/-! Two shifted powers, including a regularity test off their two poles. -/
namespace Three.PoleTerm
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


def term (a b : ℝ) (i j : ℕ) (t : ℝ) := ((t+b)⁻¹)^j / (t+a)^i

lemma switch (a b : ℝ) (i j : ℕ) : term a b i j=term b a j i := by
  funext t
  simp only [term,div_eq_mul_inv,inv_pow,mul_comm]

lemma model {i j : ℕ} (z : ∀ {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
    (B : RealPole.Chart h K E),Reads B.pt B.d (B.shift h)
      ((B.shift b)⁻¹^j/(B.shift a)^i) (B.real c)) :
    Test h (term a b i j) c := by
  intro K E _ _ _ _ B
  refine ⟨_,?_,z B⟩
  rw [map_div₀,map_pow,map_pow,map_inv₀,lift,lift,←map_inv₀,←map_pow,←map_pow,←map_div₀]
  simp only [div_eq_mul_inv]
  rfl

lemma off (x : a≠h) (y : b≠h) (i j : ℕ) : Test h (term a b i j) 0 := by
  apply model
  intro K E _ _ _ _ B
  rw [map_zero]
  apply Reads.regular B.law B.localData.vanish
  exact ((((shift B b).inv (ok B y)).pow j).div ((shift B a).pow i)
    (pow_ne_zero i (ok B x))).reg

end
end Three.PoleTerm
