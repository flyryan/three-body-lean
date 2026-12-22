import PoleRuleDouble

/-! Pure third and fourth poles give exact differentials. -/
namespace Three.PoleRule
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole PoleTerm
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


def mono (a : ℝ) (i : ℕ) (s : ℝ) := 1/(s+a)^i

lemma away (l : b≠a) (j : ℕ) : Test a (mono b j) 0 := by
  intro K E _ _ _ _ B
  refine ⟨1 / B.shift b ^ j,?_,?_⟩
  · rw [map_div₀,map_one,map_pow,PoleTerm.lift,←map_pow,←map_one out,←map_div₀]
    simp only [div_eq_mul_inv]
    rfl
  rw [map_zero]
  exact Reads.regular B.law B.localData.vanish
    (B.pt.one.div ((shift B b).pow j) (pow_ne_zero j (ok B l))).reg

lemma diag (a b : ℝ) {i : ℕ} (o : i=3 ∨ i=4) : Test a (mono b i) 0 := by
  intro K E _ _ _ _ B
  by_cases q : b=a
  · subst b
    refine ⟨1 / B.shift a ^ i,?_,?_⟩
    · rw [map_div₀,map_one,map_pow,PoleTerm.lift,←map_pow,←map_one out,←map_div₀]
      simp only [div_eq_mul_inv]
      rfl
    rw [map_zero]
    have v : B.d 1=0 := by simpa using B.fixed 1
    rcases o with rfl | rfl
    · exact Reads.away3 B.law B.localData.nz (step B a) v B.pt
    exact Reads.away4 B.law B.localData.nz (step B a) v B.fixed
  exact away q i B

end
end Three.PoleRule
