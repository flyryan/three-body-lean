import PoleRuleCross

/-! The two fourth-degree cross terms have opposite residue factors. -/
namespace Three.PoleRule
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole PoleTerm
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


lemma two_two (l : b≠a) : Test a (term a b 2 2) (-2*((b-a)⁻¹)^3) := by
  apply model
  intro K E _ _ _ _ B
  have m:=(shift B b).ne (ok B l)
  apply Reads.square B.law B.localData.nz (step B a)
  have k : Value B.pt (2:E) 2 := by simpa using B.pt.nat 2
  rw [show B.d ((B.shift b)⁻¹^2) = -2 * (B.shift b)⁻¹^3 by
        rw [sq,prodD B.law,LineResidue.inv B.law m,step]; ring,
      map_mul,map_neg,map_ofNat,map_pow,map_inv₀]
  exact k.neg.mul (((shift B b).inv (ok B l)).pow 3)

lemma three_one (l : b≠a) : Test a (term a b 3 1) (((b-a)⁻¹)^3) := by
  apply model
  intro K E _ _ _ _ B
  have m:=(shift B b).ne (ok B l)
  rw [pow_one,map_pow,map_inv₀]
  have k : Value B.pt (2:E) 2 := by simpa using B.pt.nat 2
  have v := k.mul (((shift B b).inv (ok B l)).pow 3)
  have y : B.d (B.d (B.shift b)⁻¹) = 2 * (B.shift b)⁻¹^3 := by
    rw [LineResidue.inv B.law m,step,neg_mul,one_mul,B.law.neg,
      sq,prodD B.law,LineResidue.inv B.law m,step]
    ring
  have e:=Reads.cube B.law B.localData.nz (step B a) (x:=(B.shift b)⁻¹)
    (show Value B.pt (B.d (B.d (B.shift b)⁻¹)) _ from y.symm ▸ v)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:K)≠0)] at e

end
end Three.PoleRule
