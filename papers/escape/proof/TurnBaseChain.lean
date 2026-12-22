import TurnFlexFinal

/-! The chain rule over an extension and the least equation of a constant. -/
namespace Three.TurnBase
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio Polynomial
variable {E L : Type*} [Field E] [Field L] {F W : E → E} {D V : L → L}
  {i : E →+* L} {x y u v d α β γ P Q : E} {z : L} {p : E[X]}


theorem chain (f : Law F) (g : Law D) (e : ∀ t, D (i t)=i (F t)) (z : L) (p : E[X]) :
    D (eval₂ i z p)=eval₂ i z (byCoeff f p)+eval₂ i z (derivative p)*D z := by
  induction p using Polynomial.induction_on with
  | C x =>
    rw [eval₂_C,e,byCoeff_C,eval₂_C,derivative_C,eval₂_zero,zero_mul,add_zero]
  | add p q h k =>
    rw [eval₂_add,g.add,h,k,(byCoeff_law f).add,map_add]
    simp only [eval₂_add]
    ring
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,
        prodD (byCoeff_law f),byCoeff_X,eval₂_mul,prodD g,h]
    simp only [eval₂_mul,eval₂_add,eval₂_X,eval₂_zero]
    ring

theorem coefficients (f : Law F) (g : Law D) (e : ∀ t, D (i t)=i (F t))
    (a : LineMinimal.Least i z p) (b : D z=0) : byCoeff f p=0 := by
  have k := chain f g e z p
  rw [b,a.root,g.zero,mul_zero,add_zero] at k
  by_contra n
  have u:=a.minimal _ n k.symm
  apply leadingCoeff_ne_zero.mpr n
  rw [leadingCoeff,byCoeff_at]
  rcases u.eq_or_lt with t|t
  · rw [←t,coeff_natDegree,a.monic.leadingCoeff,f.one]
  rw [coeff_eq_zero_of_natDegree_lt t,f.zero]

end
end Three.TurnBase
