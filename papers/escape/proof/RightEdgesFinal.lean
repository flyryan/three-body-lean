import RightEdgesTip

/-! Constancy for both choices of tip and with the hypotenuse chosen as denominator. -/
namespace Three.RightEdges
noncomputable section
open Polynomial Three RatioLocal RatioNewton RightMass
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r l α β γ p q h t : E}
  {X Y V₁ V₂ : V E}


variable [LinearOrder E] [IsStrictOrderedRing E]

theorem orthogonal (m : Edges D k u v r l w X Y V₁ V₂) (k₀ : 0<k)
    (u₀ : 0<u) (v₀ : 0<v) (l₀ : l≠0) (q : w^2=r^2+l^2) : D (l/r)=0 := by
  rcases RightMass.choose u v with a|a
  · exact ordered m k₀ u₀ v₀ l₀ a q
  have e:=ordered (swap m l₀) k₀ v₀ u₀ m.rx a (q.trans (add_comm _ _))
  simpa only [inv_div] using Umbilic.killInv m.law e

theorem ratios (m : Edges D k u v r l w X Y V₁ V₂) (k₀ : 0<k)
    (u₀ : 0<u) (v₀ : 0<v) (l₀ : l≠0) (q : l^2+w^2=r^2) :
    D (l/r)=0 ∧ D (w/r)=0 := by
  have n:=ShapeOrder.reverse (swap m l₀) m.rx
  have h:=orthogonal n v₀ k₀ u₀ m.wz q.symm
  have j : (r/l)^2=1+(w/l)^2 := by
    rw [div_pow,div_pow,←q,add_div,div_self (pow_ne_zero _ l₀)]
  have e:=congrArg D j
  rw [pow_two,pow_two,prodD m.law,m.law.add,prodD m.law,h,m.law.one] at e
  have c:=div_ne_zero m.rx l₀
  have d : D (r/l)=0:=by
    apply (mul_eq_zero.mp (show 2*(r/l)*D (r/l)=0 by linear_combination e)).resolve_left
    exact mul_ne_zero (by norm_num) c
  refine ⟨by simpa only [inv_div] using Umbilic.killInv m.law d,?_⟩
  rw [show w/r=(w/l)/(r/l) by field_simp]
  exact Umbilic.killDiv m.law h d

end
end Three.RightEdges
