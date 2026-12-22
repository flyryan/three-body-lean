import SpaceRowsTriple

/-! Only two equilibria satisfy the specialized constraint, both with negative logarithmic slope. -/
namespace Three.SpaceRows
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


variable [CharZero E]

lemma equilibrium
    (i : 0=(3-r)*w-x)
    (j : 0=4*r^2-2*w^2-18*w-4+(3-r)*x)
    (k : 0=(r-2*w-3)*x)
    (p : 12*r^2-12+(-6*r-54)*w+(-2*r+12)*x=0) :
    x=0 ∧ w=0 ∧ (r=1 ∨ r= -1) := by
  have a : 6*(r-w)*w-(r+3)*x=0 := by linear_combination -3*j-p
  by_cases n : x=0
  · subst x
    by_cases b : w=0
    · subst w
      refine ⟨rfl,rfl,?_⟩
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      linear_combination p/12
    have c : r=3 := by
      apply mul_right_cancel₀ b
      linear_combination i
    subst r
    have h : w=3 := by
      apply mul_right_cancel₀ b
      linear_combination -a/6
    subst w
    norm_num at p
  have h : r=2*w+3:=by
    apply mul_right_cancel₀ n
    linear_combination -k
  subst r
  have g : x= -2*w^2:=by linear_combination i
  rw [g] at p a
  have t : w*(w+3)*(3+2*w)=0:=by linear_combination a/2
  rcases mul_eq_zero.mp t with h|h
  · rcases mul_eq_zero.mp h with h|h
    · rw [h] at p
      norm_num at p
    · rw [show w= -3 by linear_combination h] at p
      norm_num at p
  rw [show w= -3/2 by linear_combination h/2] at p
  norm_num at p

end
end Three.SpaceRows
