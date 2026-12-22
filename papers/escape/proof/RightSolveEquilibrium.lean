import RightSolveResultant

/-! Solve the three equations with vanishing derivatives. -/
namespace Three.RightSolve
noncomputable section
open Three RatioLocal RightMass
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {g : E}


variable [CharZero E]

lemma stationary (i : -(r+1)*(w+2)+x=0)
    (j : 4*r^2-(r+5)*x+8*r-2*w^2-2*w+4=0) (k : (r-2*w-3)*x=0) :
    (x=0 ∧ ((w= -2 ∧ (r= -2 ∨ r=0)) ∨ (r= -1 ∧ (w= -1 ∨ w=0)))) ∨
      (w=(r-3)/2 ∧ x=(r+1)^2/2 ∧ (r=0 ∨ r=3 ∨ r= -3)) := by
  by_cases h : x=0
  · subst x
    left
    refine ⟨rfl,?_⟩
    have z : (r+1)*(w+2)=0 := by linear_combination -i
    rcases mul_eq_zero.mp z with q|q
    · right
      have a : r= -1:=by linear_combination q
      subst r
      have b:w*(w+1)=0:=by linear_combination -j/2
      refine ⟨rfl,?_⟩
      rcases mul_eq_zero.mp b with e|e
      · exact .inr e
      exact .inl (by linear_combination e)
    left
    have a:w= -2:=by linear_combination q
    subst w
    have b:r*(r+2)=0:=by linear_combination j/4
    refine ⟨rfl,?_⟩
    rcases mul_eq_zero.mp b with e|e
    · exact .inr e
    exact .inl (by linear_combination e)
  right
  have a:w=(r-3)/2:=by linear_combination -((mul_eq_zero.mp k).resolve_right h)/2
  subst w
  have b:x=(r+1)^2/2:=by linear_combination i
  subst x
  have f:r*((r-3)*(r+3))=0:=by linear_combination -2*j
  refine ⟨rfl,rfl,?_⟩
  rcases mul_eq_zero.mp f with h|h
  · exact .inl h
  rcases mul_eq_zero.mp h with c|c
  · exact .inr (.inl (by linear_combination c))
  exact .inr (.inr (by linear_combination c))

end
end Three.RightSolve
