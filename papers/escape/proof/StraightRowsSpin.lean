import StraightRowsTwist

/-! The two transverse equations rule out a zero angular component. -/
namespace Three.StraightRows
noncomputable section
open Polynomial
variable {A B x y p q a b c : ℝ}


theorem spin (ha : 0 < A) (hb : 0 < B) (hx : 0 < x) (hy : 0 < y)
    (j : Rows A B x y p q) (nz : p≠0 ∨ q≠0) : B*p+A*q ≠ 0 := by
  intro s
  have hp : p ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_add] at s
    exact (nz.resolve_left (not_ne_iff.mpr e)) ((mul_eq_zero.mp s).resolve_left ha.ne')
  obtain ⟨u,v⟩ := reduce hx hy j
  let t := weight A B x y
  have r : t*(x+y) = A*y+B*x := div_mul_cancel₀ _ (by positivity)
  have e₁ : 3*B^2*x=t*(A*y+B*x) := by
    apply mul_left_cancel₀ hp
    dsimp [t]
    linear_combination A*u - x*(weight A B x y-3*B)*s
  have e₂ : 3*A^2*y=t*(A*y+B*x) := by
    apply mul_left_cancel₀ hp
    dsimp [t]
    linear_combination A*v - weight A B x y*x*s
  have k : (A*y+B*x)^2 + 3*x*y*(A-B)^2=0 := by
    linear_combination (x+y)*e₁ + (x+y)*e₂ + 2*(A*y+B*x)*r
  exact (show 0<(A*y+B*x)^2 + 3*x*y*(A-B)^2 by positivity).ne' k


end
end Three.StraightRows
