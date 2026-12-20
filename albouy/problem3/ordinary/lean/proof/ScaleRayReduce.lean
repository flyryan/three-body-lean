import ScaleRayExpression

/-! Specialization by two distinct radial roots. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {ι : Type} [DecidableEq ι]

private theorem quadratic {t a b : ℝ} (e : t^2 = a*t+b) (u v w z : ℝ) :
    (u + t*v)*(w+t*z) = (u*w+b*(v*z)) + t*((u*z+v*w)+a*(v*z)) := by
  linear_combination v*z*e

/-- Reduction modulo a monic quadratic in one slot. Evaluating the remainder
at a cleared slot preserves independence of all other coordinates. -/
theorem Formula.reduce {f : Term ι} (p : Formula f) (i : ι)
    {a b : ℝ → ℝ → ℝ} (h : Coeff a) (k : Coeff b) :
    ∃ g d : Term ι, Formula g ∧ Formula d ∧
    ∀ x y z t, t^2 = a x y*t + b x y → z i = 0 →
      f x y (Function.update z i t) = g x y z + t*d x y z := by
  induction p with
  | @base u e =>
    exact ⟨_,_,Formula.base e,Formula.const 0,by simp⟩
  | slot j =>
    by_cases e : j = i
    · subst j
      exact ⟨_,_,Formula.const 0,Formula.const 1,by simp⟩
    · exact ⟨_,_,Formula.slot j,Formula.const 0,by simp [e]⟩
  | add _ _ f g =>
    obtain ⟨u,v,U,V,l⟩ := f
    obtain ⟨w,r,W,R,n⟩ := g
    refine ⟨_,_,U.add W,V.add R,?_⟩
    intro x y z t e q
    dsimp only
    rw [l x y z t e q,n x y z t e q]
    ring
  | mul _ _ f g =>
    obtain ⟨u,v,U,V,l⟩ := f
    obtain ⟨w,r,W,R,n⟩ := g
    refine ⟨_,_,(U.mul W).add ((Formula.base k).mul (V.mul R)),
      ((U.mul R).add (V.mul W)).add ((Formula.base h).mul (V.mul R)),?_⟩
    intro x y z t e q
    dsimp only
    rw [l x y z t e q,n x y z t e q]
    exact quadratic e _ _ _ _

theorem twoZeros {a b u v : ℝ}
    (h : ∃ t r : ℝ, t ≠ r ∧ t^2=a*t+b ∧ r^2=a*r+b)
    (e : ∀ t : ℝ, t^2=a*t+b → u + t*v = 0) :
    u = 0 := by
  obtain ⟨t,r,d,x,y⟩ := h
  have w : (t-r)*v = 0 := by linear_combination e t x - e r y
  simpa only [(mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr d), mul_zero,add_zero] using e t x

end
end Three.ScaleRay
