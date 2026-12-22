import ShearPrimeLinear

/-! One nonzero shear quadratic cannot remove both moving square classes. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E}


theorem separate (s : Along D x y) (e : l≠0) (u : Low s.law (l*l) 2) :
    ¬Sq (field s.law).toSubring (x ⋆₃ x) ∧
    ¬Sq (field s.law).toSubring ((x+y) ⋆₃ (x+y)) ∧
    ∃ K : Subfield E, field s.law≤K ∧ l∈K ∧ (l∈field s.law → K=field s.law) ∧
      ¬Sq K.toSubring ((x ⋆₃ x)*((x+y) ⋆₃ (x+y))) := by
  have h : Low s.law 1 2 :=
    ⟨1,(track s.law).lines.one_mem,by simp,eval_one⟩
  have n := s.twist one_ne_zero h
  rw [mul_one] at n
  exact ⟨s.single,s.shift.single,adjoin u.mem ((field s.law).mul_mem s.member s.shift.member)
    n (s.twist (mul_ne_zero e e) u)⟩

end
end Three.ShearPrime
