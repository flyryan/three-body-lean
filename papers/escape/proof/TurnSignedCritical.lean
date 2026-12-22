import TurnCoverFinal

/-! The two critical values avoid both centrifugal denominators. -/
namespace Three.TurnSigned
noncomputable section
open TurnField TurnAxis IsoParameters IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {k j h I B r s σ t : K} {N : ℕ} {c : ℕ → E}


theorem avoids (g : IsoParameters.Shape k j) (o : σ= -1 ∨ σ=1) :
    IsoCover.read (shift k j) (scale k j) 1≠σ ∧
    IsoCover.read (shift k j) (scale k j) (-1)≠σ := by
  have y:=g.nj
  have n:=g.nk
  have m:=g.relation
  have i:=sub_ne_zero.mpr g.regular.1
  have f:k+1≠0:=fun v=>g.regular.2 (eq_neg_of_add_eq_zero_left v)
  simp only [IsoCover.read,shift,scale,inv_one,inv_neg]
  rcases o with rfl|rfl
  · constructor
    · intro e
      field_simp at e
      apply mul_ne_zero n f
      linear_combination (e-m)/2
    intro e
    field_simp at e
    apply mul_ne_zero n i
    linear_combination (e-m)/2
  constructor
  · intro e
    field_simp at e
    apply f
    linear_combination (e+m)/2
  intro e
  field_simp at e
  apply i
  linear_combination -(e+m)/2

end
end Three.TurnSigned
