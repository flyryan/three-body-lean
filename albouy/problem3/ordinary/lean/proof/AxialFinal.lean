import AxialTriangle

/-! Classification by equal masses, equal sides and equal length rates. Neither a noncollinearity assumption nor a tangency test is needed at position height one. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 


theorem one_classification (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (k : (cartEquations S).height=6)
    (j : (positionEquations S).height=1) :
    m.Persists S ↔ m.isosceles S := by
  refine ⟨fun u => six_one s p u k j,fun v => ?_⟩
  obtain ⟨t,a⟩ := Axial.choose.mp v
  apply (middle_classification s p c (Axial.triangle s p a j) (by rw [k,j];norm_num)).mpr
  exact ⟨v,Axial.automatic s p a j⟩

theorem six_positions (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (k : (cartEquations S).height=6)
    (j : positionRelation S) :
    m.Persists S ↔ onePlane S ∨ (positionEquations S).height=1 ∧ m.isosceles S := by
  constructor
  · intro u
    by_cases w : 2≤(positionEquations S).height
    · exact Or.inl ((six_two s p k c).mp ⟨u,w⟩)
    have _ := Tilt.pos_prime s p
    have nz : (positionEquations S).height≠0 :=
      fun e => no_positions.mpr (Ideal.height_eq_zero_iff_eq_bot.mp e) j
    have v : (positionEquations S).height≤1 :=
      (ENat.lt_add_one_iff (by simp)).mp (by rw [show (1:ℕ∞)+1=2 by norm_num];exact lt_of_not_ge w)
    have q := le_antisymm v (Order.one_le_iff_ne_zero.mpr nz)
    exact Or.inr ⟨q,six_one s p u k q⟩
  rintro (w|⟨a,b⟩)
  · exact ((six_orientation s p k c).mpr w).1
  exact (one_classification s p c k a).mpr b

end
end Three.RealPhase.Data
