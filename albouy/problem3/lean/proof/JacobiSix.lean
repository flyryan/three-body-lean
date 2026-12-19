import JacobiMiddle

/-! On the zero angular momentum level, exactly one of the three branches
at height six has dependent mutual distances. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 

lemma isosceles.lengths (y : m.isosceles S) : Shape.lengths S := by
  classical
  obtain ⟨e,j,n,_,v⟩ := y
  refine ⟨MvPolynomial.X e-MvPolynomial.X j,?_,?_⟩
  · intro k
    have a := congrArg (MvPolynomial.eval (fun i => if i=e then (1:ℝ) else 0)) k
    simp [n.symm] at a
  intro r i
  rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X,(v r i).1,sub_self]

lemma Shape.exists_extra (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : Shape.lengths S) : Shape.extra m h 0 S := by
  obtain ⟨T,e,_⟩ := Family.envelope s p u
  apply (Shape.whole s e).mpr
  apply lt_of_le_of_ne e.level
  intro k
  have v := (Shape.distance_criterion s e).mp l
  rw [k] at v
  exact (no_positions.mpr (Radial.unrestricted m 0 h)) v

lemma Shape.independent (a : positionEquations S=⊥) : ¬Shape.lengths S := by
  rw [Shape.criterion_lengths,a]
  exact not_not.mpr fun _ _ i => i

theorem six_shapes (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=6) :
    (onePlane S ∧ (positionEquations S).height=2 ∧ ¬Shape.lengths S) ∨
    (m.isosceles S ∧ (positionEquations S).height=1 ∧ Shape.lengths S) ∨
    (positionEquations S=⊥ ∧ ¬Shape.lengths S ∧ algebraicRates S ∧
      finiteRates S ∧ Radial.sideFinite S) := by
  rcases six_classification s p k u with ⟨b,d,_⟩|⟨n,q,_⟩
  · exact Or.inl ⟨b,d,fun l =>
      ((Shape.prime s p u).mp (Shape.exists_extra s p u l)).2 rfl k b⟩
  right
  by_cases d : (positionEquations S).height=0
  · have := Tilt.pos_prime s p
    have g := Ideal.height_eq_zero_iff_eq_bot.mp d
    have w := Shape.independent g
    have j : Shape.extra m h 0 S :=
      (Shape.prime s p u).mpr ⟨k.ge,fun _ _ b => n (one_relation b)⟩
    obtain ⟨_,_,l,v⟩ := Shape.narrow s p u w j
    exact Or.inr ⟨g,w,l,v,Radial.finite s u w j⟩
  have r := le_antisymm q (Order.one_le_iff_ne_zero.mpr d)
  have y := six_one s p u k r
  exact Or.inl ⟨y,r,y.lengths⟩

theorem six_iff_isosceles (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=6) :
    Shape.lengths S ↔ m.isosceles S := by
  refine ⟨fun l => ?_,isosceles.lengths⟩
  rcases six_shapes s p u k with ⟨_,_,a⟩|⟨a,_⟩|⟨_,b,_⟩
  · exact (a l).elim
  · exact a
  exact (b l).elim

#print axioms six_shapes
#print axioms six_iff_isosceles

end
end Three.RealPhase.Data
