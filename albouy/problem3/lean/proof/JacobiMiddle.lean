import JacobiSymmetry

/-! At zero angular momentum, a single free velocity parameter over the
positions forces a common isosceles symmetry. There is no prescribed
equation on lengths, shapes or directions in this statement. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 

theorem middle_extra (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    Shape.extra m h 0 S ∧ ¬algebraicRates S := by
  obtain ⟨i,n⟩ := (middle_case s p k).1
  refine ⟨(Shape.prime s p u).mpr ⟨?_,?_⟩,fun z => n (z i)⟩
  · have e := add_le_add_left (middle_position s p u k) 5
    rw [k]
    norm_num at e
    exact e
  intro _ t z
  have e := add_le_add_left (Tilt.rank s p z) 5
  rw [←k,t] at e
  norm_num at e

theorem middle_isosceles (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5) : m.isosceles S :=
  isosceles_of_extra s p u b (middle_extra s p u k).1 (middle_extra s p u k).2

theorem six_one (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=6) (d : (positionEquations S).height=1) :
    m.isosceles S :=
  middle_isosceles s p u (six_triangle s p k.le u) (by rw [k,d];norm_num)

theorem middle_iff_extra (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0) :
    (cartEquations S).height=(positionEquations S).height+5 ↔
      Shape.extra m h 0 S ∧ ¬algebraicRates S := by
  refine ⟨middle_extra s p u,?_⟩
  rintro ⟨a,n⟩
  obtain ⟨f,j⟩ := (Shape.prime s p u).mp a
  rcases rate_trichotomy s p u b with ⟨k,z⟩|⟨k,_⟩|⟨_,q,_⟩
  · rcases z with ⟨d,_⟩|⟨d,_⟩|⟨d,w,_⟩
    · rw [k,d] at f;norm_num at f
    · rw [k,d] at f;norm_num at f
    exact (j rfl (by rw [k,d];norm_num) w).elim
  · exact k
  exact (n q).elim

#print axioms middle_isosceles
#print axioms six_one

end
end Three.RealPhase.Data
