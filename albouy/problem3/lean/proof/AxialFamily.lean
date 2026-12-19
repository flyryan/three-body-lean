import AxialComplete

/-! Complete classification of preserved prime families with a free velocity parameter and at least one noncollinear member, at zero angular momentum. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 


theorem middle_classification (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    m.Persists S ↔ m.isosceles S ∧ Axial.tangent S := by
  refine ⟨fun u => ⟨middle_isosceles s p u b k,
    Axial.first_order (fun _ i => (s i).1) u⟩,?_⟩
  obtain ⟨i,a⟩ := (middle_case s p k).1
  exact fun y => Axial.converse s p c b (fun z => a (z i)) y.1 y.2

theorem free_classification (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0) (n : ¬algebraicRates S) :
    m.Persists S ↔ S=m.shell h 0 ∨
      (cartEquations S).height=5 ∧ planeRelation S ∨
      (cartEquations S).height=6 ∧ onePlane S ∨
      m.isosceles S ∧ Axial.tangent S := by
  constructor
  · intro u
    rcases rate_trichotomy s p u b with ⟨k,v⟩|⟨k,_⟩|⟨_,z,_⟩
    · rcases v with ⟨d,f⟩|⟨d,_,l⟩|⟨d,l,_⟩
      · left
        by_contra e
        obtain ⟨x,g,w⟩ := extra_of_closed (show S ⊂ m.shell h 0 from
          ⟨s,fun r => e (Set.Subset.antisymm s r)⟩) c
        exact w (f ▸ g)
      · exact Or.inr (Or.inl ⟨by rw [k,d];norm_num,l⟩)
      exact Or.inr (Or.inr (Or.inl ⟨by rw [k,d];norm_num,l⟩))
    · exact Or.inr (Or.inr (Or.inr ((middle_classification s p c b k).mp u)))
    exact (n z).elim
  rintro (e|⟨k,f⟩|⟨k,g⟩|⟨g,y⟩)
  · rw [e]
    exact (m.shell_real h 0).2.1
  · exact (fifth_complete s p k c).mpr ⟨rfl,b,f⟩
  · exact ((six_orientation s p k c).mpr g).1
  exact Axial.converse s p c b n g y

end
end Three.RealPhase.Data
